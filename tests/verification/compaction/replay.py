"""Replay every edge of the CompactionLifecycle state graph against nanobot's session code.

Usage:
    java -cp tla2tools.jar tlc2.TLC -workers 1 -dump dot,actionlabels graph.dot \
        -config replay.cfg CompactionLifecycle.tla
    python replay.py graph.dot

Replay both replay.cfg and replay-long.cfg. final.cfg and progress.cfg must pass;
each baseline-*.cfg must violate the property its safeguard protects. Run TLC from a scratch copy of this directory. Each action
drives the functions that own durable compaction state: Session,
turn_persistence, recovery and the prefix selection in agent.memory. Two parts
are stand-ins: a summary's text lists the row ids it covers, as the model's
coverage set does, and a message costs one token. check_store then runs commits
that a reset overtook against the SQLite session store, which owns that rule.
"""

from __future__ import annotations

import asyncio
import copy
import re
import sys
import tempfile
from collections import deque
from collections.abc import Iterable, Sequence
from dataclasses import dataclass, field
from itertools import product
from pathlib import Path
from types import SimpleNamespace
from typing import Any
from unittest.mock import patch

from nanobot.agent import memory
from nanobot.session.manager import Session, SessionManager
from nanobot.session.recovery import (
    PENDING_USER_TURN_KEY,
    RUNTIME_CHECKPOINT_KEY,
    restore_pending_interruption,
    restore_runtime_checkpoint,
)
from nanobot.session.state import SessionConflictError
from nanobot.session.summary import (
    SUMMARY_CONTINUATION_TEXT,
    RecoveredToolBatch,
    SessionSummaryCheckpoint,
    is_summary_checkpoint,
)
from nanobot.session.turn_persistence import (
    build_runtime_checkpoint_payload,
    is_historical_summary,
    save_turn,
)

_TOKEN = re.compile(r'\s*(<<|>>|\|->|[\[\]{},]|"(?:[^"\\]|\\.)*"|-?\d+|[A-Za-z_][A-Za-z0-9_]*)')


def parse_value(text: str) -> Any:
    tokens = _TOKEN.findall(text)
    position = 0

    def value() -> Any:
        nonlocal position
        token = tokens[position]
        position += 1
        if token in ("<<", "{"):
            close, items = (">>" if token == "<<" else "}"), []
            while tokens[position] != close:
                items.append(value())
                if tokens[position] == ",":
                    position += 1
            position += 1
            return tuple(items) if token == "<<" else frozenset(items)
        if token == "[":
            record: dict[str, Any] = {}
            while tokens[position] != "]":
                key = tokens[position]
                position += 2  # key |->
                record[key] = value()
                if tokens[position] == ",":
                    position += 1
            position += 1
            return record
        if token.startswith('"'):
            return token[1:-1]
        if token in ("TRUE", "FALSE"):
            return token == "TRUE"
        return int(token)

    return value()


def load_graph(path: str) -> tuple[str, dict[str, dict[str, Any]], dict[str, list[tuple[str, str]]]]:
    states: dict[str, dict[str, Any]] = {}
    edges: dict[str, list[tuple[str, str]]] = {}
    first = None
    node_line = re.compile(r'^(-?\d+) \[label="(.*)"(?:,style = filled)?\];?$')
    edge_line = re.compile(r'^(-?\d+) -> (-?\d+) \[label="(\w+)"')
    with open(path, encoding="utf-8") as graph:
        for line in graph:
            if match := edge_line.match(line):
                edges.setdefault(match[1], []).append((match[2], match[3]))
            elif match := node_line.match(line.rstrip("\n")):
                label = match[2].replace("\\n", "\n").replace('\\"', '"').replace("\\\\", "\\")
                fields = re.split(r"(?:^|\n)/\\ (\w+) = ", label)[1:]
                state = {}
                for name, raw in zip(fields[::2], fields[1::2], strict=True):
                    if name in ("rows", "cov", "cp", "pend", "batch", "run", "pass", "stale"):
                        state[name] = parse_value(raw)
                states[match[1]] = state
                first = first or match[1]
    assert first is not None, "empty state graph"
    return first, states, edges


def message(row: dict[str, Any]) -> dict[str, Any]:
    if row["kind"] == "call":
        return {"role": "assistant", "content": "", "tool_calls": [
            {"id": row["id"], "type": "function", "function": {"name": "read_file", "arguments": "{}"}},
        ]}
    if row["kind"] == "result":
        return {"role": "tool", "tool_call_id": row["call"], "name": "read_file", "content": row["id"]}
    return {"role": row["kind"], "content": row["id"]}


def real_row(entry: dict[str, Any]) -> tuple[str, ...]:
    if is_summary_checkpoint(entry):
        return ("marker",)
    if entry.get("_recovery_interrupted"):
        return ("interrupted", entry["tool_call_id"]) if entry["role"] == "tool" else ("closed",)
    if entry["role"] == "tool":
        return ("result", entry["content"], entry["tool_call_id"])
    if entry.get("tool_calls"):
        return ("call", entry["tool_calls"][0]["id"])
    return (entry["role"], entry["content"])


def model_row(row: dict[str, Any]) -> tuple[str, ...]:
    if row["kind"] == "marker":
        return ("marker",)
    if row["id"].startswith("i"):
        return ("interrupted", row["call"])
    if row["id"].startswith("z"):
        return ("closed",)
    if row["kind"] == "result":
        return ("result", row["id"], row["call"])
    if row["kind"] == "call":
        return ("call", row["id"])
    return (row["kind"], row["id"])


def model_unfitted(state: dict[str, Any]) -> bool:
    """The model's Unfitted(rows, batch)."""
    rows, batch = state["rows"], state["batch"]
    markers = [i for i, row in enumerate(rows) if row["kind"] == "marker"]
    start = markers[-1] + 1 if markers else 0
    replies = [row for row in rows[start:] if row["kind"] in ("assistant", "call") and not row["id"].startswith("z")]
    return batch > 0 and bool(replies) and replies[-1]["id"] == f"c{batch}"


def summary_text(cover: frozenset[str]) -> str:
    return ",".join(sorted(cover))


def coverage(text: str | None) -> frozenset[str]:
    return frozenset(part for part in (text or "").split(",") if part)


@dataclass
class Real:
    session: Session = field(default_factory=lambda: Session(key="webui:replay"))
    message_count: int = 0
    positions: list[int] = field(default_factory=list)
    transcript: list[str] = field(default_factory=list)
    recovered: RecoveredToolBatch | None = None
    summary: SessionSummaryCheckpoint | None = None


def checkpoint(real: Real, payload: dict[str, Any], summary: SessionSummaryCheckpoint | None) -> dict[str, Any]:
    historical = is_historical_summary(summary, real.message_count)
    session = real.session
    return build_runtime_checkpoint_payload(
        session.key, session.policy, {**payload, **({"summary_checkpoint": summary} if summary else {})},
        preceding_messages=payload["preceding_messages"], initial_message_count=real.message_count,
        input_persisted_early=True, summary=summary, historical=historical, has_provider_state=False,
    )


def store_checkpoint(session: Session, public: dict[str, Any]) -> None:
    # SessionState.checkpoint_view: tool and response phases keep the compaction summary.
    previous = session.metadata.get(RUNTIME_CHECKPOINT_KEY)
    if isinstance(previous, dict) and "summary_checkpoint" in previous:
        public.setdefault("summary_checkpoint", previous["summary_checkpoint"])
    session.metadata[RUNTIME_CHECKPOINT_KEY] = public


def phase_payload(phase: str, delta: list[dict[str, Any]]) -> dict[str, Any]:
    if phase == "awaiting_tools":
        return {"phase": phase, "assistant_message": delta[-1], "completed_tool_results": [],
                "pending_tool_calls": delta[-1]["tool_calls"], "preceding_messages": delta[:-1]}
    if phase == "tools_completed":
        return {"phase": phase, "assistant_message": delta[-2], "completed_tool_results": [delta[-1]],
                "pending_tool_calls": [], "preceding_messages": delta[:-2]}
    return {"phase": phase, "assistant_message": delta[-1], "completed_tool_results": [],
            "pending_tool_calls": [], "preceding_messages": delta[:-1]}


def row_id(entry: dict[str, Any]) -> str:
    """The model's id for a stored row. Prompt history drops the recovery flag, so match its text."""
    if str(entry.get("content")).startswith("Error: Task interrupted"):
        return "i" if entry["role"] == "tool" else "z"
    return real_row(entry)[1]


def model_ids(rows: Iterable[dict[str, Any]]) -> list[str]:
    return [row["id"][0] if row["id"][0] in "iz" else row["id"] for row in rows if row["kind"] != "marker"]


def replayed(rows: Sequence[dict[str, Any]]) -> list[dict[str, Any]]:
    markers = [i for i, row in enumerate(rows) if row["kind"] == "marker"]
    return list(rows[markers[-1] + 1 if markers else 0:])


def check_shown(history: list[dict[str, Any]], rows: list[dict[str, Any]]) -> list[str]:
    """Compare the prompt history with the model's rows. Returns the synthetic opener, if any."""
    opener = ["opener"] if history and history[0]["content"] == SUMMARY_CONTINUATION_TEXT else []
    shown = [row_id(row) for row in history[len(opener):]]
    assert shown == model_ids(rows), f"prompt history: real={shown} model={model_ids(rows)}"
    return opener


def source(state: dict[str, Any]) -> list[dict[str, Any]]:
    """The model's Source: the accepted rows a compaction starts from."""
    run = state["run"]
    if run["stage"] == "none":
        return replayed(state["rows"])
    return [row for row in (*state["rows"], *run["delta"]) if row["id"] in run["acc"] - run["rcov"]]


def check_prefix(rows: list[dict[str, Any]], cuts: set[int]) -> None:
    """At every budget, the real selection must pick the longest cut the model allows."""
    messages = [message(row) for row in rows]

    def cost(_provider: object, _model: object, prompt: list[dict[str, Any]], _tools: object) -> tuple[int, str]:
        # Suffix groups are free, so only the prefix budget decides the cut.
        if prompt[-1].get("content") != "archive":
            return 0, "test"
        return sum(1 if m.get("tool_calls") else len(m["content"].split("\n\n")) for m in prompt[:-1]), "test"

    with (
        patch.object(memory, "estimate_prompt_tokens_chain", cost),
        patch.object(memory, "_archive_instruction", lambda _count: {"role": "user", "content": "archive"}),
    ):
        for budget in range(1, len(rows)):
            chosen = memory._fitting_prefix(messages, SimpleNamespace(provider=None, model=""), [], budget)
            allowed = max((cut for cut in cuts if cut <= budget), default=None)
            assert chosen == allowed, f"budget {budget}: real cut {chosen}, model cut {allowed} of {len(rows)} rows"


def finish_turn(session: Session) -> None:
    session.metadata.pop(PENDING_USER_TURN_KEY, None)
    session.metadata.pop(RUNTIME_CHECKPOINT_KEY, None)


def apply(action: str, real: Real, before: dict[str, Any], after: dict[str, Any]) -> None:
    session = real.session
    run = after["run"] if after["run"]["stage"] != "none" else before["run"]
    delta = [message(row) for row in run["delta"]]
    if action == "StartRun":
        restore_runtime_checkpoint(session)
        restore_pending_interruption(session)
        real.positions = []
        history, real.recovered = session.get_turn_history(extend_to_user=False, positions=real.positions)
        stored = replayed(after["rows"][:-1])
        opener = check_shown(history, stored)
        real.message_count = 1 + len(history) + 1
        real.transcript = ["system", *opener, *(row["id"] for row in stored), after["rows"][-1]["id"]]
        real.summary = None
        session.messages.append(message(after["rows"][-1]))
        session.metadata[PENDING_USER_TURN_KEY] = True
    elif action == "Compact":
        text = summary_text(after["run"]["rcov"])
        payload = {"phase": "model_input", "assistant_message": None, "completed_tool_results": [],
                   "pending_tool_calls": [], "preceding_messages": delta}
        rows = source(before)
        transcript = real.transcript + [row["id"] for row in before["run"]["delta"]]
        if before["pass"] < len(rows):
            boundary = transcript.index(rows[before["pass"]]["id"])
        elif before["run"]["bound"]:
            boundary = transcript.index(before["run"]["bound"])
        else:
            boundary = real.message_count + before["run"]["accN"]
        # ModelRequestState.commit_summary: a batch the cut has passed is no longer pending.
        batch = real.recovered if real.recovered and real.recovered.transcript_boundary >= boundary else None
        summary = SessionSummaryCheckpoint(text, boundary, batch, None)
        public = checkpoint(real, payload, summary)
        if is_historical_summary(summary, real.message_count):
            insert_at = session.commit_history_summary(summary, real.positions)
            session.metadata[RUNTIME_CHECKPOINT_KEY] = public
            real.positions = [p + 1 if p >= insert_at else p for p in real.positions]
        else:
            store_checkpoint(session, public)
        real.recovered, real.summary = None, summary
    elif action in ("ModelCallsTool", "CheckpointTools", "ModelAnswers"):
        phase = {"ModelCallsTool": "awaiting_tools", "CheckpointTools": "tools_completed",
                 "ModelAnswers": "final_response"}[action]
        store_checkpoint(session, checkpoint(real, phase_payload(phase, delta), None))
    elif action == "Finish":
        transcript = [{"role": "system", "content": "system"}] + [{}] * (real.message_count - 2)
        transcript += [{"role": "user", "content": "input"}] + delta
        save_turn(session, transcript, real.message_count, summary_checkpoint=real.summary, input_persisted_early=True)
        finish_turn(session)
    elif action == "Stop":
        restore_runtime_checkpoint(session)
        finish_turn(session)
    elif action == "CompactFails":
        if restore_runtime_checkpoint(session) or restore_pending_interruption(session):
            finish_turn(session)
    elif action == "Scan":
        restore_runtime_checkpoint(session)
    elif action == "IdleCompact":
        assert not session.metadata.get(PENDING_USER_TURN_KEY) and RUNTIME_CHECKPOINT_KEY not in session.metadata
        assert session.unfitted_tool_batch() is None, "idle compaction over an unfitted batch"
        rows = source(before)
        history, positions = session.get_archive_history(session.total_message_count)
        check_shown(history, rows)
        kept = len(rows) - before["pass"]
        end = positions[-kept] if kept else session.total_message_count
        session.commit_summary_checkpoint(summary_text(after["cov"]), insert_at=end)
    elif action == "Reset":
        real.session = Session(key=session.key)
    elif action not in ("TryCut", "SendRequest", "GenerationFails", "RunTool", "StorageFails", "Crash", "IdleFails", "StaleEnds"):
        raise AssertionError(f"unmapped action {action}")


def compare(real: Real, state: dict[str, Any]) -> list[str]:
    session, problems = real.session, []
    rows = [model_row(row) for row in state["rows"]]
    if [real_row(entry) for entry in session.messages] != rows:
        problems.append(f"rows: real={[real_row(e) for e in session.messages]} model={rows}")
    markers = [i for i, row in enumerate(rows) if row == ("marker",)]
    model_replay = [row for row in rows[(markers[-1] + 1) if markers else 0:]]
    real_replay = [real_row(entry) for entry in session.replay_messages() if not is_summary_checkpoint(entry)]
    if real_replay != model_replay:
        problems.append(f"replay: real={real_replay} model={model_replay}")
    if coverage((session.metadata.get("_last_summary") or {}).get("text")) != state["cov"]:
        problems.append("summary coverage differs")
    stored = session.metadata.get(RUNTIME_CHECKPOINT_KEY)
    model_cp = state["cp"]
    if (stored is None) != (model_cp["phase"] == "none"):
        problems.append(f"checkpoint presence: real={stored is not None} model={model_cp['phase']}")
    elif stored is not None:
        if stored["phase"] != model_cp["phase"]:
            problems.append(f"checkpoint phase: real={stored['phase']} model={model_cp['phase']}")
        real_summary = stored.get("summary_checkpoint")
        if (real_summary is not None) != model_cp["hasSum"]:
            problems.append("checkpoint summary presence differs")
        elif real_summary is not None and (
            real_summary["preceding_offset"] != model_cp["off"] or coverage(real_summary["text"]) != model_cp["scov"]
        ):
            problems.append(f"checkpoint summary: real offset={real_summary['preceding_offset']} model={model_cp['off']}")
    if bool(session.metadata.get(PENDING_USER_TURN_KEY)) != state["pend"]:
        problems.append("pending-user marker differs")
    if (session.unfitted_tool_batch() is not None) != model_unfitted(state):
        problems.append(f"recovered batch: real={session.unfitted_tool_batch()} model={state['batch']}")
    return problems


async def check_store(root: Path) -> None:
    """Work begun before a reset must not commit after it, and must leave the new session clean."""
    key = "webui:replay"

    async def rejected(work: Any) -> None:
        try:
            await work
        except SessionConflictError:
            return
        raise AssertionError("a commit from before the reset was accepted")

    manager = SessionManager(root)
    state = manager.state
    for case, compacted in product(("idle", "checkpoint", "finish"), (False, True)):
        await state.reset(key)
        session = await state.get_replay(key)
        session.messages.extend([{"role": "user", "content": "h1"}, {"role": "assistant", "content": "h2"}])
        await state.prepare_input(session)
        if compacted:
            await state.commit_summary(session, "h1", archive_end=1)
        running = await state.get_replay(key)
        assert ("_last_summary" in running.metadata) == compacted
        await state.reset(key)
        if case == "idle":
            await rejected(state.commit_summary(running, "h1,h2", archive_end=running.total_message_count))
        elif case == "checkpoint":
            await rejected(state.checkpoint_view(running, {"phase": "model_input", "preceding_messages": []}))
        else:
            running.messages.append({"role": "assistant", "content": "a1"})
            await rejected(state.finish_turn(running))
        clean = await state.get_replay(key)
        assert clean.messages == [] and clean.last_archived == 0, case
        assert "_last_summary" not in clean.metadata and RUNTIME_CHECKPOINT_KEY not in clean.metadata, case
    await state.aclose()


def main(path: str) -> int:
    first, states, edges = load_graph(path)
    initial = Real()
    initial.session.messages.extend(message(row) for row in states[first]["rows"])
    assert not compare(initial, states[first]), compare(initial, states[first])
    seen_targets.add(first)
    snapshots, queue, edges_run, failures = {first: initial}, deque([first]), 0, []
    while queue:
        node = queue.popleft()
        base = snapshots.pop(node)
        cuts = {states[target]["pass"] for target, action in edges.get(node, []) if action == "TryCut"}
        if cuts and not states[node]["pass"]:
            check_prefix(source(states[node]), cuts)
        for target, action in edges.get(node, []):
            real = copy.deepcopy(base)
            try:
                apply(action, real, states[node], states[target])
                problems = compare(real, states[target])
            except Exception as error:  # noqa: BLE001 - report the failing edge
                problems = [f"{type(error).__name__}: {error}"]
            edges_run += 1
            if problems:
                failures.append((action, states[node], states[target], problems))
                if len(failures) >= 5:
                    break
            elif target not in snapshots and target not in seen_targets:
                seen_targets.add(target)
                snapshots[target] = real
                queue.append(target)
        if len(failures) >= 5:
            break
    for action, _before, after, problems in failures:
        print(f"MISMATCH after {action}:")
        for problem in problems:
            print(f"  {problem}")
        print(f"  model rows: {[model_row(r) for r in after['rows']]}")
    with tempfile.TemporaryDirectory() as root:
        asyncio.run(check_store(Path(root)))
    print("reset: 6 overtaken commits rejected by the session store")
    print(f"replayed {edges_run} edges over {len(seen_targets)} states; mismatches: {len(failures)}")
    return 1 if failures else 0


seen_targets: set[str] = set()

if __name__ == "__main__":
    sys.exit(main(sys.argv[1]))
