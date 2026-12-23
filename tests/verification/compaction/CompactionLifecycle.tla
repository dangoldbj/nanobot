------------------------- MODULE CompactionLifecycle -------------------------
(* Summary checkpoints in one session across failure, retry, Stop, restart and reset.

   The transcript is append-only. A summary never deletes rows: it inserts a
   hidden marker and stores the summary, whose meaning here is the set of row
   ids it covers. The model sees the summary plus the rows after the last
   marker. During a turn, compaction summarizes rows already sent to the model
   and saves the summary in the runtime checkpoint; Finish, Stop, a rejected
   compaction, the next turn's start or startup recovery materializes that
   checkpoint. Idle compaction runs only between turns, under the session lock.
   Either kind may keep a recent suffix, and may need several passes before the
   rebuilt request fits; only the last pass commits. A reset takes no session
   lock, so it can land while a turn or an idle compaction is still running.

   Each durable step is one SQLite transaction. A crash or storage failure
   discards the run in memory. Row content, token counts and summary text are
   abstracted away; "over budget" is a nondeterministic choice. *)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS
    MaxTurns,             \* user turns
    MaxCompactions,       \* successful compactions, during turns or idle
    MaxCrashes,
    MaxFaults,            \* generation failures, rejected compactions, storage failures and Stops
    DurableSummary,       \* FALSE: a summary made during a turn stays in memory until Finish (#7066)
    RetainOnRetry,        \* FALSE: a generation retry falls back to the pre-compaction request (#6558)
    FenceRecoveredBatch,  \* FALSE: restored, unread tool output is ordinary history (#7126)
    IdleWaitsForTurn,     \* FALSE: idle compaction runs over an unmaterialized turn (#7066)
    MaxResets,            \* sessions.clear or /new
    WholeToolRounds,      \* FALSE: a cut may separate a tool call from its result (#7240)
    PassesAdvance,        \* FALSE: a pass may keep as much history as the one before (#7322)
    GenerationGuard       \* FALSE: work begun before a reset can still commit after it

U == <<"u1", "u2", "u3">>   \* user inputs
C == <<"c1", "c2", "c3">>   \* assistant rows that call a tool
R == <<"r1", "r2", "r3">>   \* tool results: a file read, so the output can be large
A == <<"a1", "a2", "a3">>   \* answers
I == <<"i1", "i2", "i3">>   \* results synthesized for a tool interrupted by a crash
Z == <<"z1", "z2", "z3">>   \* rows closing a turn interrupted before any checkpoint
ASSUME MaxTurns \in 1..3
Turns == 1..MaxTurns

Row(id, kind, call) == [id |-> id, kind |-> kind, call |-> call]
Marker == Row("m", "marker", "")
History == <<Row("h1", "user", ""), Row("h2", "assistant", "")>>
AllIds == {"h1", "h2"} \cup {U[t] : t \in Turns} \cup {C[t] : t \in Turns}
          \cup {R[t] : t \in Turns} \cup {A[t] : t \in Turns}
          \cup {I[t] : t \in Turns} \cup {Z[t] : t \in Turns}
Results == {R[t] : t \in Turns}

NoCp == [phase |-> "none", t |-> 0, delta |-> <<>>, hasSum |-> FALSE, scov |-> {}, off |-> 0]
NoRun == [t |-> 0, stage |-> "none", delta |-> <<>>, acc |-> {}, rcov |-> {}, cov0 |-> {},
          accN |-> -1, hasSum |-> FALSE, off |-> 0, tool |-> FALSE, fence |-> 0, bound |-> ""]

VARIABLES
    rows, cov, cp, pend, batch,             \* durable session row
    gw, run,                                \* process memory
    pass,                                   \* rows the current compaction pass summarizes, or 0
    stale,                                  \* a reset replaced the session under the running work
    seen, safe, compacted, old,             \* history variables for the properties
    turn, compactions, crashes, faults, resets

durable == <<rows, cov, cp, pend, batch>>
ghost == <<seen, safe, compacted, old>>
work == <<pass, stale>>
bounds == <<turn, compactions, crashes, faults, resets>>
vars == <<durable, gw, run, work, ghost, bounds>>

-----------------------------------------------------------------------------
Ids(s) == {s[i].id : i \in DOMAIN s}
VisIds(s) == {s[i].id : i \in {k \in DOMAIN s : s[k].kind # "marker"}}
LastMarker(s) ==
    LET ms == {k \in DOMAIN s : s[k].kind = "marker"}
    IN IF ms = {} THEN 0 ELSE CHOOSE k \in ms : \A j \in ms : j <= k
RepIds(s) == {s[i].id : i \in {k \in DOMAIN s : k > LastMarker(s) /\ s[k].kind # "marker"}}
(* Insert x after the first p rows: commit_summary_checkpoint(insert_at=p). *)
InsertAt(s, p, x) == SubSeq(s, 1, p) \o <<x>> \o SubSeq(s, p + 1, Len(s))
PositionOf(s, id) == CHOOSE k \in DOMAIN s : s[k].id = id

(* restore_runtime_checkpoint: append the checkpoint rows, close a pending tool,
   and place its summary marker at baseline_length + preceding_offset. *)
Materialize(s, c, k) ==
    IF k.phase = "none" THEN [rows |-> s, cov |-> c]
    ELSE LET s1 == s \o k.delta
                     \o (IF k.phase = "awaiting_tools" THEN <<Row(I[k.t], "result", C[k.t])>> ELSE <<>>)
         IN IF k.hasSum THEN [rows |-> InsertAt(s1, Len(s) + k.off, Marker), cov |-> k.scov]
            ELSE [rows |-> s1, cov |-> c]

(* Restoring a tools_completed checkpoint marks its unread batch (RECOVERED_TOOL_BATCH). *)
MarkedBatch(k, b) == IF FenceRecoveredBatch /\ k.phase = "tools_completed" THEN k.t ELSE b

(* Rows sent in the next request: everything not yet summarized. *)
View == (VisIds(rows) \cup Ids(run.delta)) \ run.rcov

(* Checkpoint phases after a compaction keep its summary (SessionState.checkpoint_view). *)
CpKeep(phase, d) == [cp EXCEPT !.phase = phase, !.t = run.t, !.delta = d]

(* Session.unfitted_tool_batch: the marked batch is pending only while its call is
   the newest assistant row after the last marker. A later reply or tool call
   consumes it; a row closing an interrupted turn does not. *)
Unfitted(s, b) ==
    LET ks == {k \in DOMAIN s : k > LastMarker(s) /\ s[k].kind \in {"assistant", "call"}
                                /\ s[k].id \notin {Z[t] : t \in Turns}}
    IN b > 0 /\ ks # {} /\ s[CHOOSE k \in ks : \A j \in ks : j <= k].id = C[b]

(* The accepted rows a compaction starts from, oldest first. *)
TurnRows == SelectSeq(rows \o run.delta, LAMBDA r : r.id \in run.acc \ run.rcov)
IdleRows == SelectSeq(rows, LAMBDA r : r.id \in RepIds(rows))
Source == IF run.stage = "none" THEN IdleRows ELSE TurnRows

(* _fitting_prefix: summarize a prefix and keep a suffix that starts at a user or
   assistant row, with no tool call left waiting for its result. *)
LegalCut(s, k) ==
    IF k = Len(s) \/ ~WholeToolRounds THEN TRUE
    ELSE s[k + 1].kind \in {"user", "assistant", "call"} /\ s[k].kind # "call"
Prefix(s, k) == Ids(SubSeq(s, 1, k))

AddCompacted(new) == [x \in AllIds |-> compacted[x] + (IF x \in new THEN 1 ELSE 0)]

-----------------------------------------------------------------------------
Init ==
    /\ rows = History
    /\ cov = {}
    /\ cp = NoCp
    /\ pend = FALSE
    /\ batch = 0
    /\ gw = "up"
    /\ run = NoRun
    /\ seen = {"h1", "h2"}
    /\ safe = {}
    /\ compacted = [x \in AllIds |-> 0]
    /\ pass = 0
    /\ stale = FALSE
    /\ old = {}
    /\ turn = 0
    /\ compactions = 0
    /\ crashes = 0
    /\ faults = 0
    /\ resets = 0

(* A new user turn first settles a leftover checkpoint or pending input
   (AgentLoop turn start), then commits its input with the pending marker
   (prepare_input). Rows of a marked batch are not yet accepted history. *)
StartRun ==
    /\ gw = "up"
    /\ run.stage = "none"
    /\ pass = 0
    /\ turn < MaxTurns
    /\ LET t == turn + 1
           m == Materialize(rows, cov, cp)
           r0 == IF cp.phase = "none" /\ pend
                 THEN Append(m.rows, Row(Z[turn], "assistant", "")) ELSE m.rows
           b == MarkedBatch(cp, batch)
           f == IF Unfitted(r0, b) THEN b ELSE 0
           \* With a pending batch, accepted history ends where the batch starts
           \* (ContextCompactionState.from_transcript); later inputs are unsent.
           acc == IF f = 0 THEN RepIds(r0)
                  ELSE {r0[i].id : i \in {k \in DOMAIN r0 : k > LastMarker(r0)
                                          /\ k < PositionOf(r0, C[f]) /\ r0[k].kind # "marker"}}
       IN /\ rows' = Append(r0, Row(U[t], "user", ""))
          /\ cov' = m.cov
          /\ cp' = NoCp
          /\ pend' = TRUE
          /\ batch' = b
          /\ run' = [NoRun EXCEPT !.t = t, !.stage = "ready", !.acc = acc,
                                  !.rcov = m.cov, !.cov0 = m.cov, !.fence = f,
                                  !.bound = IF f > 0 THEN C[f] ELSE U[t]]
          /\ turn' = t
    /\ UNCHANGED <<gw, work, ghost, compactions, crashes, faults, resets>>

(* One pass: summarize the first k rows, then rebuild the request. If it does not
   fit, the next pass must summarize more (summarize_history). *)
TryCut(k) ==
    /\ gw = "up" /\ ~stale
    /\ compactions < MaxCompactions
    /\ \/ run.stage = "ready"
       \/ /\ run.stage = "none"
          /\ IdleWaitsForTurn => (~pend /\ cp.phase = "none")
          /\ FenceRecoveredBatch => ~Unfitted(rows, batch)
    /\ k \in 1..Len(Source)
    /\ LegalCut(Source, k)
    /\ pass > 0 => (pass < Len(Source) /\ (IF PassesAdvance THEN k > pass ELSE k # pass))
    /\ pass' = k
    /\ UNCHANGED <<durable, gw, run, stale, ghost, bounds>>

(* ContextGovernor._compact_request_history commits its last pass. first is the
   oldest row kept: from the kept suffix, or the first row not yet accepted. A cut
   inside stored history, or before a pending batch, commits at once with a
   model_input checkpoint (commit_history_summary). Otherwise the summary is
   saved in the runtime checkpoint with its preceding_offset: -1 before the
   input, or after that many delta rows. Either way _fit_pending_file_reads first
   replaces oversized unread output with a notice, so what remains unread fits. *)
Compact ==
    /\ gw = "up" /\ ~stale
    /\ run.stage = "ready"
    /\ pass > 0
    /\ LET s == TurnRows
           new == Prefix(s, pass)
           cov2 == run.rcov \cup new
           first == IF pass < Len(s) THEN s[pass + 1].id ELSE run.bound
           historical == first \in Ids(rows) /\ first # U[run.t]
           off == IF first = U[run.t] THEN -1
                  ELSE IF first = "" THEN run.accN
                  ELSE PositionOf(run.delta, first) - 1
           fitted == run.fence > 0 /\ historical
                     /\ PositionOf(rows, first) <= PositionOf(rows, C[run.fence])
       IN /\ compacted' = AddCompacted(new)
          /\ safe' = safe \cup ((Ids(run.delta) \cap Results) \ seen)
                          \cup (IF fitted THEN {R[run.fence]} ELSE {})
          /\ IF historical
               THEN /\ rows' = InsertAt(rows, PositionOf(rows, first) - 1, Marker)
                    /\ cov' = cov2
                    /\ batch' = IF fitted THEN 0 ELSE batch
                    /\ cp' = [NoCp EXCEPT !.phase = "model_input", !.t = run.t, !.delta = run.delta]
                    /\ run' = [run EXCEPT !.rcov = cov2, !.cov0 = cov2, !.fence = 0]
               ELSE /\ cp' = [phase |-> "model_input", t |-> run.t, delta |-> run.delta,
                              hasSum |-> DurableSummary, off |-> off,
                              scov |-> IF DurableSummary THEN cov2 ELSE {}]
                    /\ run' = [run EXCEPT !.rcov = cov2, !.hasSum = TRUE, !.off = off, !.fence = 0]
                    /\ UNCHANGED <<rows, cov, batch>>
    /\ pass' = 0
    /\ compactions' = compactions + 1
    /\ UNCHANGED <<pend, gw, stale, seen, old, turn, crashes, faults, resets>>

SendRequest ==
    /\ gw = "up" /\ ~stale
    /\ run.stage = "ready"
    /\ pass = 0
    /\ run' = [run EXCEPT !.stage = "sent"]
    /\ UNCHANGED <<durable, gw, work, ghost, bounds>>

(* A response proves the model read the request: accept_request. *)
Accepted == [run EXCEPT !.accN = Len(run.delta), !.acc = View, !.bound = ""]

(* A provider failure retried in the same run. Before #6558 the retry rebuilt
   the original continuation, so the compacted rows were raw again. *)
GenerationFails ==
    /\ gw = "up" /\ ~stale
    /\ run.stage = "sent"
    /\ faults < MaxFaults
    /\ IF RetainOnRetry
         THEN /\ run' = [run EXCEPT !.stage = "ready"]
              /\ UNCHANGED cp
         ELSE /\ run' = [run EXCEPT !.stage = "ready", !.rcov = run.cov0, !.hasSum = FALSE,
                                    !.acc = run.acc \cup (run.rcov \ run.cov0)]
              /\ cp' = [cp EXCEPT !.hasSum = FALSE, !.scov = {}]
    /\ faults' = faults + 1
    /\ UNCHANGED <<rows, cov, pend, batch, gw, work, ghost, turn, compactions, crashes, resets>>

ModelCallsTool ==
    /\ gw = "up" /\ ~stale
    /\ run.stage = "sent"
    /\ ~run.tool
    /\ LET d == Append(run.delta, Row(C[run.t], "call", "")) IN
       /\ cp' = CpKeep("awaiting_tools", d)
       /\ run' = [Accepted EXCEPT !.stage = "tools", !.delta = d, !.tool = TRUE]
    /\ seen' = seen \cup View
    /\ UNCHANGED <<rows, cov, pend, batch, gw, work, safe, compacted, old, bounds>>

RunTool ==
    /\ gw = "up" /\ ~stale
    /\ run.stage = "tools"
    /\ run' = [run EXCEPT !.stage = "ran", !.delta = Append(@, Row(R[run.t], "result", C[run.t]))]
    /\ UNCHANGED <<durable, gw, work, ghost, bounds>>

CheckpointTools ==
    /\ gw = "up" /\ ~stale
    /\ run.stage = "ran"
    /\ cp' = CpKeep("tools_completed", run.delta)
    /\ run' = [run EXCEPT !.stage = "ready"]
    /\ UNCHANGED <<rows, cov, pend, batch, gw, work, ghost, bounds>>

ModelAnswers ==
    /\ gw = "up" /\ ~stale
    /\ run.stage = "sent"
    /\ LET d == Append(run.delta, Row(A[run.t], "assistant", "")) IN
       /\ cp' = CpKeep("final_response", d)
       /\ run' = [Accepted EXCEPT !.stage = "final", !.delta = d]
    /\ seen' = seen \cup View
    /\ UNCHANGED <<rows, cov, pend, batch, gw, work, safe, compacted, old, bounds>>

(* finish_turn: rows, the run's latest summary marker and the checkpoint clear
   in one commit. The answer after a recovered batch consumes it. *)
Finish ==
    /\ gw = "up" /\ ~stale
    /\ run.stage = "final"
    /\ LET s1 == rows \o run.delta IN
       rows' = IF run.hasSum THEN InsertAt(s1, Len(rows) + run.off, Marker) ELSE s1
    /\ cov' = run.rcov
    /\ cp' = NoCp
    /\ pend' = FALSE
    /\ batch' = 0
    /\ run' = NoRun
    /\ UNCHANGED <<gw, work, ghost, bounds>>

(* Explicit Stop materializes the checkpoint, then finish_turn clears the
   pending marker. *)
Stop ==
    /\ gw = "up" /\ ~stale
    /\ run.stage # "none"
    /\ faults < MaxFaults
    /\ LET m == Materialize(rows, cov, cp) IN
       /\ rows' = m.rows
       /\ cov' = m.cov
    /\ batch' = MarkedBatch(cp, batch)
    /\ cp' = NoCp
    /\ pend' = FALSE
    /\ run' = NoRun
    /\ pass' = 0
    /\ faults' = faults + 1
    /\ UNCHANGED <<gw, stale, ghost, turn, compactions, crashes, resets>>

(* ArchiveError or ContextWindowExceeded ends the run: restore the checkpoint,
   or close the pending input, then finish_turn (#7066). *)
CompactFails ==
    /\ gw = "up" /\ ~stale
    /\ run.stage = "ready"
    /\ faults < MaxFaults
    /\ LET m == Materialize(rows, cov, cp) IN
       /\ rows' = IF cp.phase = "none" /\ pend
                  THEN Append(m.rows, Row(Z[run.t], "assistant", "")) ELSE m.rows
       /\ cov' = m.cov
    /\ batch' = MarkedBatch(cp, batch)
    /\ cp' = NoCp
    /\ pend' = FALSE
    /\ run' = NoRun
    /\ pass' = 0
    /\ faults' = faults + 1
    /\ UNCHANGED <<gw, stale, ghost, turn, compactions, crashes, resets>>

(* A storage error ends the run but keeps its recovery data. *)
StorageFails ==
    /\ gw = "up" /\ ~stale
    /\ run.stage # "none"
    /\ faults < MaxFaults
    /\ run' = NoRun
    /\ faults' = faults + 1
    /\ pass' = 0
    /\ UNCHANGED <<durable, gw, stale, ghost, turn, compactions, crashes, resets>>

Crash ==
    /\ gw = "up"
    /\ crashes < MaxCrashes
    /\ gw' = "down"
    /\ run' = NoRun
    /\ pass' = 0
    /\ stale' = FALSE
    /\ crashes' = crashes + 1
    /\ UNCHANGED <<durable, ghost, turn, compactions, faults, resets>>

(* RecoveryCoordinator.scan materializes the checkpoint. An input with no
   checkpoint keeps its pending marker until the next turn closes it. *)
Scan ==
    /\ gw = "down"
    /\ LET m == Materialize(rows, cov, cp) IN
       /\ rows' = m.rows
       /\ cov' = m.cov
    /\ batch' = MarkedBatch(cp, batch)
    /\ pend' = IF cp.phase # "none" THEN FALSE ELSE pend
    /\ cp' = NoCp
    /\ gw' = "up"
    /\ UNCHANGED <<run, work, ghost, bounds>>

(* compact_idle_session commits its last pass under the session lock. TryCut holds
   its guards: no pending input, checkpoint or marked batch. *)
IdleCompact ==
    /\ gw = "up" /\ ~stale
    /\ run.stage = "none"
    /\ pass > 0
    /\ LET s == IdleRows IN
       /\ rows' = IF pass < Len(s) THEN InsertAt(rows, PositionOf(rows, s[pass + 1].id) - 1, Marker)
                  ELSE Append(rows, Marker)
       /\ cov' = cov \cup Prefix(s, pass)
       /\ compacted' = AddCompacted(Prefix(s, pass))
    /\ pass' = 0
    /\ compactions' = compactions + 1
    /\ UNCHANGED <<cp, pend, batch, gw, run, stale, seen, safe, old, turn, crashes, faults, resets>>

IdleFails ==
    /\ gw = "up" /\ ~stale
    /\ run.stage = "none"
    /\ pass > 0
    /\ pass' = 0
    /\ UNCHANGED <<durable, gw, run, stale, ghost, bounds>>

(* SessionState.reset replaces the session with a new generation. *)
Reset ==
    /\ gw = "up" /\ ~stale
    /\ resets < MaxResets
    /\ old' = old \cup VisIds(rows) \cup cov \cup Ids(cp.delta) \cup Ids(run.delta)
    /\ rows' = <<>> /\ cov' = {} /\ cp' = NoCp /\ pend' = FALSE /\ batch' = 0
    /\ stale' = (run.stage # "none" \/ pass > 0)
    /\ resets' = resets + 1
    /\ UNCHANGED <<gw, run, pass, seen, safe, compacted, turn, compactions, crashes, faults>>

(* Work from before the reset ends: its commit raises SessionConflictError. *)
StaleEnds ==
    /\ gw = "up" /\ stale
    /\ IF GenerationGuard THEN UNCHANGED <<rows, cov>>
       ELSE /\ rows' = rows \o run.delta
            /\ cov' = IF pass > 0 \/ run.hasSum THEN old ELSE cov
    /\ run' = NoRun
    /\ pass' = 0
    /\ stale' = FALSE
    /\ UNCHANGED <<cp, pend, batch, gw, ghost, bounds>>

CompactionStep ==
    \/ \E k \in 1..(2 + 6 * MaxTurns) : TryCut(k)
    \/ Compact \/ CompactFails \/ IdleCompact \/ IdleFails \/ StaleEnds
TurnStep ==
    \/ CompactionStep \/ SendRequest \/ GenerationFails \/ ModelCallsTool
    \/ RunTool \/ CheckpointTools \/ ModelAnswers \/ Finish

Next ==
    \/ TurnStep \/ StartRun \/ Stop \/ StorageFails \/ Crash \/ Scan \/ Reset

Spec == Init /\ [][Next]_vars

(* Steps that can happen do happen. Stop, crashes, resets and new turns stay optional. *)
FairSpec ==
    /\ Spec
    /\ WF_vars(pass > 0 /\ CompactionStep)
    /\ WF_vars(run.stage # "none" /\ TurnStep)

-----------------------------------------------------------------------------
Partition(s, c) == (c \cap RepIds(s) = {}) /\ (c \cup RepIds(s) = VisIds(s))

(* The summary and the replayed rows split the visible transcript: no row is
   lost, and none is both summarized and replayed. *)
DurablePartition == Partition(rows, cov)

(* The same holds for the state recovery would produce, so no crash point can
   leave a checkpoint whose restore breaks the split. *)
RecoverablePartition ==
    LET m == Materialize(rows, cov, cp) IN Partition(m.rows, m.cov)

(* A visible row is stored once. *)
UniqueRows ==
    \A i, j \in DOMAIN rows :
        (i # j /\ rows[i].kind # "marker") => rows[i].id # rows[j].id

(* A tool call and its result are on the same side of the cut. *)
PairsTogether ==
    \A i \in DOMAIN rows :
        rows[i].kind = "result" => ((rows[i].id \in cov) <=> (rows[i].call \in cov))

(* Tool output enters a summary only after the model read it, or after
   fitting replaced it with a notice. *)
UnreadOutputNeverSummarized ==
    (cov \cup cp.scov \cup run.rcov) \cap Results \subseteq seen \cup safe

(* Across retry, Stop and restart, no row is summarized by two successful compactions. *)
CompactedAtMostOnce == \A x \in AllIds : compacted[x] <= 1

(* After a reset, nothing from before it is stored, summarized or recoverable. *)
ResetClears ==
    (VisIds(rows) \cup cov \cup cp.scov \cup Ids(cp.delta)) \cap old = {}

(* A compaction commits, fails or is abandoned; it never keeps trying. So does the turn. *)
CompactionEnds == (pass > 0) ~> (pass = 0)
TurnEnds == (run.stage # "none") ~> (run.stage = "none")

-----------------------------------------------------------------------------
(* This design is one way to meet the general rules in Compaction.tla. Only the
   stored session row counts: a checkpoint and a running turn are not yet saved. *)
RowIds(s) ==
    LET kept == SelectSeq(s, LAMBDA r : r.kind # "marker") IN [i \in DOMAIN kept |-> kept[i].id]
General == INSTANCE Compaction WITH
    Msg <- AllIds,
    Pairs <- {<<C[t], R[t]>> : t \in Turns} \cup {<<C[t], I[t]>> : t \in Turns},
    history <- RowIds(rows),
    covered <- cov,
    visible <- RowIds(SubSeq(rows, LastMarker(rows) + 1, Len(rows))),
    retired <- old
FollowsGeneralRules == General!Spec
=============================================================================
