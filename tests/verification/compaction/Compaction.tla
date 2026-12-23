----------------------------- MODULE Compaction -----------------------------
(* What correct compaction means for any agent that summarizes the older part of
   a conversation and shows the model the summary plus the rest.

   The state is what has been saved. Work in progress is not part of it, so a
   crash, a retry or a failed compaction is a step that changes nothing here. An
   implementation is correct if each of its commits is a Commit or a Reset. *)
EXTENDS Naturals, Sequences

CONSTANTS
    Msg,    \* message identities
    Pairs   \* <<call, result>>: possible results of each tool call

VARIABLES
    history,  \* saved messages, oldest first
    covered,  \* messages the summary stands for
    visible,  \* messages shown to the model after the summary, oldest first
    retired   \* messages from before a reset

vars == <<history, covered, visible, retired>>

Ids(s) == {s[i] : i \in DOMAIN s}
First(s, n) == SubSeq(s, 1, n)
Rest(s, n) == SubSeq(s, n + 1, Len(s))

(* A covered call has a covered result, so no result is shown without its call. *)
Whole(c) == \A p \in Pairs : p[1] \in c => \E q \in Pairs : q[1] = p[1] /\ q[2] \in c

Init ==
    /\ visible = history
    /\ covered = {}
    /\ retired = {}

(* One atomic commit: save new messages, then let the summary take over the
   oldest visible ones. Either part may be empty. *)
Commit ==
    LET new == Rest(history', Len(history))
        shown == visible \o new
        taken == Len(shown) - Len(visible')
    IN /\ Len(history') >= Len(history)
       /\ First(history', Len(history)) = history
       /\ Ids(new) \subseteq Msg \ (Ids(history) \cup retired)
       /\ \A i, j \in DOMAIN new : i # j => new[i] # new[j]
       /\ taken >= 0
       /\ visible' = Rest(shown, taken)
       /\ covered' = covered \cup Ids(First(shown, taken))
       /\ Whole(covered')
       /\ retired' = retired

(* Nothing saved survives. Unsaved messages may be retired along with it. *)
Reset ==
    /\ history' = <<>>
    /\ covered' = {}
    /\ visible' = <<>>
    /\ retired \cup Ids(history) \subseteq retired'

Spec == Init /\ [][Commit \/ Reset]_vars

-----------------------------------------------------------------------------
(* Nothing is lost and nothing is both summarized and shown. *)
Partition ==
    /\ covered \cup Ids(visible) = Ids(history)
    /\ covered \cap Ids(visible) = {}

(* The summary stands for the oldest messages. The rest is shown in order. *)
KeepsRecent == visible = Rest(history, Len(history) - Len(visible))

SavedOnce == \A i, j \in DOMAIN history : i # j => history[i] # history[j]
ToolRoundsWhole == Whole(covered)
ResetClears == Ids(history) \cap retired = {}

-----------------------------------------------------------------------------
(* One message or one compaction at a time, so TLC can enumerate this spec alone. *)
ExamplePairs == {<<"c1", "r1">>, <<"c2", "r2">>}

Append1(m) ==
    /\ m \notin Ids(history) \cup retired
    /\ \A p \in Pairs : p[2] = m => p[1] \in Ids(history)
    /\ history' = Append(history, m)
    /\ visible' = Append(visible, m)
    /\ UNCHANGED <<covered, retired>>

Compact(n) ==
    /\ n <= Len(visible)
    /\ Whole(covered \cup Ids(First(visible, n)))
    /\ covered' = covered \cup Ids(First(visible, n))
    /\ visible' = Rest(visible, n)
    /\ UNCHANGED <<history, retired>>

Clear == retired' = retired \cup Ids(history) /\ Reset

Stepwise ==
    /\ history = <<>> /\ Init
    /\ [][(\E m \in Msg : Append1(m)) \/ (\E n \in 1..Len(history) : Compact(n)) \/ Clear]_vars
=============================================================================
