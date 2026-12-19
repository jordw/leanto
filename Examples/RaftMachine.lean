import Leanto
import Examples.Explore.Raft

/-!
# Raft as a machine for `leanto check`

`Examples.Raft.step` (the protocol itself, unchanged) in a bounded model for
`leanto check` (`Leanto.Machine`): 3 nodes, at most 2 election timeouts in
all (so terms stay at or below 2), no heartbeats, client requests or
restarts, and the network of `Examples.Explore.Raft`: the set of every
packet sent, any of which may be delivered again, or never.

The state is the explorer's own state (`Examples.Explore.Raft.State`, its
`events` give which inputs are enabled and `Explore.Raft.step` what they
do), plus a ghost list of the transition specs a step broke. The explorer
walks an event list built per state; a machine has one fixed input list, so
`alphabet` lists every packet that can occur within the bounds, and
`packetsInAlphabet` is an invariant: a bound too small to hold a packet
the protocol sent fails the check rather than quietly narrowing the model.

Every result is about the bounded model only: these bounds, and no log
entries (no client requests, so every log is empty and the log-replication
specs are not exercised).

The invariants and the specs they correspond to
(`proposals/RaftTransitions.lean`, `Specs/Raft.lean`):

* `electionSafety`: at most one leader per term (`Specs/Raft.lean`);
* `transitionSpecsHold`: no step broke `termMonotone`, `voteStable`,
  `leaderNeedsQuorum`, `leaderAppendOnly` or `commitMonotone`: a ghost
  flag set where the node changes, since a state invariant cannot see two
  states;
* `leaderHasQuorumVotes`: a leader's `votes` reach the quorum
  (`leaderNeedsQuorum` as a state fact);
* `grantedVotesRecorded`: a granted vote in the network is still on the
  voter's books: its term is later, or equal with `votedFor` the candidate
  (`grantRecordsVote` and `voteStable` as one state fact: one vote per term);
* `candidatesVoteForThemselves`: a candidate or leader's `votedFor` is itself.

`grantRequiresUpToDate` is vacuous with empty logs; `commitMonotone` and
`leaderAppendOnly` hold trivially without requests. A larger bound would
exercise them, at the cost of the certificate re-check, which is quadratic in
the states.
-/

namespace Examples.RaftMachine
open Leanto
open Examples.Raft
open Examples.Explore.Raft

deriving instance BEq for Ev

/-- The bounded model: 3 nodes and 2 election timeouts, nothing else. -/
def cfg : Examples.Explore.Raft.Config := { nodes := 3, timeouts := 2 }

/-- The explorer's state, and the transition specs a step has broken (by
name; empty in every state if the protocol keeps them). -/
structure St where
  core : State
  lapses : List String := []

instance : BEq St := ⟨fun a b => a.core == b.core && a.lapses == b.lapses⟩
instance : Hashable St := ⟨fun s => mixHash (hash s.core) (hash s.lapses)⟩

/-- Which of `RaftTransitions`' node-level specs the step from `n` to `n'`
broke. -/
def lapsesOf (n n' : Node) : List String :=
  (if n.currentTerm ≤ n'.currentTerm then [] else ["termMonotone"]) ++
  (if n'.currentTerm == n.currentTerm then
    (match n.votedFor with
     | some c => if n'.votedFor == some c then [] else ["voteStable"]
     | none => [])
   else []) ++
  (if n.role != .leader && n'.role == .leader && n'.votes.length < quorum n' then ["leaderNeedsQuorum"] else []) ++
  (if n.role == .leader && n'.role == .leader && !(n.log.toList.isPrefixOf n'.log.toList)
   then ["leaderAppendOnly"] else []) ++
  (if n.commitIndex ≤ n'.commitIndex then [] else ["commitMonotone"])

/-- The node an event runs at (`restart` is the host's, not `step`'s). -/
def target : Ev → Option NodeId
  | .timeout i | .heartbeat i | .request i _ => some i
  | .deliver p => some p.dst
  | .restart _ => none

/-- `Explore.Raft.step`, recording the transition specs it broke. An event
is enabled when the explorer's `events` lists it. -/
def stepSt (s : St) (e : Ev) : Option St :=
  if !(events cfg s.core).contains e then none
  else
    let core' := Examples.Explore.Raft.step Examples.Raft.step s.core e
    let lapses := match target e with
      | some i => match s.core.nodes[i]?, core'.nodes[i]? with
        | some n, some n' => lapsesOf n n'
        | _, _ => []
      | none => []
    some { core := core', lapses := s.lapses ++ lapses.filter (!s.lapses.contains ·) }

/-- Every packet that can be sent with at most 2 election timeouts and
empty logs: requests, votes, heartbeat appends and their replies at terms
0 to 2, between any two nodes. -/
def alphabet : List Packet :=
  let ids := List.range cfg.nodes
  let terms := List.range (cfg.timeouts + 1)
  (ids.flatMap fun a => (ids.filter (· != a)).flatMap fun b =>
    terms.flatMap fun t =>
      [ { src := a, dst := b, msg := .requestVote t 0 0 },
        { src := a, dst := b, msg := .vote t true },
        { src := a, dst := b, msg := .vote t false },
        { src := a, dst := b, msg := .appendEntries t 0 0 #[] 0 },
        { src := a, dst := b, msg := .appendReply t true 0 },
        { src := a, dst := b, msg := .appendReply t false 0 } ])

/-- The bounded input list: every host event at every node, and the
delivery of every packet of the alphabet (enabled once it is sent). -/
def inputs : List Ev :=
  (List.range cfg.nodes).map .timeout ++ alphabet.map .deliver

/-! ## Invariants -/

def packetsInAlphabet (s : St) : Bool := s.core.sent.all alphabet.contains

def electionSafe (s : St) : Bool := electionSafety s.core

def transitionSpecsHold (s : St) : Bool := s.lapses.isEmpty

def leaderHasQuorumVotes (s : St) : Bool :=
  s.core.nodes.all fun n => n.role != .leader || quorum n ≤ n.votes.length

def candidatesVoteForThemselves (s : St) : Bool :=
  s.core.nodes.all fun n => n.role == .follower || n.votedFor == some n.id

/-- A granted vote still on the books: the voter's term moved on, or it is
the same term and the voter's `votedFor` is the candidate. -/
def grantedVotesRecorded (s : St) : Bool :=
  s.core.sent.all fun p =>
    match p.msg, s.core.nodes[p.src]? with
    | .vote t true, some voter =>
      voter.currentTerm > t || (voter.currentTerm == t && voter.votedFor == some p.dst)
    | _, _ => true

/-! ## Printing (a trace is JSON: states and inputs as the explorer prints them) -/

structure NodeV where
  id : Nat
  role : String
  term : Nat
  votedFor : Option Nat
  votes : List Nat
  log : List String
  commit : Nat
  deriving EncodeJson

structure StV where
  nodes : List NodeV
  sent : List String
  timeouts : Nat
  elections : List (Nat × Nat)
  lapses : List String
  deriving EncodeJson

def view (s : St) : StV :=
  { nodes := s.core.nodes.toList.map fun n =>
      { id := n.id, role := showRole n.role, term := n.currentTerm, votedFor := n.votedFor,
        votes := n.votes.reverse, log := n.log.toList.map fun e => s!"{e.term}:{e.cmd}", commit := n.commitIndex },
    sent := s.core.sent.reverse.map fun p => s!"n{p.src}→n{p.dst} {showMsg p.msg}",
    timeouts := s.core.timeouts, elections := s.core.elections.reverse, lapses := s.lapses }

instance : EncodeJson St := ⟨fun s => encodeJson (view s), false⟩
instance : EncodeJson Ev := ⟨fun e => EncodeJson.str (showEv e), false⟩

/-- Raft's leader election (`Examples.Raft.step`) over 3 nodes and at most
2 election timeouts, with every packet ever sent deliverable at any time.
Bounded model: only these inputs and these bounds; no log entries. -/
@[leanto_machine] def raftElection : Machine St Ev where
  init := { core := State.init cfg }
  step := stepSt
  inputs := inputs
  invariants := [
    ⟨"electionSafety", electionSafe⟩,
    ⟨"transitionSpecsHold", transitionSpecsHold⟩,
    ⟨"leaderHasQuorumVotes", leaderHasQuorumVotes⟩,
    ⟨"grantedVotesRecorded", grantedVotesRecorded⟩,
    ⟨"candidatesVoteForThemselves", candidatesVoteForThemselves⟩,
    ⟨"packetsInAlphabet", packetsInAlphabet⟩]
  settled s := s.core.timeouts == cfg.timeouts

end Examples.RaftMachine
