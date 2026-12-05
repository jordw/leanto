import Leanto.Explore
import Examples.Raft

/-!
# Exploring Raft

The same kind of model as `Examples.Explore.Paxos`, on `Examples.Raft.step`: `n`
nodes, the set of every packet sent (any may be delivered again, or never),
and budgets for the host's events: election timeouts, heartbeats, client
requests and crash-restarts, each fired at any node where it does something.
The state also keeps a ghost history of every `(term, leader)` election,
for election safety (a leader that steps down leaves no trace in the nodes).

`mutant` explores a copy of `step` whose voters forget `votedFor`, so a node
can vote twice in one term: the explorer must find two leaders of one term.
-/

namespace Examples.Explore.Raft
open Leanto.Explore
open Examples.Raft

deriving instance Hashable for Entry
deriving instance BEq, Hashable for Msg
deriving instance BEq, Hashable for Packet
deriving instance Hashable for Role

/-- The per-peer maps, as a list over `peers` (the only keys they hold). -/
def peerMap (n : Node) (m : Std.HashMap NodeId Index) : List (Option Index) := n.peers.map (m.get? ·)

instance : Hashable Node where
  hash n := hash (n.id, n.currentTerm, n.votedFor, n.log, n.role, n.commitIndex, n.leader, n.heard, n.votes,
    peerMap n n.nextIndex, peerMap n n.matchIndex)

instance : BEq Node where
  beq a b := a.id == b.id && a.currentTerm == b.currentTerm && a.votedFor == b.votedFor && a.log == b.log &&
    a.role == b.role && a.commitIndex == b.commitIndex && a.leader == b.leader && a.heard == b.heard &&
    a.votes == b.votes && a.peers == b.peers && peerMap a a.nextIndex == peerMap b b.nextIndex &&
    peerMap a a.matchIndex == peerMap b b.matchIndex

structure Config where
  /-- nodes -/
  nodes : Nat := 3
  /-- election timeouts that may fire in total -/
  timeouts : Nat := 2
  /-- heartbeats a leader may send in total -/
  heartbeats : Nat := 0
  /-- client requests in total, each a new command -/
  requests : Nat := 0
  /-- crash-restarts in total -/
  restarts : Nat := 0
  deriving Repr

structure State where
  nodes : Array Node
  /-- Every packet sent so far, newest first, no duplicates; a set. -/
  sent : List Packet
  /-- Budgets used: election timeouts, heartbeats, client requests, restarts. -/
  timeouts : Nat := 0
  heartbeats : Nat := 0
  requests : Nat := 0
  restarts : Nat := 0
  /-- Ghost: every election won, as (term, leader), newest first, no duplicates. -/
  elections : List (Term × NodeId) := []
  sentHash : UInt64 := 0
  nodesHash : UInt64 := 0
  deriving Inhabited

def nodeHash (i : Nat) (n : Node) : UInt64 := mixHash (hash i) (hash n)

/-- `BEq State` compares `sent` and `elections` as sets, so the hash must not
depend on their order: `sentHash` is a sum, and so is this. -/
def electionsHash (es : List (Term × NodeId)) : UInt64 := es.foldl (fun h e => h + hash e) 0

instance : Hashable State where
  hash s := mixHash (mixHash s.nodesHash s.sentHash)
    (hash (s.timeouts, s.heartbeats, s.requests, s.restarts, s.elections.length, electionsHash s.elections))

instance : BEq State where
  beq s t := s.nodesHash == t.nodesHash && s.sentHash == t.sentHash && s.timeouts == t.timeouts &&
    s.heartbeats == t.heartbeats && s.requests == t.requests && s.restarts == t.restarts &&
    s.nodes == t.nodes && s.sent.length == t.sent.length && s.sent.all t.sent.contains &&
    s.elections.length == t.elections.length && s.elections.all t.elections.contains

inductive Ev where
  | timeout (i : NodeId)
  | heartbeat (i : NodeId)
  | request (i : NodeId) (cmd : String)
  | restart (i : NodeId)
  | deliver (p : Packet)

def State.init (cfg : Config) : State :=
  let ids := List.range cfg.nodes
  let nodes := ids.map fun i => Node.init i (ids.filter (· != i))
  { nodes := nodes.toArray, sent := [],
    nodesHash := (nodes.zip ids).foldl (fun h (n, i) => h + nodeHash i n) 0 }

def State.send (s : State) (p : Packet) : State :=
  if s.sent.contains p then s else { s with sent := p :: s.sent, sentHash := s.sentHash + hash p }

def State.setNode (s : State) (i : NodeId) (n n' : Node) : State :=
  let s := { s with nodes := s.nodes.set! i n', nodesHash := s.nodesHash - nodeHash i n + nodeHash i n' }
  if n'.role == .leader && (n.role != .leader || n.currentTerm != n'.currentTerm)
     && !s.elections.contains (n'.currentTerm, i)
  then { s with elections := (n'.currentTerm, i) :: s.elections } else s

def State.apply (stepFn : Node → Event → Node × List Packet) (s : State) (i : NodeId) (e : Event) : State :=
  match s.nodes[i]? with
  | some n => let (n', out) := stepFn n e; out.foldl State.send (s.setNode i n n')
  | none => s

def events (cfg : Config) (s : State) : List Ev := Id.run do
  let mut evs := []
  for i in (List.range s.nodes.size).reverse do
    let n := s.nodes[i]!
    if s.restarts < cfg.restarts then evs := .restart i :: evs
    if n.role == .leader then
      if s.requests < cfg.requests then evs := .request i s!"c{s.requests}" :: evs
      if s.heartbeats < cfg.heartbeats then evs := .heartbeat i :: evs
    else if s.timeouts < cfg.timeouts then evs := .timeout i :: evs
  return evs ++ s.sent.foldl (fun acc p => .deliver p :: acc) []

def step (stepFn : Node → Event → Node × List Packet) (s : State) : Ev → State
  | .timeout i => { s.apply stepFn i .electionTimeout with timeouts := s.timeouts + 1 }
  | .heartbeat i => { s.apply stepFn i .heartbeat with heartbeats := s.heartbeats + 1 }
  | .request i cmd => { s.apply stepFn i (.clientRequest cmd) with requests := s.requests + 1 }
  | .restart i =>
    match s.nodes[i]? with
    | some n => { s.setNode i n n.restart with restarts := s.restarts + 1 }
    | none => s
  | .deliver p => s.apply stepFn p.dst (.recv p)

/-! ## Printing -/

def showLog (log : Array Entry) : String := "[" ++ ", ".intercalate (log.toList.map fun e => s!"{e.term}:{e.cmd}") ++ "]"

def showMsg : Msg → String
  | .requestVote t li lt => s!"requestVote t{t} (last {li}@t{lt})"
  | .vote t g => s!"vote t{t} {if g then "yes" else "no"}"
  | .appendEntries t pi pt es c => s!"append t{t} after {pi}@t{pt} {showLog es} commit {c}"
  | .appendReply t s i => s!"appendReply t{t} {if s then "ok" else "fail"} {i}"

def showEv : Ev → String
  | .timeout i => s!"n{i} election timeout"
  | .heartbeat i => s!"n{i} heartbeat"
  | .request i c => s!"n{i} client request {c}"
  | .restart i => s!"n{i} restarts"
  | .deliver p => s!"deliver n{p.src}→n{p.dst} {showMsg p.msg}"

def showRole : Role → String
  | .follower => "follower"
  | .candidate => "candidate"
  | .leader => "leader"

def showNode (n : Node) : String :=
  let voted := match n.votedFor with | some v => s!"n{v}" | none => "-"
  s!"n{n.id}: {showRole n.role} t{n.currentTerm}, voted {voted}, votes [{", ".intercalate (n.votes.reverse.map (s!"n{·}"))}], " ++
  s!"log {showLog n.log}, commit {n.commitIndex}{if n.heard then ", heard" else ""}"

def showState (s : State) : List String :=
  s.nodes.toList.map showNode ++
    if s.elections.isEmpty then [] else
      ["elections: " ++ ", ".intercalate (s.elections.reverse.map fun (t, l) => s!"t{t} n{l}")]

def note (s : State) (_ : Ev) (s' : State) : String :=
  let new := (s'.sent.take (s'.sent.length - s.sent.length)).reverse
  if new.isEmpty then "" else "sends " ++ ", ".intercalate (new.map fun p => s!"n{p.dst}: {showMsg p.msg}")

/-! ## Properties (as in `Examples.Raft`'s checkers, on explored states) -/

def electionSafety (s : State) : Bool :=
  s.elections.all fun (t, l) => s.elections.all fun (t', l') => t != t' || l == l'

def logMatching (s : State) : Bool :=
  s.nodes.all fun a => s.nodes.all fun b =>
    let common := (List.range (min a.log.size b.log.size + 1)).filter
      fun i => i > 0 && termAt a.log i == termAt b.log i
    match common.getLast? with
    | some i => a.log.extract 0 i == b.log.extract 0 i
    | none => true

def stateMachineSafety (s : State) : Bool :=
  s.nodes.all fun a => s.nodes.all fun b => isPrefix a.committed b.committed || isPrefix b.committed a.committed

def someLeader (s : State) : Bool := s.nodes.any (·.role == .leader)
def someCommitted (s : State) : Bool := s.nodes.any (·.commitIndex > 0)

def properties : List (Check State Ev) := [
  .invariant "electionSafety" electionSafety "at most one leader per term, ever (ghost history)",
  .invariant "logMatching" logMatching "logs agreeing on an entry's index and term agree up to it",
  .invariant "stateMachineSafety" stateMachineSafety "committed logs are prefixes of each other",
  .reachable "someLeader" someLeader "some node is leader",
  .reachable "someCommitted" someCommitted "some node has committed an entry"]

/-- The model, with the protocol's step as a parameter (for the mutant). -/
def spec (cfg : Config) (name := "raft") (stepFn : Node → Event → Node × List Packet := Examples.Raft.step) :
    Spec State Ev where
  name := name
  init := [State.init cfg]
  actions := events cfg
  step := step stepFn
  properties := properties
  showAction := showEv
  showState := showState
  note := note

/-- Raft (Examples.Raft.step) -/
@[leanto_explore] def raft (cfg : Config) : Spec State Ev := spec cfg

/-! ## Mutant: a voter that forgets whom it voted for -/

def onRequestVoteForgetful (n : Node) (src : NodeId) (term : Term) (lastIndex : Index) (lastTerm : Term) :
    Node × List Packet :=
  let upToDate := lastTerm > n.lastTerm || (lastTerm == n.lastTerm && lastIndex ≥ n.lastIndex)
  -- BUG: should also require `votedFor` to be `none` or `src`
  if term == n.currentTerm && upToDate then
    ({ n with votedFor := some src, heard := true }, [send n src (.vote n.currentTerm true)])
  else (n, [send n src (.vote n.currentTerm false)])

/-- `Examples.Raft.step` with `onRequestVoteForgetful`. -/
def stepForgetful (n : Node) : Event → Node × List Packet
  | .recv { src, msg, .. } =>
    let n := observeTerm n msg.term
    match msg with
    | .requestVote t li lt => onRequestVoteForgetful n src t li lt
    | .vote t g => onVote n src t g
    | .appendEntries t pi pt es c => onAppendEntries n src t pi pt es c
    | .appendReply t s i => onAppendReply n src t s i
  | e => Examples.Raft.step n e

/-- mutant: a voter can vote twice in one term -/
@[leanto_explore] def raftForgetfulVote (cfg : Config) : Spec State Ev := spec cfg "raft-forgetful-vote" stepForgetful

end Examples.Explore.Raft
