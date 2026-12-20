import Leanto
import Examples.Explore.Raft

/-!
# Raft as a machine for `leanto check`

`Examples.Raft.step` (the protocol itself, unchanged) in a bounded model for
`leanto check` (`Leanto.Machine`): 3 nodes, at most 2 election timeouts in
all (so terms stay at or below 2), no heartbeats, client requests or
restarts, and the network of `Examples.Explore.Raft`: the set of every
packet sent, any of which may be delivered again, or never.

The state is a canonical form of the explorer's own state
(`Examples.Explore.Raft.State`, whose `events` give which inputs are
enabled and `Explore.Raft.step` what they do), plus a ghost list of the
transition specs a step broke. The explorer walks an event list built per
state; a machine has one fixed input list, so `alphabet` lists every
packet that can occur within the bounds, and `packetsInAlphabet` is an
invariant: a bound too small to hold a packet the protocol sent fails the
check rather than quietly narrowing the model.

Canonical form: the explorer compares `sent` and `elections` as sets (and
`BEq Node` compares the per-peer maps by value, not by tree shape), which
is not lawful, so `Machine.checkCertificate_sound`'s `LawfulBEq` cannot be
had for the explorer's state directly. This machine's state therefore
stores, instead of the explorer's fields:

* `sent` and `elections` sorted and deduplicated (by an injective packet
  key, resp. lexicographic order), maintained by canonicalising after
  every explorer step (`ofExplore`); the explorer's own step functions
  only test membership in these lists, so their order cannot affect what
  a step does;
* each node's `nextIndex`/`matchIndex` as the list of values at its
  `peers`, in peer order (the explorer's `peerMap`), instead of the AVL
  tree, whose shape depends on insertion history;
* no hash fields from the explorer state; two redundant sum fingerprints
  (`nodesHash`, `sentHash`), recomputed from the other fields by `mkSt`,
  sit first so the derived-by-`decide` equality below rejects most
  unequal states on two `UInt64` compares.

Equality on the canonical state is structural (`decide (a = b)`, after the
fingerprints), hence lawful: equal states are structurally equal. This is
the same identification the explorer's set-style `BEq` made — two runs
reaching the same nodes, the same set of sent packets and the same
elections, in any order, are one state — so the reachable-state count is
unchanged. `Examples.Raft.step` itself is untouched; the wrapper only
converts to and from the explorer's state around its step, and the
conversion preserves every field its step reads (per-peer map values are
rebuilt from the peer lists, so `getD` answers the same).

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

The certificate is discharged at the end of this file
(`raftElection_certified`, by `native_decide`: compiler-trusted, like the
other machines'), and `raftElection_invariants` lifts it to every
reachable state of the bounded model.
-/

namespace Examples.RaftMachine
open Leanto
open Examples.Raft
open Examples.Explore.Raft

deriving instance DecidableEq for Examples.Raft.Entry
deriving instance DecidableEq for Examples.Raft.Role
deriving instance DecidableEq for Examples.Raft.Msg
deriving instance DecidableEq for Examples.Raft.Packet
deriving instance DecidableEq for Ev

/-- The bounded model: 3 nodes and 2 election timeouts, nothing else. -/
def cfg : Examples.Explore.Raft.Config := { nodes := 3, timeouts := 2 }

/-! ## The canonical state -/

/-- A node as the explorer's `BEq` sees it: every scalar field verbatim
(order-sensitive ones like `votes` included, as before), but the per-peer
maps as their values at `peers` in peer order, not as AVL trees. -/
structure CNode where
  id : Nat
  peers : List Nat
  currentTerm : Nat
  votedFor : Option Nat
  log : Array Entry
  role : Role
  commitIndex : Nat
  leader : Option Nat
  heard : Bool
  votes : List Nat
  nextIndex : List (Option Nat)
  matchIndex : List (Option Nat)
  deriving DecidableEq, Hashable

/-- The machine's state: a canonical, structural form of
`Examples.Explore.Raft.State` (see the module doc). `sent` and
`elections` are sorted and deduplicated; `nodesHash`/`sentHash` are
redundant fingerprints recomputed by `mkSt` (they are fields, so
structural equality includes them, but canonical states always carry the
recomputed values). -/
structure St where
  nodesHash : UInt64
  sentHash : UInt64
  nodes : List CNode
  sent : List Packet
  timeouts : Nat
  heartbeats : Nat
  requests : Nat
  restarts : Nat
  elections : List (Nat × Nat)
  lapses : List String := []
  deriving DecidableEq, Hashable

/-- Structural equality, fingerprints first so unequal states usually
disagree on the first compare. -/
instance instBEqSt : BEq St :=
  ⟨fun a b => a.nodesHash == b.nodesHash && a.sentHash == b.sentHash && decide (a = b)⟩

/-- Structural equality is lawful, which (with the fingerprints checked
first) is exactly the `LawfulBEq` the certificate theorem needs. -/
instance : LawfulBEq St where
  eq_of_beq h := by
    rename_i a b
    exact of_decide_eq_true ((Bool.and_eq_true _ _).mp h).2
  rfl := by
    intro a
    show (a.nodesHash == a.nodesHash && a.sentHash == a.sentHash &&
      decide (a = a)) = true
    simp

/-- Build a canonical state, computing the fingerprints from the rest. -/
def mkSt (nodes : List CNode) (sent : List Packet) (timeouts heartbeats requests restarts : Nat)
    (elections : List (Nat × Nat)) (lapses : List String := []) : St :=
  { nodesHash := (nodes.zipIdx).foldl (fun h p => h + mixHash (hash p.2) (hash p.1)) 0,
    sentHash := sent.foldl (fun h p => h + hash p) 0,
    nodes, sent, timeouts, heartbeats, requests, restarts, elections, lapses }

/-- An injective key for a string, as naturals (length first, then the
characters), for sorting packets. -/
def strKey (s : String) : List Nat := s.toList.length :: s.toList.map Char.toNat

/-- An injective key for a log entry (see `strKey`). -/
def entryKey (e : Entry) : List Nat := e.term :: strKey e.cmd

/-- An injective key for a message: a tag, then the fields in order, with
string/entry payloads length-prefixed so the encoding parses back
unambiguously. Two packets share a key only if they are the same packet,
so sorting by key and deduplicating gives a canonical representative of
the packet set. -/
def msgKey : Msg → List Nat
  | .requestVote t li lt => [0, t, li, lt]
  | .vote t g => [1, t, if g then 1 else 0]
  | .appendEntries t pi pt es c =>
      [2, t, pi, pt, es.size] ++ es.toList.flatMap entryKey ++ [c]
  | .appendReply t s i => [3, t, if s then 1 else 0, i]

/-- An injective key for a packet (see `msgKey`). -/
def packetKey (p : Packet) : List Nat := p.src :: p.dst :: msgKey p.msg

/-- Deduplicate a list by `BEq`, keeping first occurrences. -/
def dedupList [BEq α] : List α → List α
  | [] => []
  | x :: xs => x :: (dedupList xs).filter (fun y => !(x == y))

/-- The canonical form of a packet list: sorted by `packetKey`,
deduplicated. -/
def canonPackets (ps : List Packet) : List Packet :=
  dedupList (((ps.map fun p => (packetKey p, p)).mergeSort (fun a b => a.1 ≤ b.1)).map Prod.snd)

/-- The canonical form of an elections list: sorted lexicographically,
deduplicated. -/
def canonElections (es : List (Nat × Nat)) : List (Nat × Nat) :=
  dedupList (es.mergeSort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2))

/-- The canonical node for an explorer node (`peerMap` for the maps). -/
def cnodeOf (n : Node) : CNode :=
  { id := n.id, peers := n.peers, currentTerm := n.currentTerm, votedFor := n.votedFor,
    log := n.log, role := n.role, commitIndex := n.commitIndex, leader := n.leader,
    heard := n.heard, votes := n.votes,
    nextIndex := peerMap n n.nextIndex, matchIndex := peerMap n n.matchIndex }

/-- The per-peer map holding the given values at `peers` (absent where the
value is `none`, as in the explorer's maps). -/
def mapOfPeers (peers : List Nat) (vals : List (Option Nat)) : Leanto.Map Nat Nat :=
  (peers.zip vals).foldl (fun m pv => match pv.2 with
    | some v => m.insert pv.1 v
    | none => m) {}

/-- An explorer node from a canonical node: the maps hold the canonical
per-peer values, so every `getD` the protocol does answers as it did for
the explorer node this canonical node came from. -/
def nodeOfC (n : CNode) : Node :=
  { id := n.id, peers := n.peers, currentTerm := n.currentTerm, votedFor := n.votedFor,
    log := n.log, role := n.role, commitIndex := n.commitIndex, leader := n.leader,
    heard := n.heard, votes := n.votes,
    nextIndex := mapOfPeers n.peers n.nextIndex,
    matchIndex := mapOfPeers n.peers n.matchIndex }

/-- The explorer's state for a canonical state, with its hash fields
recomputed in the explorer's own (order-independent) sums. -/
def toExplore (s : St) : State :=
  let nodes := s.nodes.map nodeOfC
  { nodes := nodes.toArray, sent := s.sent, timeouts := s.timeouts,
    heartbeats := s.heartbeats, requests := s.requests, restarts := s.restarts,
    elections := s.elections, sentHash := s.sentHash,
    nodesHash := (nodes.zipIdx).foldl (fun h p => h + nodeHash p.2 p.1) 0 }

/-- The canonical state for an explorer's state. -/
def ofExplore (s : State) (lapses : List String := []) : St :=
  mkSt (s.nodes.toList.map cnodeOf) (canonPackets s.sent) s.timeouts s.heartbeats
    s.requests s.restarts (canonElections s.elections) lapses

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
is enabled when the explorer's `events` lists it. The explorer steps on
the reconstructed state and the result is canonicalised, so every
reachable machine state is in canonical form. -/
def stepSt (s : St) (e : Ev) : Option St :=
  let core := toExplore s
  if !(events cfg core).contains e then none
  else
    let core' := Examples.Explore.Raft.step Examples.Raft.step core e
    let lapses := match target e with
      | some i => match core.nodes[i]?, core'.nodes[i]? with
        | some n, some n' => lapsesOf n n'
        | _, _ => []
      | none => []
    some (ofExplore core' (s.lapses ++ lapses.filter (!s.lapses.contains ·)))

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

def packetsInAlphabet (s : St) : Bool := s.sent.all alphabet.contains

def electionSafe (s : St) : Bool :=
  s.elections.all fun (t, l) => s.elections.all fun (t', l') => t != t' || l == l'

def transitionSpecsHold (s : St) : Bool := s.lapses.isEmpty

/-- `Examples.Raft.quorum` for a canonical node (same formula). -/
def quorumC (n : CNode) : Nat := (n.peers.length + 1) / 2 + 1

def leaderHasQuorumVotes (s : St) : Bool :=
  s.nodes.all fun n => n.role != .leader || quorumC n ≤ n.votes.length

def candidatesVoteForThemselves (s : St) : Bool :=
  s.nodes.all fun n => n.role == .follower || n.votedFor == some n.id

/-- A granted vote in the network still on the books: the voter's term
moved on, or it is the same term and the voter's `votedFor` is the
candidate. -/
def grantedVotesRecorded (s : St) : Bool :=
  s.sent.all fun p =>
    match p.msg, s.nodes[p.src]? with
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
  { nodes := s.nodes.map fun n =>
      { id := n.id, role := showRole n.role, term := n.currentTerm, votedFor := n.votedFor,
        votes := n.votes.reverse, log := n.log.toList.map fun e => s!"{e.term}:{e.cmd}", commit := n.commitIndex },
    sent := s.sent.map fun p => s!"n{p.src}→n{p.dst} {showMsg p.msg}",
    timeouts := s.timeouts, elections := s.elections, lapses := s.lapses }

instance : EncodeJson St := ⟨fun s => encodeJson (view s), false⟩
instance : EncodeJson Ev := ⟨fun e => EncodeJson.str (showEv e), false⟩

/-- Raft's leader election (`Examples.Raft.step`) over 3 nodes and at most
2 election timeouts, with every packet ever sent deliverable at any time.
Bounded model: only these inputs and these bounds; no log entries. -/
@[leanto_machine] def raftElection : Machine St Ev where
  init := ofExplore (State.init cfg)
  step := stepSt
  inputs := inputs
  invariants := [
    ⟨"electionSafety", electionSafe⟩,
    ⟨"transitionSpecsHold", transitionSpecsHold⟩,
    ⟨"leaderHasQuorumVotes", leaderHasQuorumVotes⟩,
    ⟨"grantedVotesRecorded", grantedVotesRecorded⟩,
    ⟨"candidatesVoteForThemselves", candidatesVoteForThemselves⟩,
    ⟨"packetsInAlphabet", packetsInAlphabet⟩]
  settled s := s.timeouts == cfg.timeouts

/-- The certificate, discharged by `native_decide`: this trusts the Lean
compiler (a generated `…._native.native_decide.ax_…` axiom), unlike leanto's
kernel-checked proofs. It says the breadth-first search's visited set
(`raftElection.bfs.visitedList`, recomputed here) contains the initial
state, satisfies every invariant, and is closed under `stepSt` for every
input in the bounded list — so by `Machine.checkCertificate_sound` every
invariant holds on every reachable state of the bounded model. -/
theorem raftElection_certified : raftElection.certified = true := by native_decide

/-- Every invariant on every reachable state of the bounded model
(3 nodes, at most 2 election timeouts, no log entries; inputs from
`raftElection.inputs` only). -/
theorem raftElection_invariants (s : St) (hr : raftElection.Reachable s) :
    raftElection.AllInvariants s :=
  raftElection.invariant_of_certified raftElection_certified hr

end Examples.RaftMachine
