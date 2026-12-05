import Leanto.Explore
import Specs.Paxos

/-!
# Exploring single-decree Paxos

A finite version of `Specs/Paxos.lean`'s `System`, built on
`Examples.Paxos.step` itself: `n` nodes `Node.init i [0, …, n-1]`, and the set
of every packet sent so far, any of which may be delivered (again) at any
time, or never. To keep it finite, nodes `0 … k-1` each propose once, their
own value `"v<i>"`, and at most `t` timeouts fire in total. These are
restrictions of the spec's `Step`, which allows any proposal and any
timeout at any time, so every run here is a run of the spec.

The network is a list without duplicates read as a set (`State`'s `BEq`
and `Hashable` ignore its order), so two runs that sent the same packets in
different orders reach the same state.

The step function is a parameter (`spec stepFn`), so a mutant of the
protocol (`Examples.Explore.PaxosMutant`) is explored with the same model.
`paxos` is tagged `@[leanto_explore]`: `Config`'s fields are its bounds
(`--nodes`, `--proposers`, `--timeouts`).
-/

namespace Examples.Explore.Paxos
open Leanto.Explore
open Examples.Paxos

deriving instance Hashable for Ballot
deriving instance BEq, Hashable for Msg
deriving instance BEq, Hashable for Packet
deriving instance Hashable for Phase
deriving instance BEq, Hashable for Node
instance : Inhabited Node := ⟨Node.init 0 []⟩

structure Config where
  /-- nodes, each an acceptor -/
  nodes : Nat := 3
  /-- nodes 0 … k-1 each propose once, their own value -/
  proposers : Nat := 2
  /-- timeouts that may fire in total -/
  timeouts : Nat := 0
  deriving Repr

structure State where
  nodes : Array Node
  /-- Every packet sent so far, newest first, no duplicates. Read as a set:
  `sentHash` and `BEq` ignore the order, so runs that sent the same packets
  in different orders reach the same state. (Prepending shares the list
  with the parent state: a sorted list would copy half of it per step.) -/
  sent : List Packet
  /-- Timeouts fired so far. -/
  timeouts : Nat := 0
  /-- The sum of the hashes of `sent`: an order-independent hash of the set,
  kept up to date as packets are added. -/
  sentHash : UInt64 := 0
  /-- The sum of `nodeHash i (nodes[i])`, kept up to date likewise. -/
  nodesHash : UInt64 := 0
  deriving Inhabited

/-- Equal nodes, timeouts, and the same set of packets. -/
instance : BEq State where
  beq s t := s.nodesHash == t.nodesHash && s.sentHash == t.sentHash && s.timeouts == t.timeouts &&
    s.nodes == t.nodes && s.sent.length == t.sent.length && s.sent.all t.sent.contains

def nodeHash (i : Nat) (n : Node) : UInt64 := mixHash (hash i) (hash n)

/-- O(1): both parts are maintained incrementally. -/
instance : Hashable State where
  hash s := mixHash (mixHash s.nodesHash s.sentHash) (hash s.timeouts)

inductive Ev where
  | propose (i : NodeId)
  | timeout (i : NodeId)
  | deliver (p : Packet)

def ownValue (i : NodeId) : Value := s!"v{i}"

def State.send (s : State) (p : Packet) : State :=
  if s.sent.contains p then s else { s with sent := p :: s.sent, sentHash := s.sentHash + hash p }

def State.init (cfg : Config) : State :=
  let ids := List.range cfg.nodes
  let nodes := (ids.map fun i => Node.init i ids).toArray
  { nodes, sent := [], nodesHash := (ids.map fun i => nodeHash i (Node.init i ids)).foldl (· + ·) 0 }

/-- Run one event at node `i` through the protocol's step; its packets join
the network. Mirrors `Spec.System.apply`. -/
def State.apply (stepFn : Node → Event → Node × List Packet) (s : State) (i : NodeId) (e : Event) : State :=
  match s.nodes[i]? with
  | some n =>
    let (n', out) := stepFn n e
    out.foldl State.send
      { s with nodes := s.nodes.set! i n', nodesHash := s.nodesHash - nodeHash i n + nodeHash i n' }
  | none => s

def events (cfg : Config) (s : State) : List Ev := Id.run do
  let mut evs := []
  for i in (List.range s.nodes.size).reverse do
    let n := s.nodes[i]!
    if s.timeouts < cfg.timeouts then
      match n.phase with
      | .preparing | .accepting _ => evs := .timeout i :: evs
      | _ => pure ()
    if i < cfg.proposers && n.proposal.isNone && n.chosen.isNone then evs := .propose i :: evs
  -- oldest packets first (`sent` is newest first)
  return evs ++ s.sent.foldl (fun acc p => .deliver p :: acc) []

def step (stepFn : Node → Event → Node × List Packet) (s : State) : Ev → State
  | .propose i => s.apply stepFn i (.propose (ownValue i))
  | .timeout i => { s.apply stepFn i .timeout with timeouts := s.timeouts + 1 }
  | .deliver p => s.apply stepFn p.dst (.recv p)

/-! ## Printing -/

def showBallot (b : Ballot) : String := s!"{b.round}.{b.node}"

def showAcc : Option (Ballot × Value) → String
  | none => "-"
  | some (b, v) => s!"{showBallot b}={v}"

def showMsg : Msg → String
  | .prepare b => s!"prepare {showBallot b}"
  | .promise b acc => s!"promise {showBallot b} (accepted {showAcc acc})"
  | .nack b p => s!"nack {showBallot b} (promised {showBallot p})"
  | .accept b v => s!"accept {showBallot b} {v}"
  | .accepted b => s!"accepted {showBallot b}"
  | .decided v => s!"decided {v}"

def showPacket (p : Packet) : String := s!"n{p.src}→n{p.dst} {showMsg p.msg}"

def showEv : Ev → String
  | .propose i => s!"n{i} proposes {ownValue i}"
  | .timeout i => s!"n{i} times out"
  | .deliver p => s!"deliver {showPacket p}"

def showPhase : Phase → String
  | .idle => "idle"
  | .preparing => "preparing"
  | .accepting v => s!"accepting {v}"
  | .done => "done"

def showOpt (f : α → String) : Option α → String
  | none => "-"
  | some a => f a

def showNode (n : Node) : String :=
  let promises := n.promises.reverse.map (s!"n{·.1}")
  let acks := n.acks.reverse.map (s!"n{·}")
  s!"n{n.id}: {showPhase n.phase}, ballot {showBallot n.ballot}, promised {showOpt showBallot n.promised}, " ++
  s!"accepted {showAcc n.accepted}, promises [{", ".intercalate promises}], acks [{", ".intercalate acks}], " ++
  s!"chosen {showOpt id n.chosen}"

def showState (s : State) : List String := s.nodes.toList.map showNode

/-- The packets an event sent (new to the network). -/
def note (s : State) (_ : Ev) (s' : State) : String :=
  let new := (s'.sent.take (s'.sent.length - s.sent.length)).reverse
  if new.isEmpty then "" else "sends " ++ ", ".intercalate (new.map fun p => s!"n{p.dst}: {showMsg p.msg}")

/-! ## Properties -/

/-- Agreement: no two nodes chose different values (`Spec.agreement`'s
body, on one state; see `agreement_iff`). -/
def agreement (s : State) : Bool :=
  s.nodes.all fun a => s.nodes.all fun b =>
    match a.chosen, b.chosen with
    | some v, some w => v == w
    | _, _ => true

/-- A node's chosen value never changes once set. -/
def stableAgreement (s : State) (_ : Ev) (s' : State) : Bool :=
  (s.nodes.zip s'.nodes).all fun (a, b) =>
    match a.chosen with
    | some v => b.chosen == some v
    | none => true

def someDecided (s : State) : Bool := s.nodes.any (·.chosen.isSome)

def properties : List (Check State Ev) := [
  .invariant "agreement" agreement "no two nodes chose different values (Spec.agreement)",
  .transition "stableAgreement" stableAgreement "a node's chosen value never changes once set",
  .reachable "someDecided" someDecided "some node has chosen a value"]

/-- The model, with the protocol's step as a parameter (for the mutants). -/
def spec (cfg : Config) (name := "paxos") (stepFn : Node → Event → Node × List Packet := Examples.Paxos.step) :
    Spec State Ev where
  name := name
  init := [State.init cfg]
  actions := events cfg
  step := step stepFn
  properties := properties
  showAction := showEv
  showState := showState
  note := note

/-- single-decree Paxos (Examples.Paxos.step) -/
@[leanto_explore] def paxos (cfg : Config) : Spec State Ev := spec cfg

/-! ## The executable `agreement` is `Spec.agreement`'s body

`toSystem` reads an explored state as a `Spec.System`: node `i` is the
array's `i`-th node, and nodes past the array are untouched (`Node.init`).
-/

def toSystem (peers : List NodeId) (s : State) : Spec.System :=
  { nodes := fun i => s.nodes[i]?.getD (Node.init i peers), sent := s.sent }

theorem agreement_iff (peers : List NodeId) (s : State) :
    agreement s = true ↔
      ∀ i j v w, ((toSystem peers s).nodes i).chosen = some v →
        ((toSystem peers s).nodes j).chosen = some w → v = w := by
  have hget : ∀ i, ((toSystem peers s).nodes i).chosen = (s.nodes[i]?.bind (·.chosen)) := by
    intro i
    simp only [toSystem]
    cases h : s.nodes[i]? <;> simp [Node.init]
  simp only [hget, agreement, Array.all_eq_true]
  constructor
  · intro h i j v w hv hw
    simp only [Option.bind_eq_some_iff] at hv hw
    obtain ⟨a, ha, hav⟩ := hv
    obtain ⟨b, hb, hbw⟩ := hw
    rw [Array.getElem?_eq_some_iff] at ha hb
    obtain ⟨hi, rfl⟩ := ha
    obtain ⟨hj, rfl⟩ := hb
    have := h i hi j hj
    rw [hav, hbw] at this
    simpa using this
  · intro h i hi j hj
    cases hv : s.nodes[i].chosen <;> cases hw : s.nodes[j].chosen <;> simp only []
    rename_i v w
    have := h i j v w (by simp [Array.getElem?_eq_getElem hi, hv]) (by simp [Array.getElem?_eq_getElem hj, hw])
    simp [this]

end Examples.Explore.Paxos
