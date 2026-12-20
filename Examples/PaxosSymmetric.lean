import Leanto
import Examples.PaxosMachine
import Examples.Explore.PaxosMutant

/-!
# Paxos under `leanto check`: symmetry reduction and two proposers

`Examples/PaxosMachine.lean`'s machine, generalised over the bounds and the
protocol step, with the symmetry reduction of `Leanto.Machine` (`canon`).

**Which symmetries Paxos has.** A permutation of node ids commutes with the
protocol step only if it fixes every proposer: ballots are ordered by
`(round, node id)`, so swapping two proposers swaps who wins a tie, and each
proposer proposes its own value `v<i>`. The nodes that never propose (ids
`proposers … nodes-1`, acceptors only) are interchangeable: every
permutation of them is a symmetry. `canon` picks, among the images of a state
under those permutations, the one with the least `key`; `symAudit` lists all
of them, and `leanto check` verifies on every visited state that each
commutes with the step. With 3 nodes and 2 proposers there is one such node,
so the group is trivial: symmetry reduces nothing there, and 3 nodes with 2
proposers exceeds 5 million states (explorer, `--max-states`) either way.

Machines (all bounded models, every result about those bounds only):

* `paxosSym31`: 3 nodes, 1 proposer, reduced by swapping the two acceptors.
* `paxosSym41`: 4 nodes, 1 proposer, reduced by the 6 permutations of the
  three acceptors. Not tagged: far beyond a lane (the explorer's complete run
  has 354010 states).
* `paxosTwoProposers`: 2 nodes, 2 proposers, no timeouts; every invariant of
  `PaxosMachine`, `agreement` among them, with both proposers live. 49696
  states; not tagged, as `leanto check` takes minutes on it: tag it to run it.
* `paxosTwoProposersOwnValue` (tagged): the same bounds with the "own value" mutant
  (`Examples.Explore.PaxosMutant.stepOwnValue`: the proposer ignores the
  highest accepted value in the promises) and only `agreement` as invariant:
  it must fail, which is what makes the passing run above mean something.
-/

namespace Examples.PaxosSymmetric
open Leanto
open Examples.Paxos
open Examples.Explore.Paxos
open Examples.PaxosMachine

abbrev Cfg := Examples.Explore.Paxos.Config

/-! ## Permutations of node ids -/

/-- Every ordering of a list. -/
def perms : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => (perms xs).flatMap fun p =>
      (List.range (p.length + 1)).map fun k => p.take k ++ x :: p.drop k

/-- The image of node `i` under `π` (index ↦ image; beyond the list: itself). -/
def img (π : List Nat) (i : Nat) : Nat := π.getD i i

def mapBallot (π : List Nat) (b : Ballot) : Ballot := { b with node := img π b.node }

def mapAcc (π : List Nat) : Option (Ballot × Value) → Option (Ballot × Value)
  | none => none
  | some (b, v) => some (mapBallot π b, v)

def mapMsg (π : List Nat) : Msg → Msg
  | .prepare b => .prepare (mapBallot π b)
  | .promise b acc => .promise (mapBallot π b) (mapAcc π acc)
  | .nack b p => .nack (mapBallot π b) (mapBallot π p)
  | .accept b v => .accept (mapBallot π b) v
  | .accepted b => .accepted (mapBallot π b)
  | .decided v => .decided v

def mapPacket (π : List Nat) (p : Packet) : Packet :=
  { src := img π p.src, dst := img π p.dst, msg := mapMsg π p.msg }

/-- The node, renamed. `peers` is every id, so it is unchanged. -/
def mapNode (π : List Nat) (n : Node) : Node :=
  { n with
    id := img π n.id,
    promised := n.promised.map (mapBallot π),
    accepted := mapAcc π n.accepted,
    ballot := mapBallot π n.ballot,
    promises := n.promises.map fun (src, acc) => (img π src, mapAcc π acc),
    acks := n.acks.map (img π) }

/-- The network and the nodes, renamed (node `k` becomes node `π k`), with the
explorer's incremental hashes rebuilt. -/
def mapCore (π : List Nat) (s : State) : State :=
  let nodes := ((List.range s.nodes.size).map fun j => mapNode π s.nodes[π.idxOf j]!).toArray
  let sent := s.sent.map (mapPacket π)
  { nodes, sent, timeouts := s.timeouts,
    sentHash := (sent.map hash).foldl (· + ·) 0,
    nodesHash := ((List.range nodes.size).map fun j => nodeHash j nodes[j]!).foldl (· + ·) 0 }

def mapSt (π : List Nat) (s : St) : St := { s with core := mapCore π s.core }

/-- Proposals stay at their proposer (whose id `π` fixes). -/
def mapEv (π : List Nat) : Ev → Ev
  | .propose i => .propose i
  | .timeout i => .timeout (img π i)
  | .deliver p => .deliver (mapPacket π p)

/-- A total order key on states: nodes, the packets sorted, timeouts, lapses.
(`Repr` of every field, so equal keys are equal states up to packet order.) -/
def key (s : St) : String :=
  let nodes := (repr s.core.nodes.toList).pretty
  let sent := (s.core.sent.map fun p => (repr p).pretty).toArray.qsort (· < ·)
  s!"{nodes}|{sent}|{s.core.timeouts}|{s.lapses}"

/-- The permutations of the acceptor-only nodes, as full maps (proposers fixed). -/
def group (c : Cfg) : List (List Nat) :=
  (perms ((List.range c.nodes).drop c.proposers)).map fun p => List.range c.proposers ++ p

/-- Whether `a` comes strictly before `b` in the total order the reduction
uses: by the explorer's O(1) hash first (equal states have equal hashes), and
only for distinct states with equal hashes by `key`. -/
def before (a b : St) : Bool :=
  let ha := hash a
  let hb := hash b
  if ha != hb then ha < hb else !(a == b) && key a < key b

/-- The image of `s` with the least `before` order: the same for every state
of an orbit, since the images of an orbit are the same set. -/
def canonOf (gs : List (List Nat)) (s : St) : St :=
  match gs.map (mapSt · s) with
  | [] => s
  | c :: rest => rest.foldl (fun b x => if before x b then x else b) c

/-! ## The machines -/

/-- Paxos with the protocol step `stepFn` in the bounds `c`, reduced by the
acceptor-only nodes' permutations when `reduce`. -/
def machineOf (c : Cfg) (stepFn : Node → Event → Node × List Packet)
    (invs : List (MachineInvariant St)) (reduce : Bool) : Machine St Ev :=
  let gs := group c
  { init := { core := State.init c }
    step := stepSt c stepFn
    inputs := inputs c
    invariants := invs
    settled := fun s => s.core.timeouts == c.timeouts
    canon := if reduce then some (canonOf gs) else none
    symAudit := if reduce then gs.map fun π => ⟨mapSt π, mapEv π⟩ else [] }

def cfg31 : Cfg := { nodes := 3, proposers := 1, timeouts := 0 }
def cfg41 : Cfg := { nodes := 4, proposers := 1, timeouts := 0 }
def cfg22 : Cfg := { nodes := 2, proposers := 2, timeouts := 0 }
def cfg32 : Cfg := { nodes := 3, proposers := 2, timeouts := 0 }

/-- 3 nodes, 1 proposer, no timeouts, the two acceptors interchangeable. -/
@[leanto_machine] def paxosSym31 : Machine St Ev :=
  machineOf cfg31 Examples.Paxos.step (invariantsOf cfg31) true

/-- `paxosSym31` without the reduction (the machine of `PaxosMachine.lean`). -/
def paxosPlain31 : Machine St Ev := machineOf cfg31 Examples.Paxos.step (invariantsOf cfg31) false

/-- 4 nodes, 1 proposer, no timeouts, the three acceptors interchangeable. -/
def paxosSym41 : Machine St Ev :=
  machineOf cfg41 Examples.Paxos.step (invariantsOf cfg41) true

def paxosPlain41 : Machine St Ev := machineOf cfg41 Examples.Paxos.step (invariantsOf cfg41) false

/-- 2 nodes, 2 proposers, no timeouts: every invariant, agreement included. -/
def paxosTwoProposers : Machine St Ev :=
  machineOf cfg22 Examples.Paxos.step (invariantsOf cfg22) false

/-- The same bounds with the proposer ignoring the highest accepted value
(`stepOwnValue`): `agreement` must fail. -/
@[leanto_machine] def paxosTwoProposersOwnValue : Machine St Ev :=
  machineOf cfg22 Examples.Explore.PaxosMutant.stepOwnValue [⟨"agreement", agreementInv⟩] false

/-- 3 nodes, 2 proposers, no timeouts (not tagged: its state space is far
beyond a lane; see the module doc): only the one acceptor-only node, so no
reduction. -/
def paxosThreeTwo : Machine St Ev :=
  machineOf cfg32 Examples.Paxos.step (invariantsOf cfg32) true

end Examples.PaxosSymmetric
