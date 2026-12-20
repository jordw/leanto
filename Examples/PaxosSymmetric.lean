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

/-- The nodes and the network, renamed (node `k` becomes node `π k`), back in
`PaxosMachine`'s canonical form (`mkSt`, `canonPackets`). -/
def mapSt (π : List Nat) (s : St) : St :=
  mkSt ((List.range s.nodes.length).map fun j => mapNode π (s.nodes.getD (π.idxOf j) (Node.init 0 [])))
    (canonPackets (s.sent.map (mapPacket π))) s.timeouts s.lapses

/-- Proposals stay at their proposer (whose id `π` fixes). -/
def mapEv (π : List Nat) : Ev → Ev
  | .propose i => .propose i
  | .timeout i => .timeout (img π i)
  | .deliver p => .deliver (mapPacket π p)

/-- A total order key on states (`Repr` of every field; `sent` is already
canonical), used only to break ties between distinct states of equal hash. -/
def key (s : St) : String :=
  s!"{(repr s.nodes).pretty}|{(repr s.sent).pretty}|{s.timeouts}|{s.lapses}"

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
  { init := ofExplore (State.init c)
    step := stepSt c stepFn
    inputs := inputs c
    invariants := invs
    settled := fun s => s.timeouts == c.timeouts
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

/-! ## The symmetry, proved for `paxosSym31` on reachable states

The permutations of the acceptor-only nodes (here: swapping nodes 1 and 2,
proposer 0 fixed) commute with `paxosSym31`'s step, preserve its invariants
and `settled` (timeouts, which `mapSt` does not touch), and `canonOf` picks
the same representative throughout each orbit. That is
`Machine.IsSymmetryOn` with `Good := Reachable`, proved below.

The obligations are discharged over the plain machine's visited set
(`paxosPlain31.bfs.visitedList`, 6226 states): `sym31Checks` is one decidable
check of every obligation at every visited state, discharged once by
`native_decide` (compiler-trusted, like the machine certificates). Every
reachable state is in that list (`checkCertificate_sound` applied to
`paxosPlain31_checkCert`), so the
checks cover every `Good` state; nothing is assumed from the runtime audit.

The unrestricted `Machine.IsSymmetry (canonOf (group cfg31))` is false, and
`paxosSym31_not_isSymmetry` proves it: the ill-formed state `bad31` (an
acceptor that accepted ballot `1.1` under promise `1.2`) satisfies every
invariant, but its canonical form `mapSt [0,2,1] bad31` breaks
`acceptedWithinPromise` (the swap reverses the two ballots), so `inv_iff`
cannot hold for the pair `canon` itself relates. Ballots naming acceptors
never occur in reachable states, which is exactly the restriction.

The end-to-end statement is then `paxosSym31_invariants`: the quotient
certificate (`paxosSym31_certifiedBy`, by `native_decide`) plus this symmetry
proof give every invariant on every reachable state of the bounded model,
with no `symAudit` assumption. Only `paxosSym31` is proved: `paxosSym41`'s
visited set is far beyond a lane (see the module doc). -/

-- Decidable equality for events (their fields have it), giving the lawful
-- `BEq` the list-membership lemmas need.
deriving instance DecidableEq for Ev

/-- The finite checks behind `paxosSym31`'s symmetry: at every state of the
plain machine's visited set and for every acceptor permutation, the
permuted step matches, invariants and canonical form are unchanged, the
canonical form is in the orbit, the identity permutation and the swap's
involution hold; plus the initial state and the input list are fixed. -/
def sym31Checks : Bool :=
  ((group cfg31).all fun π => (mapSt π paxosPlain31.init == paxosPlain31.init) &&
    ((inputs cfg31).all fun i => (inputs cfg31).any fun j => decide (j = mapEv π i))) &&
  (paxosPlain31.bfs.visitedList.all fun s =>
    (((group cfg31).map fun π => mapSt π s).contains (canonOf (group cfg31) s)) &&
    (mapSt [0, 2, 1] (mapSt [0, 2, 1] s) == s) &&
    (mapSt [0, 1, 2] s == s) &&
    ((group cfg31).all fun π =>
      (paxosSym31.invariantsHold (mapSt π s) == paxosSym31.invariantsHold s) &&
      (canonOf (group cfg31) (mapSt π s) == canonOf (group cfg31) s) &&
      ((inputs cfg31).all fun i =>
        stepSt cfg31 Examples.Paxos.step (mapSt π s) (mapEv π i) ==
          (stepSt cfg31 Examples.Paxos.step s i).map (mapSt π))))

/-- `sym31Checks`, discharged by `native_decide` (compiler-trusted). -/
theorem sym31Checks_true : sym31Checks = true := by native_decide

/-- The components of `sym31Checks` at one visited state and permutation:
the invariant check, the canonical-form check and the step check. -/
theorem sym31_component {s : St} (hs : s ∈ paxosPlain31.bfs.visitedList)
    {π : List Nat} (hπ : π ∈ group cfg31) :
    (paxosSym31.invariantsHold (mapSt π s) == paxosSym31.invariantsHold s) = true ∧
    (canonOf (group cfg31) (mapSt π s) == canonOf (group cfg31) s) = true ∧
    (inputs cfg31).all (fun i =>
      stepSt cfg31 Examples.Paxos.step (mapSt π s) (mapEv π i) ==
        (stepSt cfg31 Examples.Paxos.step s i).map (mapSt π)) = true := by
  have h := sym31Checks_true
  simp only [sym31Checks, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨-, hstates⟩ := h
  have hπ' := (hstates s hs).2 π hπ
  exact ⟨hπ'.1.1, hπ'.1.2, List.all_eq_true.mpr hπ'.2⟩

/-- The step commutes with `mapSt π` at every visited state (hence every
reachable state), on every input. -/
theorem sym31_step_comm {s : St} (hs : s ∈ paxosPlain31.bfs.visitedList)
    {π : List Nat} (hπ : π ∈ group cfg31) {i : Ev} (hi : i ∈ inputs cfg31) :
    stepSt cfg31 Examples.Paxos.step (mapSt π s) (mapEv π i) =
      (stepSt cfg31 Examples.Paxos.step s i).map (mapSt π) :=
  eq_of_beq (List.all_eq_true.mp (sym31_component hs hπ).2.2 i hi)

/-- The invariants do not tell `s` and `mapSt π s` apart, at visited `s`. -/
theorem sym31_inv_hold {s : St} (hs : s ∈ paxosPlain31.bfs.visitedList)
    {π : List Nat} (hπ : π ∈ group cfg31) :
    paxosSym31.invariantsHold (mapSt π s) = paxosSym31.invariantsHold s :=
  beq_iff_eq.mp (sym31_component hs hπ).1

/-- `canonOf` is unchanged by `mapSt π`, at visited `s`. -/
theorem sym31_canon_inv {s : St} (hs : s ∈ paxosPlain31.bfs.visitedList)
    {π : List Nat} (hπ : π ∈ group cfg31) :
    canonOf (group cfg31) (mapSt π s) = canonOf (group cfg31) s :=
  eq_of_beq (sym31_component hs hπ).2.1

/-- `canonOf s` is in the orbit of `s`, at visited `s`. -/
theorem sym31_canon_orbit {s : St} (hs : s ∈ paxosPlain31.bfs.visitedList) :
    ∃ π ∈ group cfg31, mapSt π s = canonOf (group cfg31) s := by
  have h := sym31Checks_true
  simp only [sym31Checks, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨-, hstates⟩ := h
  obtain ⟨⟨⟨horbit, -⟩, -⟩, -⟩ := hstates s hs
  have hmem := List.contains_iff_mem.mp horbit
  simp only [List.mem_map] at hmem
  obtain ⟨π, hπ, hπeq⟩ := hmem
  exact ⟨π, hπ, hπeq⟩

/-- The swap is an involution and the identity permutation is the identity,
at visited states. -/
theorem sym31_map_invol {s : St} (hs : s ∈ paxosPlain31.bfs.visitedList) :
    mapSt [0, 2, 1] (mapSt [0, 2, 1] s) = s ∧ mapSt [0, 1, 2] s = s := by
  have h := sym31Checks_true
  simp only [sym31Checks, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨-, hstates⟩ := h
  obtain ⟨⟨⟨-, hinv⟩, hid⟩, -⟩ := hstates s hs
  exact ⟨eq_of_beq hinv, eq_of_beq hid⟩

/-- Every acceptor permutation fixes the initial state and closes the
input list. -/
theorem sym31_init_map {π : List Nat} (hπ : π ∈ group cfg31) :
    mapSt π paxosPlain31.init = paxosPlain31.init ∧
    ∀ i ∈ inputs cfg31, mapEv π i ∈ inputs cfg31 := by
  have h := sym31Checks_true
  simp only [sym31Checks, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hgs, -⟩ := h
  have hπ' := hgs π hπ
  refine ⟨eq_of_beq hπ'.1, fun i hi => ?_⟩
  obtain ⟨j, hj, hjeq⟩ := List.any_eq_true.mp (hπ'.2 i hi)
  exact of_decide_eq_true hjeq ▸ hj

/-- The only acceptor permutations of `cfg31` are the identity and the swap. -/
theorem group_cfg31_cases {π : List Nat} (hπ : π ∈ group cfg31) :
    π = [0, 1, 2] ∨ π = [0, 2, 1] := by
  have h : ∀ π ∈ group cfg31, π = [0, 1, 2] ∨ π = [0, 2, 1] := by native_decide
  exact h π hπ

/-- `paxosSym31` and `paxosPlain31` differ only in `canon`/`symAudit`, which
`Reachable` does not read. -/
theorem reachable_sym31 {s : St} :
    paxosSym31.Reachable s ↔ paxosPlain31.Reachable s := by
  constructor <;> intro hr <;> induction hr with
  | init => exact Machine.Reachable.init
  | step _ hi hstep ih => exact Machine.Reachable.step ih hi hstep

/-- The plain machine's visited list passes the certificate check
(`native_decide`, compiler-trusted like every machine certificate here).
Stated directly as `checkCertificate` (`certified` now uses the hash-set
variant, whose equality with this check needs the hash instances). -/
theorem paxosPlain31_checkCert :
    paxosPlain31.checkCertificate paxosPlain31.bfs.visitedList = true := by
  native_decide

/-- Every reachable state is in the plain machine's visited list. -/
theorem mem_visited_of_reachable {s : St} (hs : paxosPlain31.Reachable s) :
    s ∈ paxosPlain31.bfs.visitedList :=
  (paxosPlain31.checkCertificate_sound paxosPlain31_checkCert hs).1

/-- Permuting a reachable state by an acceptor permutation stays reachable
(induction on reachability, using the checked commutation). -/
theorem reachable_mapSt31 {π : List Nat} (hπ : π ∈ group cfg31) {s : St}
    (hs : paxosPlain31.Reachable s) : paxosPlain31.Reachable (mapSt π s) := by
  induction hs with
  | init =>
    rw [(sym31_init_map hπ).1]
    exact Machine.Reachable.init
  | @step s s' i hs hi hstep ih =>
    have hstep' : stepSt cfg31 Examples.Paxos.step s i = some s' := hstep
    have heq : stepSt cfg31 Examples.Paxos.step (mapSt π s) (mapEv π i) =
        some (mapSt π s') := by
      rw [sym31_step_comm (mem_visited_of_reachable hs) hπ hi, hstep']
      rfl
    exact Machine.Reachable.step ih ((sym31_init_map hπ).2 i hi) heq

/-- Related states for `paxosSym31`'s symmetry on reachable states. -/
def sym31Rel (s t : St) : Prop :=
  ∃ π ∈ group cfg31, t = mapSt π s ∧
    paxosSym31.Reachable s ∧ paxosSym31.Reachable t

/-- `canonOf (group cfg31)` is a symmetry of `paxosSym31` on reachable
states. -/
def paxosSym31_symmetry :
    paxosSym31.IsSymmetryOn paxosSym31.Reachable (canonOf (group cfg31)) where
  rel := sym31Rel
  good_rel := by
    rintro s t ⟨π, -, -, hs, ht⟩
    exact ⟨hs, ht⟩
  rel_symm := by
    rintro s t ⟨π, hπ, rfl, hs, ht⟩
    have hmem := mem_visited_of_reachable (reachable_sym31.mp hs)
    obtain ⟨hinv, hid⟩ := sym31_map_invol hmem
    refine ⟨π, hπ, ?_, ht, hs⟩
    cases group_cfg31_cases hπ with
    | inl h => subst h; rw [hid]; exact hid.symm
    | inr h => subst h; exact hinv.symm
  canon_rel := by
    intro s hs
    obtain ⟨π, hπ, hπeq⟩ :=
      sym31_canon_orbit (mem_visited_of_reachable (reachable_sym31.mp hs))
    refine ⟨π, hπ, hπeq.symm, hs, ?_⟩
    rw [← hπeq]
    exact reachable_sym31.mpr (reachable_mapSt31 hπ (reachable_sym31.mp hs))
  canon_eq := by
    rintro s t ⟨π, hπ, rfl, hs, -⟩
    exact (sym31_canon_inv (mem_visited_of_reachable (reachable_sym31.mp hs)) hπ).symm
  inv_iff := by
    rintro s t ⟨π, hπ, rfl, hs, -⟩
    have hhold := sym31_inv_hold (mem_visited_of_reachable (reachable_sym31.mp hs)) hπ
    rw [← paxosSym31.invariantsHold_eq_true, ← paxosSym31.invariantsHold_eq_true, hhold]
  settled_eq := by
    rintro s t ⟨π, -, rfl, -, -⟩
    rfl
  sim := by
    rintro s t s' i ⟨π, hπ, rfl, hs, -⟩ hi hstep
    have hstep' : stepSt cfg31 Examples.Paxos.step s i = some s' := hstep
    have heq : stepSt cfg31 Examples.Paxos.step (mapSt π s) (mapEv π i) =
        some (mapSt π s') := by
      rw [sym31_step_comm (mem_visited_of_reachable (reachable_sym31.mp hs)) hπ hi, hstep']
      rfl
    refine ⟨mapEv π i, (sym31_init_map hπ).2 i hi, mapSt π s', heq, π, hπ, rfl, ?_, ?_⟩
    · exact Machine.Reachable.step hs hi hstep
    · exact reachable_sym31.mpr
        (reachable_mapSt31 hπ (reachable_sym31.mp (Machine.Reachable.step hs hi hstep)))
  good_init := Machine.Reachable.init
  good_step := fun hs hi hstep => Machine.Reachable.step hs hi hstep

/-- An ill-formed state: node 2 accepted ballot `1.1` while promising `1.2`.
Every invariant holds of it, but swapping nodes 1 and 2 breaks
`acceptedWithinPromise`. -/
def bad31 : St :=
  mkSt [Node.init 0 [0, 1, 2], Node.init 1 [0, 1, 2],
    { Node.init 2 [0, 1, 2] with promised := some ⟨1, 2⟩, accepted := some (⟨1, 1⟩, "v0") }]
    [] 0 []

/-- The unrestricted statement is false: `canonOf` relates `bad31` to
`mapSt [0,2,1] bad31`, and `acceptedWithinPromise` differs between them, so
`inv_iff` cannot hold. This is the lemma that blocks
`Machine.IsSymmetry` itself for this machine. -/
theorem paxosSym31_not_isSymmetry :
    paxosSym31.IsSymmetry (canonOf (group cfg31)) → False := by
  intro S
  have hcanon : canonOf (group cfg31) bad31 = mapSt [0, 2, 1] bad31 := by native_decide
  have hall_bad : paxosSym31.AllInvariants bad31 :=
    paxosSym31.invariantsHold_eq_true.mp (by native_decide)
  have hall_map : ¬ paxosSym31.AllInvariants (mapSt [0, 2, 1] bad31) := by
    intro hbad
    have hb : paxosSym31.invariantsHold (mapSt [0, 2, 1] bad31) = true :=
      paxosSym31.invariantsHold_eq_true.mpr hbad
    have hfalse : paxosSym31.invariantsHold (mapSt [0, 2, 1] bad31) = false := by
      native_decide
    rw [hfalse] at hb
    exact Bool.false_ne_true hb
  have h := S.inv_iff (S.canon_rel bad31)
  rw [hcanon] at h
  exact hall_map (h.mp hall_bad)

/-- The quotient machine's certificate, discharged by `native_decide`
(compiler-trusted, like every machine certificate here). -/
theorem paxosSym31_certifiedBy :
    paxosSym31.certifiedBy (canonOf (group cfg31)) = true := by native_decide

/-- Every invariant holds on every reachable state of `paxosSym31`'s bounded
model (3 nodes, 1 proposer, 0 timeouts; inputs from `paxosSym31.inputs`
only): the quotient certificate plus the proved symmetry, with no runtime
audit. -/
theorem paxosSym31_invariants {s : St} (hr : paxosSym31.Reachable s) :
    paxosSym31.AllInvariants s :=
  paxosSym31.invariant_of_certifiedBy_on paxosSym31_symmetry paxosSym31_certifiedBy hr

end Examples.PaxosSymmetric
