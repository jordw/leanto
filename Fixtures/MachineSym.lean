import Leanto

/-! Symmetry reduction in `leanto check` (Leanto/Machine.lean, `canon`).

Five interchangeable workers, each idle (0), in the critical section (1) or
done (2). A worker may enter only while nobody is critical, and leaves
into done. The workers are symmetric: any permutation of them commutes with
the step, so `canon` (sort the cells) is a symmetry and `symAudit` lists all
120 permutations.

* `symGood`: reduced, holds `atMostOneCritical`.
* `symBuggy`: `enter` forgets to check, so the invariant fails; the
  counterexample is lifted from the reduced search to a real run.
* `symWrong`: worker 0 is special (it may enter at any time) but `canon`
  still sorts: not a symmetry, caught by the audit.
* `symLive`: a machine with `canon` and a liveness property: refused.

`symGoodPlain` and `symBuggyPlain` are the same machines without `canon`
(not tagged); `tests/machine/symmetry.sh` compares verdicts and state counts
with Lean's own answers (`tests/machine/SymAnswers.lean`). -/

namespace Fixtures.MachineSym

open Leanto

structure St where
  cells : List Nat
  deriving Repr, BEq, Hashable, EncodeJson, DecodeJson

inductive In where
  | enter (i : Nat)
  | leave (i : Nat)
  deriving Repr, BEq, EncodeJson, DecodeJson

def workers : Nat := 5

def cell (s : St) (i : Nat) : Nat := s.cells.getD i 0

def put (s : St) (i v : Nat) : St := ⟨s.cells.set i v⟩

def critical (s : St) : Nat := (s.cells.filter (· == 1)).length

/-- `enter` only while nobody is critical. -/
def step (s : St) : In → Option St
  | .enter i => if cell s i == 0 && critical s == 0 then some (put s i 1) else none
  | .leave i => if cell s i == 1 then some (put s i 2) else none

/-- The bug: `enter` does not look at who is critical. -/
def stepBuggy (s : St) : In → Option St
  | .enter i => if cell s i == 0 then some (put s i 1) else none
  | .leave i => if cell s i == 1 then some (put s i 2) else none

/-- Worker 0 is special: it may enter whenever it is idle. -/
def stepWrong (s : St) : In → Option St
  | .enter i => if cell s i == 0 && (critical s == 0 || i == 0) then some (put s i 1) else none
  | .leave i => if cell s i == 1 then some (put s i 2) else none

def start : St := ⟨List.replicate workers 0⟩

def inputs : List In :=
  (List.range workers).map .enter ++ (List.range workers).map .leave

/-- The canonical representative: the cells sorted. -/
def canon (s : St) : St := ⟨s.cells.mergeSort⟩

/-- The permutation `p` (worker `k` becomes worker `p[k]`), on states and inputs. -/
def permute (p : List Nat) : SymAction St In where
  state s := ⟨(List.range workers).map fun j => cell s (p.idxOf j)⟩
  input
    | .enter i => .enter (p.getD i i)
    | .leave i => .leave (p.getD i i)

/-- Every ordering of a list. -/
def perms : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => (perms xs).flatMap fun p => (List.range (p.length + 1)).map fun k => p.take k ++ x :: p.drop k

def audit : List (SymAction St In) :=
  (perms (List.range workers)).map permute

def atMostOne : MachineInvariant St := ⟨"atMostOneCritical", fun s => critical s ≤ 1⟩

@[leanto_machine] def symGood : Machine St In where
  init := start
  step := step
  inputs := inputs
  invariants := [atMostOne]
  canon := some canon
  symAudit := audit

def symGoodPlain : Machine St In := { symGood with canon := none, symAudit := [] }

@[leanto_machine] def symBuggy : Machine St In where
  init := start
  step := stepBuggy
  inputs := inputs
  invariants := [atMostOne]
  canon := some canon
  symAudit := audit

def symBuggyPlain : Machine St In := { symBuggy with canon := none, symAudit := [] }

/-- Worker 0 can add one more: at most two critical, which does hold. -/
@[leanto_machine] def symWrong : Machine St In where
  init := start
  step := stepWrong
  inputs := inputs
  invariants := [⟨"atMostTwoCritical", fun s => critical s ≤ 2⟩]
  canon := some canon
  symAudit := audit

@[leanto_machine] def symLive : Machine St In where
  init := start
  step := step
  inputs := inputs
  invariants := [atMostOne]
  canon := some canon
  live := [⟨"someoneEnters", fun s => critical s == 1, none⟩]

end Fixtures.MachineSym
