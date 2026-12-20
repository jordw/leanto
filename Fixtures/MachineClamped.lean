import Leanto

/-! A clamped counter, for liveness at the bound (`Leanto.Machine`,
proposals/machine-liveness.md): the step is `min (n + 1) 4`, so at 4 the
machine self-loops for ever — a cycle the real (unclamped) counter lacks.
`reachesFive` therefore fails only because of that clamp self-loop. With
`atBound s := s == 4` the lasso lies wholly at the bound, so `leanto
check` prints `INCONCLUSIVE (bound)` for it and exits 3, never a pass and
never a plain bug. `tests/machine/bound.sh` compares `leanto check` with
Lean's own output (`tests/machine/BoundAnswers.lean`). -/

namespace Fixtures.MachineClamped

open Leanto

/-- The one input: increment (clamped at 4). -/
inductive In where
  | inc
  deriving Repr, BEq, DecidableEq, EncodeJson, DecodeJson

/-- Increment, clamped: at the bound this is a self-loop. -/
@[leanto] def step (s : Nat) (i : In) : Option Nat :=
  match i with
  | .inc => some (min (s + 1) 4)

/-- The clamped counter: 0, 1, 2, 3, 4, 4, … -/
@[leanto_machine] def clampedCounter : Machine Nat In where
  init := 0
  step := step
  inputs := [.inc]
  invariants := [⟨"atMostFour", fun s => s ≤ 4⟩]
  settled s := s == 4
  live := [⟨"reachesFive", fun s => 5 ≤ s, none⟩]
  atBound s := s == 4

end Fixtures.MachineClamped
