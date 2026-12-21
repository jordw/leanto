import Leanto

/-! Two liveness properties, the first inconclusive at the bound and
the second a real failure (proposals/machine-liveness.md): the clamped
counter of `tests.fixtures.machine.MachineClampedBug` (`inc` clamps at 4, `stall`
self-loops below the bound, `atBound s := s == 4`).

- `returnsFromBound` (from 4, reach 0): from the bound state the only
  fair run self-loops there on the clamp, so this property is
  INCONCLUSIVE (bound) — the stall states below are unreachable from 4.
- `reachesBound` (reach 4): stalling at 0 avoids it for ever, a real
  failure below the bound.

Checking continues past the inconclusive property, and the failure
text is preceded by the inconclusive report: both are printed and
`leanto check` exits 1. `tests/machine/boundmore.sh` compares
`leanto check` with Lean's own output
(`tests/machine/BoundMoreAnswers.lean`). -/

namespace Fixtures.MachineBoundThenBug

open Leanto

/-- Increment (clamped at 4), and stall (self-loop below the bound). -/
inductive In where
  | inc
  | stall
  deriving Repr, DecidableEq, EncodeJson, DecodeJson

/-- As `MachineClampedBug.step`. -/
@[leanto] def step (s : Nat) (i : In) : Option Nat :=
  match i with
  | .inc => some (min (s + 1) 4)
  | .stall => if 4 ≤ s then none else some s

/-- The first property is inconclusive at the bound, the second fails. -/
@[leanto_machine] def boundThenBug : Machine Nat In where
  init := 0
  step := step
  inputs := [.inc, .stall]
  invariants := [⟨"atMostFour", fun s => s ≤ 4⟩]
  settled s := s == 4
  live :=
    [⟨"returnsFromBound", fun s => s == 0, some fun s => s == 4⟩,
     ⟨"reachesBound", fun s => s == 4, none⟩]
  atBound s := s == 4

end Fixtures.MachineBoundThenBug
