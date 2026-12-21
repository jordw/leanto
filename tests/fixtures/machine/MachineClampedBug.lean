import Leanto

/-! The clamped counter with a real liveness bug below the bound
(`tests.fixtures.machine.MachineClamped` is the same counter without the bug): a
`stall` input self-loops at every state below the bound, so `reachesFive`
fails on a fair run that stalls at 0, quite apart from the clamp
self-loop at 4. The search must not stop at the at-bound lasso and miss
this one: `leanto check` prints `FAIL liveness` and exits 1.
`tests/machine/bound.sh` compares `leanto check` with Lean's own output
(`tests/machine/BoundAnswers.lean`). -/

namespace Fixtures.MachineClampedBug

open Leanto

/-- Increment (clamped at 4), and stall (self-loop below the bound). -/
inductive In where
  | inc
  | stall
  deriving Repr, DecidableEq, EncodeJson, DecodeJson

/-- As `MachineClamped.step`, plus `stall` below the bound. -/
@[leanto] def step (s : Nat) (i : In) : Option Nat :=
  match i with
  | .inc => some (min (s + 1) 4)
  | .stall => if 4 ≤ s then none else some s

/-- The clamped counter with a stall below the bound. -/
@[leanto_machine] def clampedBug : Machine Nat In where
  init := 0
  step := step
  inputs := [.inc, .stall]
  invariants := [⟨"atMostFour", fun s => s ≤ 4⟩]
  settled s := s == 4
  live := [⟨"reachesFive", fun s => 5 ≤ s, none⟩]
  atBound s := s == 4

end Fixtures.MachineClampedBug
