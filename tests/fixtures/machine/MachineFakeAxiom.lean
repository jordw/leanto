import Leanto

/-! A good machine in a module with hand-written axioms named like the ones
`native_decide` generates, for `tests/machine/holes.sh`: `leanto check
tests.fixtures.machine.MachineFakeAxiom` must exit 1 and report both theorems, since
neither axiom is one `native_decide` generated (the first is not of its
shape, the second has the shape but its proposition is false). -/

namespace Fixtures.MachineFakeAxiom

open Leanto

inductive In where
  | add1
  | add2
  deriving Repr, DecidableEq, EncodeJson, DecodeJson

@[leanto] def step (s : Nat) (i : In) : Option Nat :=
  match i with
  | .add1 => if s < 4 then some (s + 1) else none
  | .add2 => if s + 2 ≤ 4 then some (s + 2) else none

@[leanto_machine] def machine : Machine Nat In where
  init := 0
  step := step
  inputs := [.add1, .add2]
  invariants := [⟨"atMostFour", fun s => s ≤ 4⟩]
  settled s := s == 4

/-- Not of `native_decide`'s shape (its type is `False`). -/
axiom bogusFalse._native.native_decide.ax_1_1 : False
theorem bogusFalse : False := bogusFalse._native.native_decide.ax_1_1

/-- Of its shape, but the proposition is false (`decide (1 = 2)` is `false`). -/
axiom bogusShape._native.native_decide.ax_1_1 : decide (1 = 2) = true
theorem bogusShape : decide (1 = 2) = true := bogusShape._native.native_decide.ax_1_1

end Fixtures.MachineFakeAxiom
