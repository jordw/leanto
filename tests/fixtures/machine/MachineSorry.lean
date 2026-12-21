import Leanto

/-! A correct machine in a module that also carries a theorem proved by
`sorry`, for `tests/machine/run.sh`: the machine exemption in
`leanto check`'s spec part is only for the axioms `native_decide`
introduces, so `leanto check tests.fixtures.machine.MachineSorry` must exit 1 on the
`sorry` theorem even though the machine itself is fine. Its own file,
never `MachineCounter`. -/

namespace Fixtures.MachineSorry

open Leanto

/-- The bounded inputs: add one, add two. -/
inductive In where
  | add1
  | add2
  deriving Repr, DecidableEq, EncodeJson, DecodeJson

/-- One step, guarded (the correct counter of `tests.fixtures.machine.MachineCounter`). -/
@[leanto] def step (s : Nat) (i : In) : Option Nat :=
  match i with
  | .add1 => if s < 4 then some (s + 1) else none
  | .add2 => if s + 2 ≤ 4 then some (s + 2) else none

/-- The machine (bounded model: inputs `add1`/`add2` only). -/
@[leanto_machine] def machine : Machine Nat In where
  init := 0
  step := step
  inputs := [.add1, .add2]
  invariants := [⟨"atMostFour", fun s => s ≤ 4⟩]
  settled s := s == 4

/-- A theorem proved by `sorry`: `sorryAx` is not an axiom `native_decide`
introduces, so this module must fail `leanto check` despite its good
machine. -/
theorem sorryProof : True := by sorry

end Fixtures.MachineSorry
