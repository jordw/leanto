import Leanto

/-! A correct machine declared under a namespace that does not extend its
module name (`NsGood`, not `tests.fixtures.machine.MachineNsGood`), for
`tests/machine/holes.sh`: `leanto check tests.fixtures.machine.MachineNsGood` must still
run it (machines are selected by declaring module, not name prefix). -/

namespace NsGood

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

end NsGood
