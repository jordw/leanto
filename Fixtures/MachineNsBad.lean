import Leanto

/-! A buggy machine (the counter of `Fixtures.MachineBuggy`) declared under a namespace that does not extend its
module name (`NsBad`, not `Fixtures.MachineNsBad`), for
`tests/machine/holes.sh`: `leanto check Fixtures.MachineNsBad` must still
fail on it (machines are selected by declaring module, not name prefix). -/

namespace NsBad

open Leanto

inductive In where
  | add1
  | add2
  deriving Repr, BEq, DecidableEq, EncodeJson, DecodeJson

@[leanto] def step (s : Nat) (i : In) : Option Nat :=
  match i with
  | .add1 => if s ≤ 4 then some (s + 1) else none
  | .add2 => if s + 2 ≤ 4 then some (s + 2) else none

@[leanto_machine] def machine : Machine Nat In where
  init := 0
  step := step
  inputs := [.add1, .add2]
  invariants := [⟨"atMostFour", fun s => s ≤ 4⟩]
  settled s := s == 4

end NsBad
