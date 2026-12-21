import Leanto

/-! The counter of `tests.fixtures.machine.MachineCounter` with a planted bug, for
`leanto check` (0.9, Leanto/Machine.lean): `add1` is guarded by `n ≤ 4`
where it should be `n < 4`, so from 4 it steps to 5 and breaks
`atMostFour`. `leanto check tests.fixtures.machine.MachineBuggy` must exit 1 with the
shortest counterexample trace; `tests/machine/run.sh` compares that
trace with Lean's own output, never a hand-typed one. -/

namespace Fixtures.MachineBuggy

open Leanto

/-- The bounded inputs: add one, add two. -/
inductive In where
  | add1
  | add2
  deriving Repr, DecidableEq, EncodeJson, DecodeJson

/-- One step. Planted bug: `add1` at `n = 4` gives 5 (its guard should
be `s.n < 4`, as in `Fixtures.MachineCounter.step`). -/
@[leanto] def step (s : Nat) (i : In) : Option Nat :=
  match i with
  | .add1 => if s ≤ 4 then some (s + 1) else none
  | .add2 => if s + 2 ≤ 4 then some (s + 2) else none

/-- The buggy counter machine (bounded model: inputs `add1`/`add2` only). -/
@[leanto_machine] def buggy : Machine Nat In where
  init := 0
  step := step
  inputs := [.add1, .add2]
  invariants := [⟨"atMostFour", fun s => s ≤ 4⟩]
  settled s := s == 4

end Fixtures.MachineBuggy
