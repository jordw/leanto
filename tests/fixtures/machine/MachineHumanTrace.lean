import Leanto

/-! Machines whose failures carry a human-readable trace beside the JSON
counterexample, for `tests/machine/human-trace.sh`: `quota` breaks its
invariant, `stuckBranch` reaches a state with no settled state reachable,
and `pingPong` loops forever without reaching its goal. `tests/machine/
HumanTraceAnswers.lean` runs the same checks in Lean itself. -/

namespace Fixtures.MachineHumanTrace

open Leanto

/-- The one input: add two. -/
inductive Add2 where
  | add2
  deriving Repr, DecidableEq, EncodeJson, DecodeJson

/-- Add two, unguarded, so the quota is eventually exceeded. -/
@[leanto] def quotaStep (s : Nat) (_ : Add2) : Option Nat := some (s + 2)

/-- `quota`: 0, 2, 4, 6, … breaks `withinQuota` (≤ 5) at 6. -/
@[leanto_machine] def quota : Machine Nat Add2 where
  init := 0
  step := quotaStep
  inputs := [.add2]
  invariants := [⟨"withinQuota", fun s => s ≤ 5⟩]
  settled s := s ≤ 5

/-- The inputs: wander into the dead branch, or finish. -/
inductive Choice where
  | wander
  | finish
  deriving Repr, DecidableEq, EncodeJson, DecodeJson

/-- `wander` goes 0 → 1 → 1 …; `finish` goes 0 → 2 (settled) only. -/
@[leanto] def stuckStep (s : Nat) (i : Choice) : Option Nat :=
  match i with
  | .wander => if s == 0 then some 1 else if s == 1 then some 1 else none
  | .finish => if s == 0 then some 2 else none

/-- `stuckBranch`: state 1 is reachable but no settled state (2) is. -/
@[leanto_machine] def stuckBranch : Machine Nat Choice where
  init := 0
  step := stuckStep
  inputs := [.wander, .finish]
  invariants := [⟨"atMostTwo", fun s => s ≤ 2⟩]
  settled s := s == 2

/-- The one input: move on. -/
inductive Move where
  | move
  deriving Repr, DecidableEq, EncodeJson, DecodeJson

/-- 0 → 1 → 2 → 1 → 2 …, ping-ponging between 1 and 2. -/
@[leanto] def pingStep (s : Nat) (_ : Move) : Option Nat :=
  some (if s == 0 then 1 else if s == 1 then 2 else 1)

/-- `pingPong`: from 1 it never reaches 3, looping 1 ↔ 2 forever. -/
@[leanto_machine] def pingPong : Machine Nat Move where
  init := 0
  step := pingStep
  inputs := [.move]
  invariants := [⟨"atMostTwo", fun s => s ≤ 2⟩]
  settled s := s == 2
  live := [⟨"reachesThree", fun s => s == 3, some fun s => s == 1⟩]

end Fixtures.MachineHumanTrace
