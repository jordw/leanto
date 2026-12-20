import Leanto

/-! A liveness property whose trigger is never reached, for
`tests/machine/machines-cmd.sh`: `neverTriggered` must FAIL with
"trigger never reached: vacuous", not pass silently. -/

namespace VacuousCase

open Leanto

/-- The one input: step up. -/
inductive Up where
  | up
  deriving Repr, DecidableEq, EncodeJson, DecodeJson

/-- States 0, 1, 2; the trigger `s == 99` holds in none of them. -/
@[leanto_machine] def vacuousMachine : Machine Nat Up where
  init := 0
  step s _ := if s < 2 then some (s + 1) else none
  inputs := [.up]
  invariants := [⟨"atMostTwo", fun s => s ≤ 2⟩]
  settled s := s == 2
  live := [⟨"neverTriggered", fun s => s == 2, some fun s => s == 99⟩]

end VacuousCase
