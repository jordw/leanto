import Leanto

/-! Elaborate-time refusal fixture (built only by
`tests/machine/machines-cmd.sh`, never by the default targets): a mutant
naming an unknown property must not elaborate. -/

namespace BadPropCase

open Leanto

/-- The one input. -/
inductive Up where
  | up
  deriving Repr, DecidableEq, EncodeJson, DecodeJson

/-- The good machine. -/
@[leanto_machine] def good : Machine Nat Up where
  init := 0
  step s _ := if s < 1 then some (s + 1) else none
  inputs := [.up]
  invariants := [⟨"atMostOne", fun s => s ≤ 1⟩]

/-- `fails :=` names no property of this mutant machine. -/
@[leanto_mutant (of := good) (fails := "noSuchProperty")] def bad : Machine Nat Up where
  init := 0
  step s _ := if s < 1 then some (s + 1) else none
  inputs := [.up]
  invariants := [⟨"atMostOne", fun s => s ≤ 1⟩]

end BadPropCase
