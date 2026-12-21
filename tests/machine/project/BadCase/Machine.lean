import Leanto

/-! Elaborate-time refusal fixture (built only by
`tests/machine/machines-cmd.sh`, never by the default targets): a mutant
naming an unknown machine must not elaborate. -/

namespace BadCase

open Leanto

/-- The one input. -/
inductive Up where
  | up
  deriving Repr, DecidableEq, EncodeJson, DecodeJson

/-- `of :=` names no machine declared before it. -/
@[leanto_mutant (of := noSuchMachine) (fails := "atMostOne")] def bad : Machine Nat Up where
  init := 0
  step s _ := if s < 1 then some (s + 1) else none
  inputs := [.up]
  invariants := [⟨"atMostOne", fun s => s ≤ 1⟩]

end BadCase
