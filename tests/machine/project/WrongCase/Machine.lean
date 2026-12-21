import Leanto

/-! A mutant that fails the wrong way, for
`tests/machine/machines-cmd.sh`: `wrongMutant` expects a liveness
failure of `neverFails`, but its step breaks the invariant
`atMostOne` first, so the run fails ("failed differently"). -/

namespace WrongCase

open Leanto

/-- The one input: step up. -/
inductive Up where
  | up
  deriving Repr, DecidableEq, EncodeJson, DecodeJson

/-- The good machine: `neverFails` (reach 1) holds. -/
@[leanto_machine] def good : Machine Nat Up where
  init := 0
  step s _ := if s < 1 then some (s + 1) else none
  inputs := [.up]
  invariants := [⟨"atMostOne", fun s => s ≤ 1⟩]
  settled s := s == 1
  live := [⟨"neverFails", fun s => s == 1, none⟩]

/-- The mutant: steps to 2, breaking `atMostOne` (checked before
liveness), while expecting a `neverFails` liveness failure. -/
@[leanto_mutant (of := good) (fails := "liveness:neverFails")] def wrongMutant : Machine Nat Up where
  init := 0
  step s _ := if s < 2 then some (s + 1) else none
  inputs := [.up]
  invariants := [⟨"atMostOne", fun s => s ≤ 1⟩]
  settled s := s == 1
  live := [⟨"neverFails", fun s => s == 1, none⟩]

end WrongCase
