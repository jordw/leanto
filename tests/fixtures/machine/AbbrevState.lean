import Leanto
/-! A machine of an `abbrev`'s states and inputs (tests/machine/abbrev-state.sh). -/
namespace Fixtures.AbbrevState
open Leanto

abbrev State := Nat × Bool
abbrev Input := Bool

@[leanto_machine] def counter : Machine State Input where
  init := (0, false)
  step s i := if s.1 < 4 then some (s.1 + 1, i) else none
  inputs := [true, false]
  invariants := [{ name := "atMostFour", holds := fun s => s.1 ≤ 4 }]

end Fixtures.AbbrevState
