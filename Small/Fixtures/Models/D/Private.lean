import Leanto
/-! Model D: private types in public signatures. Gen must refuse each. -/
namespace Small.Fixtures.Models.D

/-- A `@[leanto private]` type. -/
@[leanto private] structure Hidden where
  value : Nat

/-- Mentions `Hidden` in its public signature. -/
@[leanto] def useHidden (h : Hidden) : Nat := h.value

/-- A Lean-private type. -/
private structure LeanHidden where
  value : Nat

/-- Mentions `LeanHidden` in its public signature. -/
@[leanto] def useLeanHidden (h : LeanHidden) : Nat := h.value

end Small.Fixtures.Models.D
