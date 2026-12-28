import Leanto
/-! For SharedUsed: functions and types whose names, or whose results, another model's file can't have as they are here. -/
namespace Small.Fixtures.Models.Shared

/-- `Except` is in each file that uses it: this one's is another type than the caller's. -/
@[leanto] def positive (n : Nat) : Except String Nat := if n == 0 then .error "zero" else .ok n
/-- Called as a field of every map is. -/
@[leanto] def size (m : Leanto.Map Nat (List Nat)) : Nat := m.toList.length
@[leanto] structure Item where
  n : Nat
@[leanto] def Item.twice (i : Item) : Nat := i.n + i.n
/-- A variable of its loop is called `f`. -/
@[leanto] def scores (names : List String) (score : String → Nat) : List Nat := names.map score
/-- Called as the parameter of `Except` is. -/
@[leanto] inductive E where
  | bad
  | worse
@[leanto] def code : E → Nat
  | .bad => 1
  | .worse => 2
end Small.Fixtures.Models.Shared
