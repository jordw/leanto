import Leanto
/-! For SharedMapUsed: a type with a map whose values hold lists, which the host has as another type that this file declares. -/
namespace Small.Fixtures.Models.SharedMap

@[leanto] structure Tagged where
  tags : List Nat
@[leanto] structure Book where
  pages : Leanto.Map Nat Tagged
@[leanto] def book (n : Nat) : Book := ⟨(List.range n).foldl (fun m k => m.insert (k % 3) ⟨[k]⟩) {}⟩
/-- Called as the parameter of `Except` is, which the caller's file has. -/
@[leanto] inductive E where
  | bad
  | worse
@[leanto] def code : E → Nat
  | .bad => 1
  | .worse => 2

end Small.Fixtures.Models.SharedMap
