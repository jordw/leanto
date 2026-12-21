import Leanto
/-! A recursion over a list that calls a host callback and is not tail-recursive would run from the last element
(leanto's loop) where Lean runs it from the first: refused, with the reason, rather than called in another order. -/
namespace Small.Fixtures.RefusedCallbackOrder

def go (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => f x + go f xs

@[leanto] def recList (f : Nat → Nat) (xs : List Nat) : Nat := go f xs

end Small.Fixtures.RefusedCallbackOrder
