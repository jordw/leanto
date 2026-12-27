import Leanto
/-! Calls that do run twice on one path, in what `decide` decides: refused. -/
namespace Small.Fixtures.RefusedCallbackDecide

@[leanto] def both (f : Nat → Nat) (a : Nat) : Bool := decide (3 ≤ f a ∧ f a ≤ 5)
@[leanto] def beside (f : Nat → Nat) (a : Nat) : Bool := decide (3 ≤ f a) && decide (f a ≤ 5)

end Small.Fixtures.RefusedCallbackDecide
