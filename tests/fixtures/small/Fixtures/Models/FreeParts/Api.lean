import Leanto
/-! A type that FreeChain/Api.lean has inside of one made of itself, in a constructor of the same name. -/
namespace Small.Fixtures.Models.FreeParts
structure Item where
  id : Nat
@[leanto] def weight (x : Item) : Nat := x.id + 1
end Small.Fixtures.Models.FreeParts
