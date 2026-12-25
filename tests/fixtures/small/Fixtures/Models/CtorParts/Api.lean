import Leanto
/-! Types that CtorUses/Api.lean has constructors of the same names as. -/
namespace Small.Fixtures.Models.CtorParts
structure Item where
  id : Nat
structure Bag where
  ids : List Nat
@[leanto] def weight (x : Item) : Nat := x.id + 1
@[leanto] def inBag (b : Bag) : Nat := b.ids.foldl (· + ·) 0
end Small.Fixtures.Models.CtorParts
