import Leanto
/-! For RefusedMixed: one more type with a map whose values hold lists, in a model that knows nothing of SharedMap. -/
namespace Small.Fixtures.Models.SharedMapOther

@[leanto] structure Shelf where
  rows : Leanto.Map Nat (List Nat)
@[leanto] def shelf (n : Nat) : Shelf := ⟨(List.range n).foldl (fun m k => m.insert (k % 3) [k]) {}⟩

end Small.Fixtures.Models.SharedMapOther
