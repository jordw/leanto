import Leanto
/-! For MixedMaps and RefusedMixed: one more type with a map whose values hold lists, and one more with a `Sum`, in a model that knows nothing of
SharedMap. -/
namespace Small.Fixtures.Models.SharedMapOther

@[leanto] structure Shelf where
  rows : Leanto.Map Nat (List Nat)
@[leanto] def shelf (n : Nat) : Shelf := ⟨(List.range n).foldl (fun m k => m.insert (k % 3) [k]) {}⟩

@[leanto] structure Label where
  on : Sum Nat String
@[leanto] def label (s : String) : Label := ⟨.inr s⟩

end Small.Fixtures.Models.SharedMapOther
