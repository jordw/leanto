import tests.fixtures.small.Fixtures.Models.SharedMap.Api
import tests.fixtures.small.Fixtures.Models.SharedMapOther.Api
/-! Takes a map of SharedMap's and one of SharedMapOther's, both with lists in them: they are the runtime's `Map`, and one type. And
a `Sum` of SharedMap's alone, though SharedMapOther's file declares one too. -/
namespace Small.Fixtures.Models.MixedMaps
open SharedMap SharedMapOther

@[leanto] def both (b : Book) (s : Shelf) : Nat := b.pages.toList.length + s.rows.toList.length
/-- A map from the one model's type into the other's. -/
@[leanto] def moved (b : Book) : Shelf := ⟨b.pages.toList.foldl (fun m p => m.insert p.1 p.2.tags) {}⟩
@[leanto] def marked (m : Mark) : Nat := match m.on with | .inl n => n | .inr s => s.length
@[leanto] def again (m : Mark) : Mark := ⟨match m.on with | .inl n => .inl (n + 1) | .inr s => .inr (s ++ "!")⟩

end Small.Fixtures.Models.MixedMaps
