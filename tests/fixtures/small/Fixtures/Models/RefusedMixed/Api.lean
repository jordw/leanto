import tests.fixtures.small.Fixtures.Models.SharedMap.Api
import tests.fixtures.small.Fixtures.Models.SharedMapOther.Api
/-! Puts a `Sum` of SharedMap's into a type of SharedMapOther's: each of their files declares its own type of it, so but for TypeScript's this is
refused, where it would be code that doesn't compile. -/
namespace Small.Fixtures.Models.RefusedMixed
open SharedMap SharedMapOther

@[leanto] def both (m : Mark) (l : Label) : Label := match m.on with | .inl 0 => l | _ => ⟨m.on⟩

end Small.Fixtures.Models.RefusedMixed
