import tests.fixtures.small.Fixtures.Models.SharedMap.Api
import tests.fixtures.small.Fixtures.Models.SharedMapOther.Api
/-! Takes a map of SharedMap's and one of SharedMapOther's: each of their files declares its own type of them, so but for TypeScript's this is
refused, where it would be code that doesn't compile. -/
namespace Small.Fixtures.Models.RefusedMixed
open SharedMap SharedMapOther

@[leanto] def both (b : Book) (s : Shelf) : Nat := b.pages.toList.length + s.rows.toList.length

end Small.Fixtures.Models.RefusedMixed
