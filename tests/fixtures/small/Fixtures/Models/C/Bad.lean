import Leanto
import tests.fixtures.small.Fixtures.Models.B.Internal
/-! Model C: reaches for model B's internal helper. Gen must refuse it. -/
namespace Small.Fixtures.Models.C

/-- Calls B's `helper`, which is not part of B's public API. -/
@[leanto] def badCall (n : Nat) : Nat := Small.Fixtures.Models.B.helper n

end Small.Fixtures.Models.C
