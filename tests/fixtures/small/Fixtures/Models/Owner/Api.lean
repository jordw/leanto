import tests.fixtures.small.Fixtures.Models.Owner.Types
/-! Model Owner's public API: its functions are here, its types next door. -/
namespace Small.Fixtures.Models.Owner

/-- Whether the session is live. -/
@[leanto] def current (s : Session) : Bool := decide (s.generation > 0)

end Small.Fixtures.Models.Owner
