import tests.fixtures.small.Fixtures.Models.Tagged.Data
/-! Model Tagged's functions. -/
namespace Small.Fixtures.Models.Tagged

/-- Whether the session is live. -/
@[leanto] def current (s : Session) : Bool := decide (s.generation > 0)

end Small.Fixtures.Models.Tagged
