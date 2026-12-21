import tests.fixtures.small.Fixtures.Models.Owner.Api
/-! Model Review takes Owner's `Session`, declared in Owner/Types.lean. -/
namespace Small.Fixtures.Models.Review

/-- Owner's `current`, through Owner's generated file. -/
@[leanto] def live (s : Owner.Session) : Bool := Owner.current s

end Small.Fixtures.Models.Review
