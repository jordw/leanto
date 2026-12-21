import tests.fixtures.small.Fixtures.Models.Tagged.Public
/-! Model Field only reads a field of Tagged's tagged `Session`: it calls no
function of Tagged, and takes the type from Tagged's generated file. -/
namespace Small.Fixtures.Models.Field

/-- The session's generation. -/
@[leanto] def generation (s : Tagged.Session) : Nat := s.generation

end Small.Fixtures.Models.Field
