import tests.fixtures.small.Fixtures.Models.A.Api
/-! Model G: uses model A, which uses model B. G's output reaches B's file
through A's, so gen of G checks B's file too. -/
namespace Small.Fixtures.Models.G

/-- A's `scoreOf`, twice. -/
@[leanto] def twiceScore (n : Nat) : Nat := A.scoreOf n + A.scoreOf n

end Small.Fixtures.Models.G
