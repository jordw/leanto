import Small.Fixtures.Models.B.Api
/-! Model A: uses model B's public operations and B's `Decision` type. -/
namespace Small.Fixtures.Models.A

/-- B's total, plus the amount again. -/
@[leanto] def score (d : B.Decision) : Nat := B.total d + d.amount

/-- B's `bump`, as A's. -/
@[leanto] def bumped (d : B.Decision) : B.Decision := B.bump d

end Small.Fixtures.Models.A
