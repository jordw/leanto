import tests.fixtures.small.Fixtures.Models.A.Api
/-! Model H: uses model A, and B's `Decision`, which A's file has from B's, only inside its functions. -/
namespace Small.Fixtures.Models.H

/-- A's `score` of a decision that A's `bumped` made. -/
@[leanto] def bumpedScore (n : Nat) : Nat := A.score (A.bumped { amount := n, votes := [n, 1] })

end Small.Fixtures.Models.H
