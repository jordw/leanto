import tests.fixtures.small.Fixtures.Models.B.Api
/-! Model I: uses model B, and B's `Decision` only inside its function. -/
namespace Small.Fixtures.Models.I

/-- B's total of a decision that B's `bump` made. -/
@[leanto] def inside (n : Nat) : Nat :=
  let d := B.bump { amount := n, votes := [n, 2] }
  B.total d + d.amount

end Small.Fixtures.Models.I
