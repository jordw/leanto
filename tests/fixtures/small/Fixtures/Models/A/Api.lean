import tests.fixtures.small.Fixtures.Models.B.Api
/-! Model A: uses model B's public operations and B's `Decision` type. -/
namespace Small.Fixtures.Models.A

/-- B's total, plus the amount again. -/
@[leanto] def score (d : B.Decision) : Nat := B.total d + d.amount

/-- B's `bump`, as A's. -/
@[leanto] def bumped (d : B.Decision) : B.Decision := B.bump d

/-- A label that spells the dependency's names inside a string: data, left as Lean has it. -/
@[leanto] def label (d : B.Decision) : String := "Decision of " ++ toString d.amount ++ " (DecisionCore, total)"

/-- B's total of a decision built here: A uses B inside, behind a `Nat`. -/
@[leanto] def scoreOf (n : Nat) : Nat := B.total { amount := n, votes := [n] }

end Small.Fixtures.Models.A
