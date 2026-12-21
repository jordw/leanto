import Leanto
import tests.fixtures.small.Fixtures.Models.B.Api
import tests.fixtures.small.Fixtures.Models.A.Api
/-! Specs for the Models fixtures' `--emit-schema` guarantees. -/
namespace Small.Fixtures.Models.B.Spec

/-- B's total is at least the amount. -/
def total_ge : Prop :=
  ∀ d : Small.Fixtures.Models.B.Decision, d.amount ≤ Small.Fixtures.Models.B.total d

/-- A's score is at least B's total. -/
def score_ge : Prop :=
  ∀ d : Small.Fixtures.Models.B.Decision,
    Small.Fixtures.Models.B.total d ≤ Small.Fixtures.Models.A.score d

/-- A's score is at most twice B's total (checked by tests only). -/
@[leanto_unproved]
def score_le : Prop :=
  ∀ d : Small.Fixtures.Models.B.Decision,
    Small.Fixtures.Models.A.score d ≤ 2 * Small.Fixtures.Models.B.total d

end Small.Fixtures.Models.B.Spec
