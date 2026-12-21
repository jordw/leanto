import Leanto
import tests.fixtures.small.Fixtures.Models.B.Specs
/-! Proofs of the proved specs in `Specs.lean` beside it. -/
namespace Small.Fixtures.Models.B

theorem total_ge : Spec.total_ge := by
  intro d
  simp [total]

theorem score_ge : Spec.score_ge := by
  intro d
  simp [Small.Fixtures.Models.A.score]

end Small.Fixtures.Models.B
