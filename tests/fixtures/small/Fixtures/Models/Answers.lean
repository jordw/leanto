import tests.fixtures.small.Fixtures.Models.A.Api
import tests.fixtures.small.Fixtures.Models.B.Api
/-! Lean's own answers for the models host checks (tests/fixtures/small/Fixtures/Models/host-check.sh):
`score`, `total` and `bumped.amount` on the decision the hosts build. -/

def modelsAnswersD : Small.Fixtures.Models.B.Decision := ⟨7, [1, 2, 3]⟩

def main : IO Unit := do
  IO.println (Small.Fixtures.Models.A.score modelsAnswersD)
  IO.println (Small.Fixtures.Models.B.total modelsAnswersD)
  IO.println ((Small.Fixtures.Models.A.bumped modelsAnswersD).amount)
