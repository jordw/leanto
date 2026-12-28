import tests.fixtures.small.Fixtures.Models.SharedMapUsed.Api
/-! What Lean says of tests/fixtures/small/Fixtures/Models/SharedMapUsed, for report-run.sh. -/
def main : IO Unit := for n in [0, 1, 2, 3, 4, 5, 6, 200, 201, 256] do IO.println (Small.Fixtures.Models.SharedMapUsed.report n)
