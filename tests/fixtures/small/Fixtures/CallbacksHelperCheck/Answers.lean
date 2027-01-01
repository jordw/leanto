import tests.fixtures.small.Fixtures.CallbacksHelper
/-! What Lean says of tests/fixtures/small/Fixtures/CallbacksHelper.lean, for report-run.sh. -/
def main : IO Unit := for n in [0, 1, 2, 3, 4, 5, 200, 300] do IO.println (Small.Fixtures.CallbacksHelper.report n)
