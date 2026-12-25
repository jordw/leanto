import tests.fixtures.small.Fixtures.ListMaking
/-! What Lean says of tests/fixtures/small/Fixtures/ListMaking.lean, for report-run.sh. -/
def main : IO Unit := for n in [0, 1, 2, 3, 4, 5, 6, 200, 201, 256] do IO.println (Small.Fixtures.ListMaking.report n)
