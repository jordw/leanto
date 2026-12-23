import tests.fixtures.small.Fixtures.Models.G.Api
import tests.fixtures.small.Fixtures.Models.H.Api
import tests.fixtures.small.Fixtures.Models.I.Api
/-! Lean's own answers for chain-check.sh's hosts. -/
def main : IO Unit := do
  for n in [0, 7, 2 ^ 70] do
    IO.println (Small.Fixtures.Models.G.twiceScore n)
    IO.println (Small.Fixtures.Models.H.bumpedScore n)
    IO.println (Small.Fixtures.Models.I.inside n)
