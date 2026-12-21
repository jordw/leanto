import tests.fixtures.small.Fixtures.HigherOrder
/-! Lean's own answers for the higher-order host checks (tests/fixtures/small/Fixtures/host-run.sh):
each exported function, specialised in Lean by the known function it is called
with, on the same inputs the six hosts use. -/
open Small.Fixtures.HigherOrder

def main : IO Unit := do
  for x in [0, 3, 7] do
    IO.println s!"withDef={withDef x}"
    IO.println s!"withLambda={withLambda x}"
    IO.println s!"withTwo={withTwo x}"
    IO.println s!"nested={nested x}"
  for (x, k) in [(2, 5), (0, 4)] do
    IO.println s!"withPartial={withPartial x k}"
  for (x, y, k) in [(2, 9, 5), (9, 2, 5), (1, 8, 0)] do
    IO.println s!"withChosen={withChosen x y k}"
  for (n, x, k) in [(0, 5, 2), (3, 5, 2)] do
    IO.println s!"iterated={iterated n x k}"
  for (n, x) in [(3, 5), (1, 0)] do
    IO.println s!"iteratedDef={iteratedDef n x}"
