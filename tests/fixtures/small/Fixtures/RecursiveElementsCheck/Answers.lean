import tests.fixtures.small.Fixtures.RecursiveElements
/-! Lean's own answers for the hosts in host/. -/
open Small.Fixtures.RecursiveElements

def main : IO Unit := do
  IO.println s!"{sumInts (.node (.node .leaf (-7) .leaf) 3 .leaf)}"
  IO.println s!"{anyFlag (.node .leaf false .leaf)} {anyFlag (.node .leaf true .leaf)}"
  IO.println s!"{sumPoints (.node .leaf ⟨4⟩ (.node .leaf ⟨5⟩ .leaf))}"
  IO.println s!"{sumSmall (.node .leaf 255 (.node .leaf 2 .leaf))}"
  IO.println s!"{sumBag (.node (.leaf #[1, 2]) (.leaf #[]))}"
