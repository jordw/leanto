import tests.fixtures.small.Fixtures.RecursiveTwoTypes
/-! Lean's own answers for the hosts in host/. -/
open Small.Fixtures.RecursiveTwoTypes

def main : IO Unit := do
  IO.println s!"{sumTree (.node (.node .leaf 7 .leaf) 3 .leaf)}"
  IO.println s!"{joinTree (.node (.node .leaf "a" .leaf) "b" .leaf)}"
  IO.println s!"{sumAll #[.node .leaf 4 .leaf, .leaf, .node .leaf 5 .leaf]}"
  IO.println s!"{sumWood ⟨"oak", .node .leaf 6 .leaf⟩}"
  IO.println s!"{joinWood ⟨"oak", .node .leaf "s" .leaf⟩}"
