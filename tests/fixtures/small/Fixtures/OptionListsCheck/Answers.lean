import tests.fixtures.small.Fixtures.OptionLists
/-! Lean's own answers for the host checks of options inside of lists inside of the type (host-run.sh). -/
open Small.Fixtures.OptionLists

def main : IO Unit := do
  let t := gather [some (leaf 2), none, some (leaf 3)]
  IO.println (shown t)
  IO.println (shown (wrap t))
  IO.println (shown (wrap (wrap (leaf 7))))
