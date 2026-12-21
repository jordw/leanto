import tests.fixtures.small.Fixtures.NestedOption
/-! Lean's own answers for the nested-option host checks (tests/fixtures/small/Fixtures/host-run.sh): `code` and
`keep` on `none`, `some none` and `some (some 5)`, then `wrap ["a", "b"]` for k = 0, 1, 2.
Each host builds the same inputs, calls the generated functions and prints the same lines. -/
open Small.Fixtures.NestedOption

def render : Option (Option Nat) → String
  | none => "none"
  | some none => "some none"
  | some (some n) => s!"some (some {n})"

def renderList : Option (Option (List String)) → String
  | none => "none"
  | some none => "some none"
  | some (some xs) => s!"some (some [{",".intercalate xs}])"

def main : IO Unit := do
  for x in [none, some none, some (some 5)] do
    IO.println s!"{code (keep x)} {render (keep x)}"
  for k in [0, 1, 2] do
    IO.println (renderList (wrap ["a", "b"] k))
