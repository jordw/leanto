import tests.fixtures.small.Fixtures.RecursiveTypes
/-! Lean's own answers for the host checks of recursive types (tests/fixtures/small/Fixtures/host-run.sh). Each host builds the
same values, calls the generated functions and prints the same lines. -/
open Small.Fixtures.RecursiveTypes

def rule : Rule := .and (.not (.not (.role "admin"))) (.or (.above 100) (.not (.role "guest")))
def query : Query := .both (.tags ["a", "b"]) (.both (.tags []) (.tags ["c"]))
def keys : Tree Nat → List Nat | .leaf => [] | .node l k r => keys l ++ [k] ++ keys r

def main : IO Unit := do
  IO.println (text rule)
  IO.println (text (simplify rule))
  IO.println s!"{depth rule} {depth (simplify rule)}"
  IO.println s!"{same rule (simplify rule)} {same (simplify rule) (simplify (simplify rule))}"
  for w in [⟨"admin", 5⟩, ⟨"guest", 500⟩, ⟨"admin", 500⟩] do IO.println s!"{allows w rule}"
  IO.println (match first ⟨"guest", 500⟩ [⟨"x", rule⟩, ⟨"y", .above 1⟩] with | some r => text r | none => "none")
  IO.println (match first ⟨"guest", 0⟩ [⟨"x", rule⟩, ⟨"y", .above 1⟩] with | some r => text r | none => "none")
  IO.println s!"{",".intercalate (names query)} {",".intercalate (names (swap query))}"
  let t := [4, 2, 9, 2, 7].foldl (fun t k => insert k t) .leaf
  IO.println s!"{sum t} {",".intercalate ((keys t).map toString)}"
  IO.println (last "-" (.step "a" (.step "b" .done)))
  IO.println (last "-" .done)
  -- a function that worked out each part twice would take 2^200 steps
  IO.println s!"{depth (Nat.repeat (fun r => .and r (.role "x")) 200 rule)}"
