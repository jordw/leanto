import tests.fixtures.small.Fixtures.MapBeside
/-! What Lean says of the calls that the hosts beside this make. -/
open Small.Fixtures.MapBeside
def main : IO Unit := do
  let m := count (count noCounts "a" ⟨[1, 2]⟩) "b" ⟨[]⟩
  IO.println (",".intercalate (entries m))
  IO.println (",".intercalate (entries (count m "a" ⟨[3]⟩)))
  IO.println (pagesIn (book ["x", "yy", "x"]))
