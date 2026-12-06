import Fixtures.ArrayFind

/-! Lean's results of `Fixtures.ArrayFind.summary` (the library's
`Array.find?`, `findSome?`, `findRev?`, `findSomeRev?`), which each
language's `arrayfind` test compares with the generated code's. -/

open Lean Fixtures.ArrayFind

def main : IO Unit := do
  let cs := cases.map fun (s, k) =>
    Json.mkObj [("s", .str s), ("k", .str (toString k)), ("result", .str (summary s k))]
  IO.println (Json.arr cs.toArray).pretty
