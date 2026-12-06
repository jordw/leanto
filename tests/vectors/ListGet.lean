import Fixtures.ListGet

/-! Lean's results of `Fixtures.ListGet.summary` (the library's `xs[i]?` on
a `List`), which each language's `listget` test compares with the generated
code's. -/

open Lean Fixtures.ListGet

def main : IO Unit := do
  let cs := cases.map fun (s, k) =>
    Json.mkObj [("s", .str s), ("k", .str (toString k)), ("result", .str (summary s k))]
  IO.println (Json.arr cs.toArray).pretty
