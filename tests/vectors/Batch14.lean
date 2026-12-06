import Fixtures.Batch14

/-! Lean's results of `Fixtures.Batch14.summary` (`HashMap.alter`/`modify`,
functions in an array literal, recursion through `Option.map`, `fun (k, _)`,
lambdas returning lambdas, subscripted locals, constructors named like the
types they hold), which each language's `batch14` test compares with the
generated code's; and of `nestedTotal` on one valid argument
(tests/ts/batch14.test.ts). -/

open Lean Fixtures.Batch14

def main : IO Unit := do
  let cs := cases.map fun (s, k) =>
    Json.mkObj [("s", .str s), ("k", .str (toString k)), ("result", .str (summary s k))]
  let nested := nestedTotal [some 1, none, some 2] (some [3, 4]) (some 5)
  IO.println (Json.mkObj [("cases", Json.arr cs.toArray), ("nested", .str (toString nested))]).pretty
