import Fixtures.NestedFold

/-! Lean's results of `Fixtures.NestedFold.checkAt` (lists built by `::` in
folds and loops nested in one another, Leanto/InPlace.lean) for every name
and size, which each language's `nested_fold` test compares with the
generated code's. -/

open Lean Fixtures.NestedFold

def main : IO Unit := do
  let cs := names.flatMap fun w => sizes.map fun n =>
    Json.mkObj [("w", .str w), ("n", .str (toString n)), ("result", .str (toString (check w n)))]
  IO.println (Json.mkObj [("cases", .arr cs.toArray)]).pretty
