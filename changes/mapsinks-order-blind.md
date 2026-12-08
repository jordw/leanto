---
section: Fixed
---
- `Std.HashMap`/`HashSet` `toList` whose result reaches only an order-blind
  consumer lowered for `any`, `all`, `length`, `isEmpty` and (for value-key
  elements) `contains`/`elem`; `List.contains`/`List.elem` over a pair or
  structure element fell back to compiled Lean and rejected the iterator even
  though membership is order-blind. An order-blind sink whose collection
  comes from a table iterator (or an order-blind `List` op over one) now
  lowers that collection as an order-free `iterOps` primitive on every path,
  including the compiled-definition fallback (Leanto/Lower/Expr.lean;
  Fixtures/Collections.lean `mapSinks`, replayed in all six languages). The
  VERINA corpus: `longestGoodSubarray` (verina_advanced_29) now lowers and
  reproduces Lean in TypeScript, Ruby, Java, Go, Python and Rust — with the
  two Float tasks added since, 164 of 164 runnable tasks behaviour-correct
  (167/170 lowered; corpus/REPORT.md).