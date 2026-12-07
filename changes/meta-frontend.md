---
section: Changed
---
- Replaced the LCNF (`Lean.Compiler.LCNF`) lowering frontend with a public
  `Lean.Meta` / kernel `Expr` frontend (`Leanto/Lower/`), removing all
  compiler-internal LCNF dependencies and `leanto dump-lcnf`. `HashMap.alter`
  and `modify` now work inside `for` loops, Rust `x :: xs` tail matching
  outside loops is now O(1) (`docs/costs.md`), Rust redundant clones dropped,
  and VERINA corpus coverage rose to 165/170 lowered (162/162 runnable passing
  in all six languages).
