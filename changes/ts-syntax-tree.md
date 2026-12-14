---
section: Added
---
- TypeScript: the 266 of the Fixtures' 1564 functions the new translator
  (Leanto/Backend/TSLower.lean) takes are printed from a syntax tree
  (Leanto/Backend/TSAst.lean), byte-identical to before. The tree has an
  evaluator, a proof of its fuel monotonicity and a simulation theorem for
  straight-line functions over `Nat`/`String`/`Bool` (`sim_call`,
  Correctness/Target/TS: 87 Fixtures functions), a round-trip test against
  TypeScript's own parser and a node comparison (tests/target-ts, lane ts).
  The proof for `if`, `match`, loops, calls and the remaining primitives is
  not done.
