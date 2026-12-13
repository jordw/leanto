---
section: Added
---
- TypeScript: the 266 of the Fixtures' 1564 functions the new translator
  (Leanto/Backend/TSLower.lean) takes are printed from a syntax tree
  (Leanto/Backend/TSAst.lean), byte-identical to before; the tree has an
  evaluator and proofs of its fuel monotonicity (Correctness/Target/TS), a
  round-trip test against TypeScript's own parser and a node comparison
  (tests/target-ts, lane ts). The proof that the tree means what the IR means
  is not finished.
