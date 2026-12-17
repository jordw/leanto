---
section: Added
---
- TypeScript: the 266 of the Fixtures' 1564 functions the new translator
  takes are printed from a syntax tree, byte-identical to before. The tree has an
  evaluator, a proof of its fuel monotonicity and a simulation theorem for
  straight-line functions over `Nat`/`String`/`Bool` (`sim_call`:
  87 Fixtures functions), a round-trip test against
  TypeScript's own parser and a node comparison in the ts lane.
  The proof for `if`, `match`, loops, calls and the remaining primitives is
  not done.
