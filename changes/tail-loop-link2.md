---
section: Added
---
- Proofs, link 2: a function lowering turned into a self tail call loop is
  now proved end to end against its loop. `gen` checks the loop against the
  plain declaration (Leanto/IR/TailLoopCheck.lean) and the trees against the
  program with the loops; `withLoops_evalCall`
  (Correctness/Passes/TailLoopRel.lean) carries a returning call back to the
  plain program, on top of a two-program simulation of the evaluator
  (Correctness/Passes/Rel/). Lists walked by index (`cursorize`) are not
  covered yet.
