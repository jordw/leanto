---
section: Added
---
- Core IR evaluator: no `partial def` left in `Leanto/IR/Eval.lean`,
  `EvalPrim.lean` or `Value.lean`. Evaluation takes a depth index that
  guards the recursion, and every function now terminates by structure or
  by a checked measure. Outputs and faults are unchanged: `bin/test --lang
  ir` passes, and the replay over `tests/vectors` agrees on every case.
- Correctness/Eval/Fuel.lean: a proof that a run which does not run out of
  fuel gives the same value, fault and heap with more fuel
  (`fuel_mono_state`, `evalCall_mono`), conditional on a stated hypothesis
  about the primitives (`PrimsMono`), which is not yet proved.
