---
section: Changed
---
- Correctness proofs follow the lazy `&&`/`||` of the IR evaluator: the
  non-lazy primitives' evaluation equation is `Correctness/Eval/PrimEager.lean`,
  and the Rust tree evaluator short-circuits as the IR does
  (Correctness/Target/Rust). The Machine whole-pass statement and its stack
  invariant are stated in Correctness/Passes/MachineGoal.lean; the theorem is
  not proved (docs/findings.md).
