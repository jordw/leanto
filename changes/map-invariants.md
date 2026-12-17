---
section: Added
---
- Internal to the old compiler: proofs that every map inside an IR evaluator
  value is well formed and stays so through every primitive and evaluation
  step, and that normalizing a `Nat`/`String` key does nothing. That compiler
  is removed in 0.8 (see old-compiler-removed.md), and 0.8 generated code
  recurses where Lean recurses, so nothing shipped depends on this pass.
