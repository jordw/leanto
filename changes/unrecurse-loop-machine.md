---
section: Added
---
- Internal to the old compiler: a proof that, for one covered non-tail
  recursion shape, the loop its unrecurse pass built returns what the
  recursion returned, against its total IR evaluator. That compiler is removed in 0.8 (see old-compiler-removed.md), and 0.8 generated code recurses where Lean recurses, so nothing shipped depends on this pass.
