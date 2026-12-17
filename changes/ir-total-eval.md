---
section: Added
---
- Internal to the old compiler: its core IR evaluator was made total (no
  `partial def`, a depth index guarding the recursion, termination by
  structure or checked measure), with a fuel-monotonicity proof conditional
  on a stated hypothesis about the primitives. That compiler is removed in 0.8 (see old-compiler-removed.md), and 0.8 generated code recurses where Lean recurses, so nothing shipped depends on this pass.
