---
section: Added
---
- Internal to the old compiler: the fuel-monotonicity theorems for its core
  IR evaluator took a single named hypothesis (`ProbeZero`) in place of the
  whole-primitive hypothesis, with every primitive arm proved
  depth-monotone. That compiler is removed in 0.8 (see old-compiler-removed.md), and 0.8 generated code recurses where Lean recurses, so nothing shipped depends on this pass.
