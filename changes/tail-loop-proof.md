---
section: Added
---
- Internal to the old compiler: a proof that its self tail-call loop
  preserves meaning against its total IR evaluator, under stated assumptions
  (`ProbeZero`, distinct parameter names, `coerce` the identity on the
  parameter types), without a proof of replacing the function in place. That compiler is removed in 0.8 (see old-compiler-removed.md), and 0.8 generated code recurses where Lean recurses, so nothing shipped depends on this pass. A direct self call in
  tail position is still a loop in 0.8.
