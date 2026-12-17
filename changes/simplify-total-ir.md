---
section: Changed
---
- Internal to the old compiler: its IR simplifier was made total (no
  `partial def`, same rewrites, structural recursion), so its correctness
  could be proved. That compiler is removed in 0.8 (see old-compiler-removed.md), and 0.8 generated code recurses where Lean recurses, so nothing shipped depends on this pass.
