---
section: Added
---
- Internal to the old compiler: a soundness proof for its unrecurse pass on
  the covered self-recursion shape. That compiler is removed in 0.8 (see old-compiler-removed.md), and 0.8 generated code recurses where Lean recurses, so nothing shipped depends on this pass.
