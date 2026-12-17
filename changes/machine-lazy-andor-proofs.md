---
section: Added
---
- Internal to the old compiler: its proofs followed the IR evaluator's lazy
  `&&`/`||`, and the Machine pass's whole-pass statement and stack invariant
  were stated, though the theorem itself was not proved. That compiler is removed in 0.8 (see old-compiler-removed.md), and 0.8 generated code recurses where Lean recurses, so nothing shipped depends on this pass.
