---
section: Added
---
- Internal to the old compiler: the Machine pass was made total, with
  evaluator-level proofs of its stack discipline (pushes and pops, the
  dispatch chain, loop trips); the whole-pass theorem was not proved. That compiler is removed in 0.8 (see old-compiler-removed.md), and 0.8 generated code recurses where Lean recurses, so nothing shipped depends on this pass.
