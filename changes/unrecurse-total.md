---
section: Changed
---
- The old compiler's tail-call rewriting pass and the IR helpers it uses were
  made total (structural recursion, bounded fresh-name searches in place of
  `while` loops), with the same results. That compiler is removed in 0.8 and
  its output superseded by `leanto gen` (see old-compiler-removed.md).
