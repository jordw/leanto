---
section: Changed
---
- The IR's runtime primitives are a typed `Leanto.IR.Prim` rather than
  strings, so a pass or backend that does not handle one is reported by
  Lean's exhaustiveness check. Generated code is byte-identical
  (`bin/gen-diff main`).
