---
section: Added
---
- Proved end to end, Go: `leanto gen` builds each Go function and proves it
  from the Lean definition to the printed Go before writing anything; a form
  it cannot carry refuses the function with its location and the reason, and
  nothing is written. The Go runtime functions the generated code calls are
  linked to their proofs (Leanto/Small/GoOps.lean, `goOK`).
