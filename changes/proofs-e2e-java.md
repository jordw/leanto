---
section: Added
---
- Java: proved end to end. `leanto gen` proves each Java function from its
  Lean definition to the printed Java before writing anything; a form it
  cannot carry refuses the function with a location and a reason, and nothing
  is written for that module. The runtime primitives the generated code calls
  (the fixed-width and signed operations, conversions, `double` operations,
  `Nat53`/`Int53`, and the list and array functions that take a closure) are
  linked to their proofs in Leanto/Small/JavaOps.lean (`javaOK`).
