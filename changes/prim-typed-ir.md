---
section: Changed
---
- The IR's runtime primitives are a typed `Leanto.IR.Prim` rather than
  strings. Lean's exhaustiveness check reports a `Prim` match with no arm
  for a constructor and no catch-all, but it does not report a backend that
  forgets a primitive: five of the six backends end their primitive printer
  in a catch-all that derives a runtime call from the primitive's name, so
  an unmapped primitive becomes a call to a runtime symbol that may not
  exist (Rust is the exception: its catch-all is a `compile_error!`, felt at
  host compile time). That a primitive has a printer arm or a runtime symbol
  in every language is enforced instead by `tests/prims/check.py`, which
  reads the primitives the lowering can emit and each backend's runtime.
  Generated code is byte-identical (`bin/gen-diff main`).
