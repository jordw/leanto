---
section: Added
---
- `leanto dump-ir --plain <Module>` prints the IR before `Machine`, the bodies
  lowering passes on, and `leanto dump-ir --lean <Module>` prints a Lean
  definition `<f>_ir` for each `@[leanto]` function, with each primitive as the
  Lean function `Lower/Prims.lean` maps it to; a function it cannot transcribe
  is listed as refused, with its reason. Both are for the proofs under
  `Correctness/Validate/`; no generated code changes.
