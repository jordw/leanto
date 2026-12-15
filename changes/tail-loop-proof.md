---
section: Added
---
- Proved: the self tail call loop (`tailLoopBody`, Leanto/TailLoop.lean)
  preserves meaning against the total IR evaluator: whenever a call of the
  original function returns `v`, the function whose body is the loop
  returns `v` on the same arguments with enough fuel (`tailLoop_sound`,
  `tailLoop_evalCall` in Correctness/Passes/TailLoop.lean). Assumed:
  `ProbeZero`, distinct parameter names, no binder named like a parameter,
  and `coerce` the identity on the parameter types. Not proved: replacing
  the function in place (program congruence) and `cursorize`.
