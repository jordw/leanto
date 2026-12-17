---
section: Added
---
- Proved end to end: `leanto gen` translates each function to the core and
  proves, per function and checked by the kernel, that the generated code
  computes what the Lean definition computes (Leanto/Small/Translate.lean,
  Core.lean and the per-language `*OK` theorems). There is no transcription
  hypothesis and no tested-only output: a function outside what the
  translation covers is refused with its location and the reason, and
  nothing is written for that module.
- Coverage now includes structures and inductives, fixed-width integers
  (`UInt8`..`Int64`), arrays and their operations, loops, lambdas passed to
  `List.map`/`foldl`/`filter`/`all`/`any`, `Option.map`, `Float` and `Char`,
  and `Std.HashMap`/`Std.HashSet` keyed by `Nat`, `Int`, `String`, `Bool`,
  `Char`, the fixed widths and pairs of them, each proved against the Lean
  semantics once. Mutual recursion and loop helpers are proved as equations
  and as folds.
