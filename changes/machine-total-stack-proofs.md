---
section: Added
---
- Machine pass is total (no `partial def`: structural recursion, a fuel-bounded
  `gen`, `firstFree` for fresh names; generated code byte-identical), and the
  evaluator-level proofs of its stack discipline are in
  Correctness/Passes/Machine{Eval,Stack,Loop,Mono}.lean: pushes and pops,
  `args_roundtrip`, jump, return, the `pc` dispatch chain and the loop trip.
  The whole-pass theorem is not proved (docs/findings.md).
