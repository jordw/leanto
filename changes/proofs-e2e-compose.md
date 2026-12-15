---
section: Added
---
- Proved end to end, TypeScript and Rust: one theorem per language chains
  every link of proposals/proofs-0.8.md for each function a decidable check
  accepts (`ts_end_to_end`, `rust_end_to_end` in Correctness/EndToEnd/; the
  checks `tsE2eOk`, `rsE2eOk` in Leanto/EndToEnd/). The backend's trees are
  checked against the plain IR, so the passes in between need no proof; the
  Rust runtime functions of 21 primitives are linked to their proofs
  (`RustLink`). One named hypothesis remains, `TranscriptionFaithful` (the
  printed transcription computes what the IR evaluator computes); see
  docs/end-to-end.md. `gen --validate` labels such a function
  `leanto: proved end to end (TS)` / `(Rust)`; every `gen` prints how many
  exported functions are not proved end to end, bucketed by the first link
  that fails; `gen --require-proved` (opt-in) refuses, with each function's
  location and reason, if any is not (every function in Python, Ruby, Go and
  Java, which have no backend proof). `tests/e2e/coverage.sh` counts them.
