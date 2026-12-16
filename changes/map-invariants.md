---
section: Added
---
- Proofs: every map inside an IR evaluator value is well formed, and stays so
  through every primitive and evaluation step (`evalCall_mapsOk`,
  Correctness/Eval/MapsOkEval.lean), for arguments from the denotation's
  encoding (`encs_ok`); normalizing a `Nat`/`String` key does nothing
  (`mapKeyIn_eq_self`).
