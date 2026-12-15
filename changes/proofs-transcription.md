---
section: Added
---
- Proved end to end: link 1's transcription hypothesis is discharged for
  every function whose transcription is a denotation. `Leanto/Denote.lean`
  gives the transcribable IR a meaning in Lean; `evalCall_den`
  (Correctness/Transcription/Sound.lean) proves, once for every program, that
  the evaluator computes it; `gen --validate` has the kernel check, per
  function, that the printed `f_ir` is its plain IR's denotation. The new
  `ts_end_to_end_den` and `rust_end_to_end_den` have no hypothesis; a
  function outside the denotation keeps it and is no longer labelled proved
  end to end (docs/end-to-end.md).
