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
- Link 1 covers more: the typed transcription (`leanto dump-ir --lean`)
  prints mutual recursion, `for` loop helpers, type parameters and instance
  arguments, maps, and list/array conversions; `gen --validate` proves a
  mutual block's equations together and a loop helper as a fold; the
  denotation covers more primitives. `validate --verbose` names what keeps a
  proved function under the transcription hypothesis.
- Link 1 without the transcription hypothesis covers structures and
  inductives (a universe `gen --validate` generates per program and the
  kernel checks) and fixed-width integers (`UInt8`..`Int64`, proved once in
  Correctness/Transcription/Fixed.lean). The printer prints a `declare`
  before its assignment, callees before their callers, and proves more
  fold lemmas.
- Link 1's denotation covers `Array`, loops' cursors, lambdas passed to
  `List.map`/`foldl`/`filter`/`all`/`any`, `Option.map`, `Array.foldl`/
  `all`/`any`/`modify`, and `Float` and `Char`, each proved against the IR
  evaluator once (Correctness/Transcription/Arrays.lean, Closures.lean,
  FloatChar.lean). The transcription prints list and pair literals at their
  IR type, a `HashSet` as itself, and an Array's `xs[i]`, so fewer printed
  definitions fail to elaborate (56 of 1278 → 31 of 1293).
  `tests/validate/hypothesis.sh` checks the "under the transcription
  hypothesis" label and its `--require-proved` refusal on
  `Fixtures/ValidateHyp.lean` in TypeScript, Rust, Go and Java.
- `gen --validate` refuses a wrong denotation at once: the kernel check
  compares beta-reduced sides (an open literal made it unfold Lean's Float
  model, past 15 GB), and each check is bounded at 20000 heartbeats, beyond
  which the function keeps the transcription hypothesis.
- Link 1's denotation covers `Std.HashMap` and `Std.HashSet` keyed by `Nat`,
  `Int`, `String`, `Bool`, `Char`, the fixed widths and pairs of them
  (`empty`, `insert`, `erase`, `get?`, `getD`, `contains`, `size`,
  `isEmpty`), proved against the IR evaluator once
  (Correctness/Transcription/Maps.lean, MapKeys.lean, MapRelabel.lean), and
  `max`, `min`, `Nat.repr`, `Int.neg`, `String.length`, `List.range`/
  `reverse`/`append` and `Option.some`/`getD`/`isSome`/`isNone`
  (Misc.lean).
