---
section: Fixed
---
- Python: an array literal of functions (`#[fun _ => 100]`) is a tuple
  literal, typed by the annotation where it is bound, so pyright `--strict`
  no longer reports the lambda's parameter as unknown (it was built with
  `rt.array_push((), lambda x: 100)`; Fixtures/Batch14.lean).
