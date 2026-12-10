---
section: Fixed
---
- `bin/corpus --set hard` runs again: it builds the hard corpus's
  non-refused modules one by one instead of failing the whole run on the
  five modules leanto refuses by design (recorded as not lowered).
  Corpus vector results (`corpus/vectors/*.json`, `corpus/hard/vectors/*.json`)
  are no longer committed; `bin/corpus` computes them from the committed
  Lean programs at run time, like `tests/vectors/*.json`.
