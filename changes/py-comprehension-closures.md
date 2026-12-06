---
section: Fixed
---
- Python: a closure made per element of a `map` and kept
  (`xs.map fun n => ⟨fun k => n + k⟩`) saw the last element, because the
  map was a comprehension, whose variable is one cell for all iterations:
  `(13, 13, 13)` for Lean's `[11, 12, 13]`. Such a map is now
  `map(lambda n: …, xs)` (Fixtures/CtorNames.lean, `addAll`).
