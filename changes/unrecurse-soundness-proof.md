---
section: Added
---
- Proofs: `unrecurse_sound` (Correctness/Passes/UnrecurseMain.lean): for a
  self-recursive function of the covered shape (`shapeOk`), the loop
  `unrecurse` writes returns what the recursion returned. This is the
  opt-in path (`gen --deep-recursion`). It covers 15 of the 46 functions the
  pass rewrites in Examples/ and Fixtures/, including parameters whose type's
  `coerce` is not the identity (`UnrecurseCoe.lean`). List cursors
  (`cursorize`) are not covered yet.
