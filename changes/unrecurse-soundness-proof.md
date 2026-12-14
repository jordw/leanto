---
section: Added
---
- Proofs: `unrecurse_sound` (Correctness/Passes/UnrecurseMain.lean): for a
  self-recursive function of the covered shape (`shapeOk`), the loop
  `unrecurse` writes returns what the recursion returned. It covers 13 of
  the 46 functions the pass rewrites in Examples/ and Fixtures/.
