---
section: Changed
---
- `leanto vectors`: `Nat`, `Int` and `UIntN` draws now include their bounds
  on purpose (0, 1, `2^32±1`, `2^53±1`, `2^63`, `2^64-1`, `2^64`, negatives
  for `Int`), like `IntN` already did. This bumps the draws version
  (`dist` 1 → 2): regenerate committed vector files and their TypeScript
  replay tests.

---
section: Fixed
---
- `leanto vectors` and `leanto eval`: a Lean program that dies or hangs
  (for example a function building a list of `2^64` elements) was blamed on
  a missing `Leanto.EncodeJson`. It is now reported with its real exit
  code/signal (vectors also names the function and draw), and both commands
  gained `--timeout SECONDS` (default 120, 0: no limit) that kills it.
