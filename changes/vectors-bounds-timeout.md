---
section: Changed
---
- `leanto vectors`: `Nat`, `Int` and `UIntN` draws now include their bounds
  on purpose (0, 1, `2^32±1`, `2^53±1`, `2^63`, `2^64-1`, `2^64`, negatives
  for `Int`), like `IntN` already did. This bumps the draws version
  (`dist` 1 → 2): regenerate committed vector files and their TypeScript
  replay tests.
