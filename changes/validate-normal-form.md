---
section: Added
---
- The translation proof covers more functions: operators and library functions
  are spelled as the source spells them (`+`, `-x`, `String.toList`,
  `(5 : Int64)`, `ByteArray`), library functions lowering inlines are unfolded
  one rung at a time, `Char` and `UInt32` compare as numbers, and a derived
  `DecidableEq` helper is proved as `decide (f a b) = ...`. In 0.8 `leanto gen`
  proves every translation it writes and refuses the rest.
