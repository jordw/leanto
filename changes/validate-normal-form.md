---
section: Added
---
- `gen --validate` proves `f = f_ir` for more functions: Examples 62 to 93
  of 121. The transcription spells operators and library functions as the
  source does (`+`, `-x`, `String.toList`, `(5 : Int64)`, `ByteArray`); new
  last rungs unfold the library functions lowering inlined, compare `Char`
  and `UInt32` as numbers and split one branch at a time; a derived
  `DecidableEq` helper is proved as `decide (f a b) = f_ir a b`
  (docs/transcription-examples.md).
