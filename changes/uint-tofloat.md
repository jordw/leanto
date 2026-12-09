---
section: Fixed
---
- Ruby and Python: `UInt8.toFloat`, `UInt16.toFloat`, `UInt32.toFloat`,
  `UInt64.toFloat` and `USize.toFloat` raised `NoMethodError` (Ruby) or
  `AttributeError` (Python). The lowering calls `float_from_uint8` …
  `float_from_uint64`, but the runtimes defined `float_from_u8` …
  `float_from_u64`. They now define the names the lowering emits, as the
  TypeScript, Java and Go runtimes already did (Fixtures/Replay/UIntFloat.lean).
