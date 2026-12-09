---
section: Fixed
---
- `UInt8.toFloat`, `UInt16.toFloat`, `UInt32.toFloat`, `UInt64.toFloat` and
  `USize.toFloat` did not run in some languages. Ruby and Python raised
  `NoMethodError` and `AttributeError`: the lowering calls `float_from_uint8`
  … `float_from_uint64`, but their runtimes defined `float_from_u8` …
  `float_from_u64`. Java's `UInt64`/`USize` conversion took a `BigInteger`
  where the generated code passes the `long` that holds the unsigned bits, so
  any call failed to compile. Ruby and Python now define the emitted names, and
  Java's conversion takes the unsigned `long`. Regression: Fixtures/Replay/UIntFloat.lean.
