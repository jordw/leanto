---
section: Added
---
- `Int8`..`Int64` and `ISize` (Lean's signed fixed-width integers, twos
  complement over `UIntN`) are now supported in every backend and runtime,
  with the exact Lean semantics: wrapping on overflow, truncating signed
  `/` and `%` (sign of the dividend; `div` by 0 is 0, `mod` by 0 is the
  dividend, `min / -1` wraps to `min`), shifts by the amount `smod` the
  width, sign-extension on widening and truncation on narrowing, `toNat`
  clamping negatives to 0, and the `IntN.toFloat` / `Float.toIntN`
  round-trips (which the Float work had rejected). A signed fixed-width type
  is a `Ty.sint bits` in the Core IR with `sint<bits>_<op>` primitives and a
  JSON codec of signed decimal digits in `[-2^(bits-1), 2^(bits-1)-1]`. The
  Go and Rust backends share one result-type table for them (`Common.lean`
  `constPrimTy`/`sintOpAny?`). Fixtures (`Fixtures/IntN`), a replayed suite
  (`Fixtures/Replay/IntN`), and a differential-fuzz kind (`sint`) cover the
  edges; the expected values come from Lean.