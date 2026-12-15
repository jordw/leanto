---
section: Added
---
- Rust, proved end to end: `RustLink` now covers 110 primitives instead of 21 (tuples, `String +`,
  `List` map/fold/filter/all/any/sum/take/drop/head/last/append/reverse/range, `Nat`/`Int` max, min,
  pow, shifts, repr, conversions, `Option`/`Except` constructors, `char` comparisons, arrays'
  push/get/extract, and the unsigned `uN` operations at 8, 16, 32 and 64 bits); `Display` of `Nat`
  and `Int` is proved in `Correctness/Runtime/RustFmt.lean`. Rust functions proved end to end go
  from 143 to the number in docs/end-to-end.md (Correctness/EndToEnd/RustPrims.lean).
