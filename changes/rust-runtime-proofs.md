---
section: Added
---
- Correctness: model-based proofs that the Rust runtime's `Nat`, `Int`,
  `Nat53`/`Int53`, `List` and `Map` operations equal Lean's
  (`Correctness/Runtime/Rust.lean`, `RustStd.lean`, over the trusted host
  model in `HostRust.lean`): arithmetic in both representations, `IntN`
  conversion and power, the Nat53/Int53 division and remainder, list
  indexing and slicing, `merge_sort` equal to `List.mergeSort`, and map
  updates equal to `Std.HashMap`'s. Strings, map iteration and `TreeMap`
  are not covered (docs/findings.md, 2026-12-12).
