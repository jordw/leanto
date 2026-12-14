---
section: Added
---
- Proofs that the Rust runtime's `str_split_on`, `str_replace` and `TreeMap` (insert, erase, lookup, size, filter, folds, min/max, lists, of_list) equal Lean's `String.splitOn`, `String.replace` and `Std.TreeMap` (`Correctness/Runtime/RustStrSplit.lean`, `RustStrReplace.lean`, `RustTree.lean`); `TreeMap` keys are `Int`-ordered.
