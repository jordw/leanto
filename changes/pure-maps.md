---
section: Changed
---
- The IR evaluator holds a map as a value (`Std.HashMap.Raw`,
  `Std.TreeMap.Raw`) instead of a handle into its state, so a map can be
  passed to and returned from a function in link 1's value correspondence;
  results, iteration order included, are unchanged (`rawAlter`/`rawModify`
  are proved equal to `HashMap.alter`/`modify`, Correctness/Eval/RawMap.lean).
