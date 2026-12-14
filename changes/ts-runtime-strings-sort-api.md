---
section: Added
---
- Correctness: the TypeScript runtime's `mergeSort`, `treeBuild`, the `size` field,
  `treeMapToList`/`Keys`/`Foldl`, `has`/`get`/`getD`, min/max key, `any`/`all`, `filter`
  and `treeMapOf` are proved equal to `List.mergeSort` and `Std.TreeMap`'s operations,
  and `strLength`, `charOfNat`, `charLt`, `charLe`, `stringLt`, `strUtf8Size` equal to
  Lean's (Correctness/Runtime/TSSort.lean, TSTreeMapApi.lean, TSString.lean,
  TSStringUtf8.lean). The UTF-8 position functions and HashMap are not yet proved.
