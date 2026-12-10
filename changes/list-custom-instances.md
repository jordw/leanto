---
section: Fixed
---
- `List.contains`, `List.elem`, `Array.contains` (and `List.sum`) no longer
  ignore a user-defined `BEq`/`Add`/`Zero` instance for a builtin element
  type: the `list_contains`/`list_elem` primitives compared structurally,
  so a case-insensitive `BEq String` was not used. The primitive is now
  taken only for a plain builtin instance; otherwise the generic
  definition, which calls the given dictionary, is lowered. An anonymous
  `Max.mk`/`Min.mk` is likewise no longer read as the builtin `Max.max`/
  `Min.min` on `Nat`/`Nat53`/`Int53`. Cases are in
  `Fixtures/CustomList.lean`, replayed in every language.
