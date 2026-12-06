---
section: Added
---
- `Array.find?`, `Array.findSome?`, `Array.findRev?` and
  `Array.findSomeRev?` are supported in every language (they were rejected
  as "types as values (`Id.instMonad`)"). Other `Array` library functions
  written over `Id` (`filterMap`, `partition`, `zipWith`, `count`) are still
  rejected, now with an error naming the `List` version to use
  (Fixtures/ArrayFind.lean, docs/limitations.md).
