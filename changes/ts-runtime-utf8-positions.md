---
section: Added
---
- Correctness: the TypeScript runtime's UTF-8 position functions are proved equal to Lean's
  (`Correctness/Runtime/TSStringPos.lean`, `TSStringFind.lean`, `TSStringFindStr.lean`):
  `strIsValid`, `strGet`, `strPrev`, `strExtract`, `utf8`, and the three searches `strFind`,
  `strRevFind`, `strFindStr` (stated against the IR evaluator's own `searchFwd`/`searchRev`),
  plus `strContains`. `splitOn` and `strReplace` are not proved.
- Correctness: `splitOn` (against Lean's `String.splitOn`, any separator), `treeMapErase`, and the
  `HashMap` wrappers `mapEmpty`, `mapInsertIfNew`, `mapGetIn`, `mapAlterBoxed`, `mapOfList`,
  `setInsertMany` are proved equal to Lean's (`TSStringSplit.lean`, `TSTreeMapErase.lean`,
  `TSHashMapMore.lean`). `strReplace` and the entry-iterating map functions are not.
