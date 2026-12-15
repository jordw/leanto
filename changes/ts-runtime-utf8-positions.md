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
- Correctness: `strReplace`, the entry-iterating map functions (`mapAny`, `mapAll`, `mapUnion`,
  `mapFilter`, `mapInter`, `mapDiff`, `setEq`) and the numeric and string argument checks (`ckNat`,
  `ckFin`, `ckInt`, `ckUint`, `ckSint`, `ckN53`, and the loop behind `ckStr`) are proved against Lean
  (`TSStringReplace.lean`, `TSHashMapIter.lean`, `TSChecks.lean`).
- Correctness: the shape and string argument checks, `hashStr`/`hashMix`/`hashBig`, and the helpers
  `panicUnless`, `unreachable`, `badTag`, `consumeArg`, `consumeRet` are proved
  (`TSChecksShape.lean`, `TSHash.lean`, `TSEffects.lean`). Of the runtime functions the generated
  TypeScript calls, only `keyOf`/`ValueMap` and the float functions remain unproved.
- Proofs of the `ValueMap` hash index (`find`, `set`, `delete`, `adopt`, with `keyOf` as the no-`KeyFn` index) and of `keyOf` injectivity on scalars and arrays (`Correctness/Runtime/TSValueMap.lean`, `TSKeyOf.lean`); the findings entry lists every runtime function the generated TS calls with what is proved and why the rest is not.
