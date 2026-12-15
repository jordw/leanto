---
section: Added
---
- TypeScript: function trees are now checked by `TSCheck.chkFn` against their IR, proved sound
  once (`Correctness/Target/TS/Check.lean`, `ts_call_rep`); options (`none`, `getD`) and
  `List.isEmpty` join the checked subset. The checker tracks a kind of each variable's host value
  (not null, a `bigint` in a width's range), which brings in `some x` and unsigned and signed
  fixed-width arithmetic, comparisons and conversions: 448 of 1568 Fixtures functions are covered. Generated TypeScript is unchanged.
