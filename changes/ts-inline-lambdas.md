---
section: Added
---
- Correctness/Target/TS: `List.map` and `List.foldl` of a lambda whose body is
  one expression are in TypeScript's checked subset. The tree evaluator runs
  `rt.listMap((x) => e, xs)` and `rt.listFoldl((a, x) => e, init, xs)` as the
  runtime's loop (quoted and transcribed) with the arrow's body evaluated in
  the environment of the call (`ESimK.list_map`, `ESimK.list_foldl`,
  Correctness/Target/TS/Hof.lean). 581 of 1508 Fixtures functions are covered
  by `ts_call_rep` (555 before), and `Fixtures.Validate.total` is proved end to
  end in TypeScript.
- tests/target-ts: a call on which the IR evaluator runs out of fuel is not made
  on the tree (its result is unknown, and the tree evaluator's budget bounds
  depth, not work); the summary counts them.
