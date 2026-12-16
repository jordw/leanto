---
section: Added
---
- Correctness/Target/TS: a `match` on an `Option` is in TypeScript's checked
  subset (`sim_opt_match`), as a match on a `List` was: 555 of 1508 Fixtures
  functions are covered by `ts_call_rep` (541 before).
- tests/target-ts: the conformance check compares host values exactly. It no
  longer maps a chain of cons cells and an array to one form (lists are drawn
  as chains), a negative control gives every list result as an array, and a
  tree that faults in a function `ts_call_rep` covers is a failure.
