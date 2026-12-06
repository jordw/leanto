---
section: Added
---
- TypeScript: a consuming entry point `<function>Consume` for each
  `@[leanto]` function that would update an argument's arrays in place if
  it owned them, for state machines the host drives one event at a time
  (`s = stepConsume(s, e)`: O(1) per event where `step` copies, O(n)).
  The caller must not use a consumed value again; `LEANTO_DEV=1` (or
  `rt.setDevChecks(true)`) throws `rt.ConsumedError` when one is passed to
  a consuming function again (docs/guide.md, "Driving a state machine from
  host code"; TS audit #10).
