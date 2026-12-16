---
section: Added
---
- TypeScript: generated function bodies are a mechanical translation of the
  Core IR. Every body goes IR -> syntax tree -> text, the only path: a form
  the tree cannot express is refused with a location and a reason. Inside
  generated code a `List` is an immutable cons cell (`nil`/`cons`, matched by
  its tag and field reads), an `Array` a JS array, an `Option` a tagged value
  (`none`/`some`, nested options included), and `Nat`/`Int` are `bigint`.
  Exported signatures, JSON codecs and the ABI are unchanged: arrays, `null`
  and numbers are converted at the exported entry points.
- Correctness/Target/TS: the representation relation is exact (a list is a
  chain, an array a JS array, an option a tagged object), and a `match` on a
  list is in the checked subset (`sim_list_match`); `ts_call_rep` and
  `ts_end_to_end` are proved with no new hypotheses.
