---
section: Added
---
- Correctness/Target/TS: a record field of a list, option or array type is read
  at that kind, so a `match` on an option field and a `List.map` over a list
  field are in TypeScript's checked subset (`RepF` states each field's kind;
  `Rep.recK_inv`). 96 of 273 Examples functions and 604 of 1508 Fixtures
  functions are covered by `ts_call_rep`.
