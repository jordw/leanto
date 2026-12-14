---
section: Added
---
- Correctness: the TypeScript simulation proves `if`/`else if`, calls to proved
  functions and recursion (`sim_call`): 106 Fixtures functions through link 3
  (87 before). The IR side of `match` is proved (`Correctness/Target/TS/Match.lean`);
  the `match` case of the statement theorem is not finished.
