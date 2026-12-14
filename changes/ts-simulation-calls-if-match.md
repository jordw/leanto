---
section: Added
---
- Correctness: the TypeScript simulation proves `if`/`else if`, `match` (no default),
  `loop`, `continue`, `var_`/`declare`/`assign`, calls to proved functions and recursion
  (`sim_call`), and about twenty more primitives: 196 Fixtures functions through link 3
  (87 before). `match` with a default is not proved (needs the scrutinee's type).
