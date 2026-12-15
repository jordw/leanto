---
section: Added
---
- TypeScript link 3 covers 330 of 1568 Fixtures functions with no hypothesis about the host
  (196 before): 30 primitives (string, char, list, array, `panic_unless`) are written as `opq`
  nodes of the syntax tree, each with an executable host model (`Correctness/Target/TS/Host.lean`)
  proved to represent the IR primitive (`Correctness/Target/TS/Opq.lean`) and run against node by
  the conformance test; `char_eq` and the `Char` and `Unit` literals joined the fragment.
  Generated TypeScript is unchanged.
