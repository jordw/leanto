---
section: Added
---
- A second compiler, `leanto-small gen <Module> --to ts|rb|py|go|java|rs --out
  <dir>`, beside `leanto gen`, which is unchanged. It accepts a small set of
  operations (Leanto/Small/Core.lean) and writes a module only when every
  exported function has a proof, checked by Lean's kernel, that the code
  returns what the Lean returns. What the proofs assume is listed in
  docs/findings.md (2026-12-17). Code outside the set is refused with a
  location; `for` loops, recursive types of your own and floats are. Maps and sets
  are `Leanto.Map` and `Leanto.Set`, in key order.
- It writes `encodeT` and `decodeT` for the types of the exported functions,
  from and to JSON text, proved like the rest, and for an `@[leanto]` workflow
  `w` the functions `wStart`, `wNext` and `wTrace`, whose trace `leanto
  replay` reads.
