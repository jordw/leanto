---
section: Added
---
- Proved: for a non-tail recursion of one self call and one saved variable
  (`if c then return b else return op(pre ++ [f args] ++ post)`), the loop
  `unrecurse` builds returns what the original does, against the total IR
  evaluator (`unrecurse_lin`, `Correctness/Passes/UnrecurseLoop.lean`). The shape
  covers 2 of the 46 functions the pass rewrites in Fixtures. The proofs about the
  machine, the TS simulation and the Rust checker now follow the lazy `&&` / `||`
  (`Correctness/Eval/Strict.lean`).
