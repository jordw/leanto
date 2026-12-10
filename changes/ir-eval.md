---
section: Added
---
- A Core IR evaluator, `Leanto.IR.Eval` (`Leanto/IR/Value.lean`,
  `Leanto/IR/Eval.lean`, `Leanto/IR/EvalPrim.lean`): the IR's expressions and
  statements, with each primitive's meaning taken from the Lean function it
  stands for (`Leanto/Lower/Prims.lean`), and refusals by name for what it
  cannot evaluate faithfully. The lane `ir` runs the replayed cases through it
  and compares with Lean's results (proposals/ir-eval.md).
