---
section: Fixed
---
- The Core IR evaluator, which the `ir` lane replays Lean's results through
  (`tests/ir/Eval.lean`), evaluated `&&` and `||` strictly: a branch that
  `simpBool` had rewritten into `x || e` could fault where Lean does not.
  `e` is now evaluated only when Lean evaluates it, as the backends' `&&` and
  `||` already do (Fixtures/Replay/LazyBool.lean).
