---
section: Fixed
---
- The Core IR evaluator (`leanto-ir-eval`, lane `ir`) now also runs
  `tests/vectors/cases.json` (the named `Fixtures.Cases.run` cases), not
  only `replay.json`. Lane `ir` passes `--arg-limit=1000`, skipping the
  `deep.*`/`rec.*` depth cases over that argument (minutes interpreted);
  the same command without the flag runs them.
- The evaluator reports a primitive called with the wrong number of
  arguments as a failure (`failed`), distinct from `refused` (no faithful
  meaning), so the `ir` lane fails on a lowering that emits an op at the
  wrong arity.
- The evaluator no longer stores a `UInt8` map key given as a numeral
  literal as a plain `Nat`: `HashMap UInt8 Nat` held two entries for `5`.
  Map keys are normalized to the kind stored keys (or the incoming key)
  already have.
- `tests/prims/primnames.py` reads `Prim` constructors with `--` and
  `/- … -/` comments stripped, so a constructor line with a trailing
  comment is no longer invisible to `tests/prims/check.py` and
  `tests/perf/check_costs.py`.
