import tests.fixtures.machine.ReviewConstantCanon

/-! Lean's own answer for `tests/machine/review.sh`: the verdict of the
faithful twin (the same machine without `canon`), `ok=true`/`false`. -/

#eval IO.println s!"constCanon truth ok={(Fixtures.MachineSym.symBuggyPlain.check "t").ok}"
