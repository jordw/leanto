import Fixtures.ReviewConstantCanon
import Fixtures.ReviewLossyBeq

/-! Lean's own answers for `tests/machine/review.sh`: the verdict of each
faithful twin (`ok=true`/`false`). -/

#eval do
  IO.println s!"constCanon truth ok={(Fixtures.MachineSym.symBuggyPlain.check "t").ok}"
  IO.println s!"lossy truth ok={(Fixtures.ReviewLossyBeq.lossyTruth.check "t").ok}"
