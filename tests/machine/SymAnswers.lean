import tests.fixtures.machine.MachineSym

/-!
# Symmetry reduction: Lean's own answers for `tests/machine/symmetry.sh`

Each `#eval` is `Machine.check` run by Lean itself and printed raw. The
script compares `leanto check`'s stdout with each section, and checks the
state counts and verdicts Lean prints below (reduced against the same
machine without `canon`). Nothing is typed in the script.
-/

open Fixtures.MachineSym in
#eval do
  let good := symGood.check "Fixtures.MachineSym.symGood"
  let goodP := symGoodPlain.check "Fixtures.MachineSym.symGoodPlain"
  let bug := symBuggy.check "Fixtures.MachineSym.symBuggy"
  let bugP := symBuggyPlain.check "Fixtures.MachineSym.symBuggyPlain"
  IO.println "== good =="
  IO.print good.text
  IO.println "== buggy =="
  IO.print bug.text
  IO.println "== wrong =="
  IO.print (symWrong.check "Fixtures.MachineSym.symWrong").text
  IO.println "== live =="
  IO.print (symLive.check "Fixtures.MachineSym.symLive").text
  IO.println "== counts =="
  IO.println s!"good reduced={good.states} plain={goodP.states} ok={good.ok} plainOk={goodP.ok}"
  IO.println s!"buggy ok={bug.ok} plainOk={bugP.ok}"
  IO.println s!"shorter-or-equal={decide (good.states < goodP.states)}"
