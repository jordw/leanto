import tests.fixtures.machine.MachineMixedBound
import tests.fixtures.machine.MachineBoundThenBug

/-!
# Liveness at the bound, the mixed-SCC and two-property cases: Lean's
own answers for `tests/machine/boundmore.sh`

Each `#eval` is `Machine.check` run by Lean itself and printed raw; the
script compares `leanto check`'s stdout with the section below each
marker, and derives the expected exit code from the verdict Lean
itself reports below (inconclusive → 3, failure → 1, holding → 0).
Nothing is typed here.
-/

#eval do
  let mixed := Fixtures.MachineMixedBound.mixedBound.check "Fixtures.MachineMixedBound.mixedBound"
  let twice := Fixtures.MachineBoundThenBug.boundThenBug.check "Fixtures.MachineBoundThenBug.boundThenBug"
  IO.println "== mixed =="
  IO.print mixed.text
  IO.println "== twoprops =="
  IO.print twice.text
  IO.println "== verdicts =="
  IO.println s!"mixed ok={mixed.ok} inconclusive={mixed.inconclusive}"
  IO.println s!"twoprops ok={twice.ok} inconclusive={twice.inconclusive}"
