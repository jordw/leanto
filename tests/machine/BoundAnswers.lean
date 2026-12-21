import tests.fixtures.machine.MachineClamped
import tests.fixtures.machine.MachineClampedBug

/-!
# Liveness at the bound: Lean's own answers for `tests/machine/bound.sh`

Each `#eval` is `Machine.check` (the search, the certificates, the
liveness check) run by Lean itself and printed raw; the script compares
`leanto check`'s stdout with the section below each marker, and derives
the expected exit code from the verdict Lean itself reports below
(inconclusive → 3, failure → 1, holding → 0). Nothing is typed here.
-/

#eval do
  let clamped := Fixtures.MachineClamped.clampedCounter.check "Fixtures.MachineClamped.clampedCounter"
  let bug := Fixtures.MachineClampedBug.clampedBug.check "Fixtures.MachineClampedBug.clampedBug"
  IO.println "== clamped =="
  IO.print clamped.text
  IO.println "== bug =="
  IO.print bug.text
  IO.println "== verdicts =="
  IO.println s!"clamped ok={clamped.ok} inconclusive={clamped.inconclusive}"
  IO.println s!"bug ok={bug.ok} inconclusive={bug.inconclusive}"
