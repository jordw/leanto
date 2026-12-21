import tests.fixtures.machine.MachineCounter
import tests.fixtures.machine.MachineBuggy

/-!
# Machines: Lean's own answers for `tests/machine/run.sh`

Each `#eval` below is the machine check run by Lean itself
(`Machine.check`, the same search and certificate re-checks
`leanto check` runs) and printed raw. The script compares the CLI's
stdout for each fixture with the section below it: states,
transitions and the counterexample trace are Lean's output, never
typed into the test.
-/

#eval do
  IO.println "== counter =="
  IO.println (Fixtures.MachineCounter.counter.check "Fixtures.MachineCounter.counter").text
  IO.println "== buggy =="
  IO.println (Fixtures.MachineBuggy.buggy.check "Fixtures.MachineBuggy.buggy").text
