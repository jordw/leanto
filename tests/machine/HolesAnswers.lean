import tests.fixtures.machine.MachineNsGood
import tests.fixtures.machine.MachineNsBad

/-!
# Lean's own answers for `tests/machine/holes.sh`

The machine check run by Lean itself for the two machines declared under
a namespace that does not extend their module's name; the script compares
the CLI's stdout with these sections, nothing typed by hand.
-/

#eval do
  IO.println "== nsgood =="
  IO.println (NsGood.machine.check "NsGood.machine").text
  IO.println "== nsbad =="
  IO.println (NsBad.machine.check "NsBad.machine").text
