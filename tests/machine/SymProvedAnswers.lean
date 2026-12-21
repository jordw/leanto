import tests.fixtures.machine.MachineSymProved

/-!
# Proved symmetry: Lean's own answers for `tests/machine/symproved.sh`

`Machine.check` on the proved machine, printed raw by Lean itself;
the script compares `leanto check`'s stdout with it.
-/

open Fixtures.MachineSymProved in
#eval do
  let o := symGoodProved.check "Fixtures.MachineSymProved.symGoodProved" (proofChecked := true)
  IO.println "== proved =="
  IO.print o.text
  IO.println s!"ok={o.ok} states={o.states}"
