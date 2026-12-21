import Machines.SymInputs.Machine

/-! Lean's own answers for `tests/machine/trust/syminputs.sh`. -/

open Machines.SymInputs.Machine in
#eval do
  IO.println "== swapped =="
  IO.print (swapped.check "Machines.SymInputs.Machine.swapped").text
  IO.println "== swappedPlain =="
  IO.print (swappedPlain.check "Machines.SymInputs.Machine.swappedPlain").text
  IO.println "== closed =="
  IO.print (closed.check "Machines.SymInputs.Machine.closed").text
  IO.println "== closedPlain =="
  IO.print (closedPlain.check "Machines.SymInputs.Machine.closedPlain").text
