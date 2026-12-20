import Counter.Machine
import Machines.Combined.Machine
import VacuousCase.Machine
import WrongCase.Machine

/-!
# The machines convention: Lean's own answers for
`tests/machine/machines-cmd.sh`

Each `#eval` runs the same machine check `leanto machines check` runs
and prints the outcome text plus a verdict line
(`ok=… inconclusive=… kind=… prop=… symmetry=…`). The script compares
the CLI's output and exit codes against these, never hand-typed values.
-/

def verdict (label : String) (o : Leanto.Machine.Outcome) : IO Unit := do
  IO.println s!"== {label} =="
  IO.print o.text
  IO.println s!"verdict {label} ok={o.ok} inconclusive={o.inconclusive} kind={o.failureKind} prop={o.failureProp} symmetry={o.symmetry}"

#eval do
  verdict "counter" (Counter.counter.check "Counter.counter")
  verdict "deployWait" (Counter.deployWait.check "Counter.deployWait")
  verdict "deployWaitBroken" (Counter.deployWaitBroken.check "Counter.deployWaitBroken")
  verdict "counterExtended" (Counter.counterExtended.check "Counter.counterExtended")
  verdict "sweep" (Machines.Combined.sweep.check "Machines.Combined.sweep")
  verdict "toggleSym" (Machines.Combined.toggleSym.check "Machines.Combined.toggleSym")
  verdict "vacuous" (VacuousCase.vacuousMachine.check "VacuousCase.vacuousMachine")
  verdict "wrongMutant" (WrongCase.wrongMutant.check "WrongCase.wrongMutant")
