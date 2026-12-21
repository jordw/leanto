import tests.fixtures.machine.MachineHumanTrace

/-!
# Human-readable traces: Lean's own answers for `tests/machine/human-trace.sh`

Each `#eval` below is the machine check run by Lean itself
(`Machine.check`, the same search and re-checks `leanto check` runs)
printed raw, together with the check's outcome fields and, for `quota`,
its JSON trace on its own (the line the check's text must carry
unchanged). The long-trace case prints `Machine.humanStepsText` of a
40-step trace built here, so the elision of its middle is Lean's output,
not a typed expectation.
-/

#eval do
  let quota := Fixtures.MachineHumanTrace.quota.check "Fixtures.MachineHumanTrace.quota"
  IO.println "== quota =="
  IO.print quota.text
  IO.println "== quota-json =="
  IO.println (Fixtures.MachineHumanTrace.quota.traceText "Fixtures.MachineHumanTrace.quota"
    Fixtures.MachineHumanTrace.quota.bfs 6)
  IO.println "== stuck =="
  IO.print (Fixtures.MachineHumanTrace.stuckBranch.check "Fixtures.MachineHumanTrace.stuckBranch").text
  IO.println "== pingpong =="
  IO.print (Fixtures.MachineHumanTrace.pingPong.check "Fixtures.MachineHumanTrace.pingPong").text
  IO.println "== long =="
  IO.println (Leanto.Machine.humanStepsText
    (σ := Nat) (ι := Nat)
    ((List.range 40).map fun k =>
      ({ state := k, input := if k == 0 then none else some k } :
        Leanto.Machine.TraceEntry Nat Nat))
    none (some "invariant violated"))
