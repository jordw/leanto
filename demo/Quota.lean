import tests.fixtures.machine.MachineHumanTrace

open Fixtures.MachineHumanTrace

/-- Same requests and invariant as the broken fixture. Refuse a request
whose next state would exceed the quota. -/
def guardedStep (s : Nat) (input : Add2) : Option Nat := do
  let next ← quotaStep s input
  if next ≤ 5 then some next else none

def guarded : Leanto.Machine Nat Add2 := { quota with step := guardedStep }

-- Replay the checker's shortest failure against both implementations.
#eval show IO Unit from do
  let bad := quota.check "quota"
  let good := guarded.check "guarded"
  unless bad.failureProp == "withinQuota" && good.ok do
    throw <| IO.userError (bad.text ++ good.text)
  let some (_, final) := quota.bfs.failure | throw <| IO.userError "missing counterexample"
  let (inputs, _) := quota.pathTo quota.bfs final
  let mut used := guarded.init
  let mut replay := #[used]
  for input in inputs do
    used := (guarded.step used input).getD used
    replay := replay.push used
  IO.println (quota.traceText "quota" quota.bfs final)
  IO.println (Lean.toJson replay).compress
  IO.println (Lean.toJson good.text).compress
