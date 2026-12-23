import Leanto.Backend.Python.PyText
import Leanto.Frontend.TwinRun
import Examples.Cart
/-!
# The theorem of a Python file is about rt.py as it is

Not about what the model says of rt.py's functions: of an exported function, and of one that the host calls through its checks.
-/
open Lean Meta Elab Command Leanto.Frontend Leanto.Backend.Python

elab "#real_py " id:ident : command => liftTermElabM <| withoutModifyingEnv do
  let root ← realizeGlobalConstNoOverloadWithInfo id.raw
  let base := root ++ `pyFile
  let (st, all) ← HostTwin.translateWith base [root] true
  let (text, pub) ← moduleText st [root]
  proveAll base st false
  let (thms, bad) ← proveText text (Leanto.Backend.TypeScript.cfgOf st) base st all [root] (pub.map fun (f, n, _) => (f, n))
  unless bad.isEmpty && !thms.isEmpty do throwError "not covered: {bad}"
  for t in thms do
    let used := (← getConstInfo t).type.getUsedConstants
    unless used.contains ``Real.realDy && !used.contains ``Model.pyDy do throwError "{t} takes the model's word for rt.py"

#real_py Examples.Cart.subtotal
#real_py Examples.Cart.tierPct
-- a function of rt.py that nothing is proved of would have no value here
example : (Model.builtins.filter (·.startsWith "rt.")).all (fun f => (Rt.own f).isSome) = true := by decide +kernel
