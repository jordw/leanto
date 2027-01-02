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
  let (file, pub) ← moduleText st [root]
  proveAll base st false
  let (thms, bad) ← proveFile file (Leanto.Backend.cfgOf st) base st all [root] (pub.map fun (f, n, _) => (f, n))
  unless bad.isEmpty && !thms.isEmpty do throwError "not covered: {bad}"
  for t in thms do
    let used := (← getConstInfo t).type.getUsedConstants
    unless used.contains ``Real.realDy && !used.contains ``Model.pyDy do throwError "{t} takes the model's word for rt.py"

#real_py Examples.Cart.subtotal
#real_py Examples.Cart.tierPct
-- a function of rt.py that nothing is proved of would have no value here
-- (but for the one that remembers the nodes of a map that it has checked: `ofModel`)
example : (Model.builtins.filter fun f => f.startsWith "rt." && (Rt.own f).isNone) = ["rt.bad_map"] := by decide +kernel
example : Model.builtins.filter Real.ofModel = ["rt.bad_map"] := by decide +kernel
