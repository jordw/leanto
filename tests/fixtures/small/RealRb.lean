import Leanto.Backend.Ruby.RbText
import Leanto.Frontend.TwinRun
import Examples.Cart
/-!
# The theorem of a Ruby file is about rt.rb as it is

Not about what the model says of rt.rb's functions: of an exported function, and of one that the host calls through its checks.
-/
open Lean Meta Elab Command Leanto.Frontend Leanto.Backend.Ruby

elab "#real_rb " id:ident : command => liftTermElabM <| withoutModifyingEnv do
  let root ← realizeGlobalConstNoOverloadWithInfo id.raw
  let base := root ++ `rbFile
  let (st, all) ← HostTwin.translateWith base [root] true
  let (file, pub) ← moduleText st [root] ["Shop", "Api"]
  proveAll base st false
  let (thms, bad) ← proveFile file (Leanto.Backend.cfgOf st) base st all [root] (pub.map fun (f, n) => (f.name, n))
  unless bad.isEmpty && !thms.isEmpty do throwError "not covered: {bad}"
  for t in thms do
    let used := (← getConstInfo t).type.getUsedConstants
    unless used.contains ``Real.realDy && !used.contains ``Model.rbDy do throwError "{t} takes the model's word for rt.rb"

#real_rb Examples.Cart.subtotal
#real_rb Examples.Cart.tierPct
-- a function of rt.rb that nothing is proved of would have no value here
-- (but for the one that remembers the nodes of a map that it has checked: `ofModel`)
example : (Model.builtins.filter fun f => f.startsWith "Rt." && (Rt.own f).isNone) = ["Rt.map_of"] := by decide +kernel
example : Model.builtins.filter Real.ofModel = ["Rt.map_of"] := by decide +kernel
