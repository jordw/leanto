import Leanto.Backend.Java.JavaText
import Leanto.Frontend.TwinRun
import Examples.Cart
/-!
# The theorem of a Java file is about Rt.java as it is

As RealRb.lean.
-/
open Lean Meta Elab Command Leanto.Frontend Leanto.Backend.Java

elab "#real_java " id:ident : command => liftTermElabM <| withoutModifyingEnv do
  let root ← realizeGlobalConstNoOverloadWithInfo id.raw
  let base := root ++ `javaFile
  let (st, all) ← HostTwin.translateWith base [root] true
  let (text, pub) ← moduleText st [root] "Api" (package := "shop")
  proveAll base st false
  let (thms, bad) ← proveText text (Leanto.Backend.TypeScript.cfgOf st) base st all [root] (pub.map fun (f, n, _) => (f, n)) (at_ := "shop.Api")
  unless bad.isEmpty && !thms.isEmpty do throwError "not covered: {bad}"
  for t in thms do
    let used := (← getConstInfo t).type.getUsedConstants
    unless used.contains ``Real.realDy && !used.contains ``Model.javaDy do throwError "{t} takes the model's word for Rt.java"

#real_java Examples.Cart.subtotal
#real_java Examples.Cart.tierPct
-- a function of Rt.java that nothing is proved of would have no value here
example : (Model.builtins.filter (·.startsWith "Rt.")).all (fun f => (Rt.own f).isSome) = true := by decide +kernel
