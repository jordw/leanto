import Leanto.Backend.Go.GoText
import Leanto.Frontend.TwinRun
import Examples.Cart
/-!
# The theorem of a Go file is about the files in rt/ as they are

As RealRb.lean.
-/
open Lean Meta Elab Command Leanto.Frontend Leanto.Backend.Go

elab "#real_go " id:ident : command => liftTermElabM <| withoutModifyingEnv do
  let root ← realizeGlobalConstNoOverloadWithInfo id.raw
  let base := root ++ `goFile
  let (st, all) ← HostTwin.translateWith base [root] true
  let (text, pub) ← moduleText st [root] "shop"
  proveAll base st false
  let (thms, bad) ← proveText text (Leanto.Backend.TypeScript.cfgOf st) base st all [root] (pub.map fun (f, n, _) => (f, n))
  unless bad.isEmpty && !thms.isEmpty do throwError "not covered: {bad}"
  for t in thms do
    let used := (← getConstInfo t).type.getUsedConstants
    unless used.contains ``Real.real && !used.contains ``Model.model do throwError "{t} takes the model's word for the files in rt/"

#real_go Examples.Cart.subtotal
#real_go Examples.Cart.tierPct
-- a function of the runtime that leanto didn't read would have no value here
example : ("NatOf" :: Real.table.map (·.1)).all (fun f => (Rt.rt.find? (·.name == f)).isSome) = true := by decide +kernel
