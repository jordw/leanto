import Leanto.Backend.Rust.RustText
import Leanto.Frontend.TwinRun
import Examples.Cart
/-!
# The theorem of a Rust file is about rt.rs and num.rs as they are

As RealRb.lean.
-/
open Lean Meta Elab Command Leanto.Frontend Leanto.Backend.Rust

elab "#real_rust " id:ident : command => liftTermElabM <| withoutModifyingEnv do
  let root ← realizeGlobalConstNoOverloadWithInfo id.raw
  let base := root ++ `rustFile
  let (st, all) ← HostTwin.translateWith base [root] true
  let (text, pub) ← moduleText st [root]
  proveAll base st false
  let (thms, bad) ← proveText text (cfgOf st) base st all [root] (pub.map fun (f, n, _) => (f, n))
  unless bad.isEmpty && !thms.isEmpty do throwError "not covered: {bad}"
  for t in thms do
    let used := (← getConstInfo t).type.getUsedConstants
    unless used.contains ``Real.real && !used.contains ``Model.model do throwError "{t} takes the model's word for rt.rs and num.rs"

#real_rust Examples.Cart.subtotal
#real_rust Examples.Cart.tierPct
-- a function of the runtime that leanto didn't read would have no value here
example : (Real.table.map (·.1) ++ ["From<Nat> for Int::from", "From<u64> for Nat::from", "From<i64> for Int::from", "From<Vec> for Array::from", "Nat::lit", "Int::lit", "List::new", "Map::new", "Array::new",
  "Deref for Array::deref", "Display for Nat::fmt"]).all (fun f => (Rt.rt.find? (·.name == f)).isSome) = true := by decide +kernel
