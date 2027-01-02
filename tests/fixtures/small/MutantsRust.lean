import Leanto.Backend.Rust.RustText
import Examples.Cart
import Examples.Money
import Examples.Paxos
import Examples.Validators
import tests.fixtures.small.Fixtures.CallbacksOrder
import tests.fixtures.small.MutateRust
/-!
# The check of generated Rust refuses Rust that does something else

Each function with one thing in its tree changed, in every way of `rustMutants`: `Tree.fnAgrees`, which the proofs of a file rest
on, has to refuse all of them, but for one that does the same.
-/
open Lean Meta Elab Command Leanto.Core Leanto.Verification Leanto.Verification.ToJS Leanto.Backend.Rust

elab "#mutants " ids:ident+ : command => liftTermElabM do
  let roots ← ids.toList.mapM fun i => realizeGlobalConstNoOverloadWithInfo i.raw
  let (st, _) ← Leanto.Frontend.HostTwin.translateWith (roots.head! ++ `mutantsRust) roots true
  let some js := ToJS.toJS (cfgOf st) (st.fns.toList.map fun f => (f.name, f.params, f.code)) | throwError "no Rust"
  let refused ← IO.mkRef 0
  let kept ← IO.mkRef ([] : List String)
  discard <| moduleText st roots fun w name fn f => do
    let cx := Tree.unit (Leanto.Backend.Text.spelling w js safe ["value"]) (.of w.types) (.of w.sigs)
    let some g := w.fns.lookup name | throwError "{name}: no name"
    let u : Leanto.Backend.Tree.Unit' := { own := .of [(g, 0)], fns := .of w.fns, used := Code.keywords ++ w.fns.map (·.2) }
    let ok (h : Code.Fn) := Tree.fnAgrees cx [h] u name fn g
    unless ok f.fn do throwError "{name}: refused as it was written"
    for (what, h) in Small.rustMutants f.fn do
      if ok h then kept.modify (s!"{name}: {what}" :: ·) else refused.modify (· + 1)
  if (← refused.get) < 10 * ids.size then throwError "only {← refused.get} refused"
  logInfo ("\n".intercalate ("accepted:" :: (← kept.get).reverse))

/-- info: accepted: -/
#guard_msgs in
#mutants Examples.Cart.subtotal Examples.Cart.tierPct
/-- info: accepted: -/
#guard_msgs in
#mutants Examples.Money.format Examples.Money.parse Examples.Money.convertCents Examples.Money.splitCharge
-- (`f(&x, x.clone())`, the other way round: the values are the same, and the types are rustc's to check)
/--
info: accepted:
Cluster_init: argument 0 after the next
Cluster_agrees: argument 0 after the next
-/
#guard_msgs in
#mutants Examples.Paxos.step Examples.Paxos.simulate Examples.Paxos.Cluster.agrees
/-- info: accepted: -/
#guard_msgs in
#mutants Examples.Validators.ibanValid Examples.Validators.luhnValid Examples.Validators.parseInt64 Examples.Validators.frameValid
/-- info: accepted: -/
#guard_msgs in
#mutants Small.Fixtures.CallbacksOrder.andOrder Small.Fixtures.CallbacksOrder.argOrder Small.Fixtures.CallbacksOrder.letOrder
