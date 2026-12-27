import Leanto.Backend.Go.GoText
import Examples.Cart
import Examples.Money
import Examples.Paxos
import Examples.Validators
import tests.fixtures.small.Fixtures.CallbacksOrder
import tests.fixtures.small.Fixtures.OptionalFields
import tests.fixtures.small.Mutate
/-!
# The check of generated Go refuses Go that does something else

Each function's text with one word of its body changed, in every way of `mutants`: `Tree.fnAgrees`, which the proofs of a file rest
on, has to refuse all of them.
-/
open Lean Meta Elab Command Leanto.Core Leanto.Verification Leanto.Verification.ToJS Leanto.Backend Leanto.Backend.Go Leanto.Backend.Tree

elab "#mutants_go " ids:ident+ : command => liftTermElabM do
  let roots ← ids.toList.mapM fun i => realizeGlobalConstNoOverloadWithInfo i.raw
  let (st, _) ← Leanto.Frontend.HostTwin.translateWith (roots.head! ++ `mutantsGo) roots false
  let some js := toJS (Go.cfgOf st) (st.fns.toList.map fun f => (f.name, f.params, f.code)) | throwError "no Go"
  let refused ← IO.mkRef 0
  let kept ← IO.mkRef ([] : List String)
  discard <| moduleText st roots "m" (look := fun w name f text => do
    let some g := w.fns.lookup name | throwError "{name}: no name"
    let some (ts, _) := w.sigs.lookup name | throwError "{name}: no type"
    let u : Unit' := { own := .of [(g, 0)], fns := .of w.fns, used := w.used, vars := .of [(name, localsOf w.used f ts)] }
    let sp := spellingOf w js [u]
    let u := { u with no := .of ((Tree.world sp (.of w.types) u.fns (.of w.sigs)).reserved.eraseDups.map (·, ())) }
    let ok (text : String) : Bool := match Read.readFn text with
      | .ok h => Tree.fnAgrees (Tree.unit sp (.of w.types) (.of w.sigs)) [h] u name f g
      | .error _ => false
    unless ok text do throwError "{name}: refused as it was written\n{text}"
    let ps := pieces #[] text.toList
    for (i, what, m) in mutants "go" ps do
      let new := String.join m.toList
      if ok new then
        let near := (m.toList.drop (i - 8)).take 17 |>.map fun s => if s == "\n" then "¶" else s
        kept.modify ((s!"{name}: {what}: {String.join near}").trimAsciiEnd.toString :: ·)
      else refused.modify (· + 1))
  if (← refused.get) < 10 * ids.size then throwError "only {← refused.get} refused"
  logInfo ("\n".intercalate (s!"accepted:" :: (← kept.get).reverse))

/-- info: accepted: -/
#guard_msgs in
#mutants_go Examples.Cart.subtotal Examples.Cart.tierPct
/-- info: accepted: -/
#guard_msgs in
#mutants_go Examples.Money.format Examples.Money.parse Examples.Money.convertCents Examples.Money.splitCharge
/-- info: accepted: -/
#guard_msgs in
#mutants_go Examples.Paxos.step Examples.Paxos.simulate Examples.Paxos.Cluster.agrees
/-- info: accepted: -/
#guard_msgs in
#mutants_go Examples.Validators.ibanValid Examples.Validators.luhnValid Examples.Validators.parseInt64 Examples.Validators.frameValid
/-- info: accepted: -/
#guard_msgs in
#mutants_go Small.Fixtures.CallbacksOrder.andOrder Small.Fixtures.CallbacksOrder.argOrder Small.Fixtures.CallbacksOrder.letOrder
/-- info: accepted: -/
#guard_msgs in
#mutants_go Small.Fixtures.OptionalFields.text
