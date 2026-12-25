import Leanto.Backend.Ruby.RbText
import Examples.Cart
import Examples.Money
import Examples.Paxos
import Examples.Validators
import tests.fixtures.small.Fixtures.CallbacksOrder
import tests.fixtures.small.Fixtures.OptionalFields
import tests.fixtures.small.Mutate
/-!
# The check of generated Ruby refuses Ruby that does something else

Each function's text with one word of its body changed, in every way of `mutants`: `fnAgrees`, which the proofs of a file rest
on, has to refuse all of them.
-/
open Lean Meta Elab Command Leanto.Core Leanto.Verification Leanto.Verification.ToJS Leanto.Backend Leanto.Backend.Ruby Leanto.Backend.Tree

elab "#mutants_rb " ids:ident+ : command => liftTermElabM do
  let roots ← ids.toList.mapM fun i => realizeGlobalConstNoOverloadWithInfo i.raw
  let (st, _) ← Leanto.Frontend.HostTwin.translateWith (roots.head! ++ `mutantsRb) roots true
  let cfg := Leanto.Backend.TypeScript.cfgOf st
  let some js := toJS cfg (st.fns.toList.map fun f => (f.name, f.params, f.code)) | throwError "no Ruby"
  let refused ← IO.mkRef 0
  let kept ← IO.mkRef ([] : List String)
  discard <| moduleTexts st roots "M" (look := fun w name f text => do
    let some g := w.fns.lookup name | throwError "{name}: no name"
    let some (ts, _) := w.sigs.lookup name | throwError "{name}: no type"
    let w := { w with types := Dyn.Tree.optional w.types, variant := fun k => "::" ++ constant k }
    let sp := Text.spelling w js id
    let words := .of ((w.types.flatMap fun (_, d) => d.ctors.map fun (k, _) => (k, snake k)))
    let types := .of w.types; let sigs := .of w.sigs
    let u : Unit' := { own := .of [(g, 0)], fns := .of w.fns, used := usedIn w [], no := .of ((Tree.taken [] []).map (·, ())) }
    let u := { u with vars := .of [(name, localsOf w.types (Dyn.Tree.unit sp words types sigs u name) u.used f ts)] }
    let bad := Tree.badArg (Dyn.Tree.world sp words types u.fns sigs)
    let ok (text : String) : Bool := match Read.readFn text with
      | .ok h => Dyn.Tree.fnAgrees Tree.wr Tree.how bad (Dyn.Tree.unit sp words types sigs) [h] u name f g
      | .error _ => false
    unless ok text do throwError "{name}: refused as it was written\n{text}"
    let ps := pieces #[] text.toList
    for (i, what, m) in mutants "ruby" ps do
      let new := String.join m.toList
      if ok new then
        let near := (m.toList.drop (i - 8)).take 17 |>.map fun s => if s == "\n" then "¶" else s
        kept.modify ((s!"{name}: {what}: {String.join near}").trimAsciiEnd.toString :: ·)
      else refused.modify (· + 1))
  if (← refused.get) < 10 * ids.size then throwError "only {← refused.get} refused"
  logInfo ("\n".intercalate (s!"accepted:" :: (← kept.get).reverse))

/-- info: accepted: -/
#guard_msgs in
#mutants_rb Examples.Cart.subtotal Examples.Cart.tierPct
/-- info: accepted: -/
#guard_msgs in
#mutants_rb Examples.Money.format Examples.Money.parse Examples.Money.convertCents Examples.Money.splitCharge
/-- info: accepted: -/
#guard_msgs in
#mutants_rb Examples.Paxos.step Examples.Paxos.simulate Examples.Paxos.Cluster.agrees
/-- info: accepted: -/
#guard_msgs in
#mutants_rb Examples.Validators.ibanValid Examples.Validators.luhnValid Examples.Validators.parseInt64 Examples.Validators.frameValid
/-- info: accepted: -/
#guard_msgs in
#mutants_rb Small.Fixtures.CallbacksOrder.andOrder Small.Fixtures.CallbacksOrder.argOrder Small.Fixtures.CallbacksOrder.letOrder
/-- info: accepted: -/
#guard_msgs in
#mutants_rb Small.Fixtures.OptionalFields.text
