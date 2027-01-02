import Leanto.Backend.Python.PyText
import Examples.Cart
import Examples.Money
import Examples.Paxos
import Examples.Validators
import tests.fixtures.small.Fixtures.CallbacksOrder
import tests.fixtures.small.Fixtures.OptionalFields
import tests.fixtures.small.MutateTree
/-!
# The check of generated Python refuses Python that does something else

Each function's tree with one thing in it changed, in every way of `Fun.mutants`: `fnAgrees`, which the proofs of a file rest
on, has to refuse all of them.
-/
open Lean Meta Elab Command Leanto.Core Leanto.Verification Leanto.Verification.ToJS Leanto.Backend Leanto.Backend.Python Leanto.Backend.Tree

elab "#mutants_py " ids:ident+ : command => liftTermElabM do
  let roots ← ids.toList.mapM fun i => realizeGlobalConstNoOverloadWithInfo i.raw
  let (st, _) ← Leanto.Frontend.HostTwin.translateWith (roots.head! ++ `mutantsPy) roots true
  let cfg := Leanto.Backend.cfgOf st
  let some js := toJS cfg (st.fns.toList.map fun f => (f.name, f.params, f.code)) | throwError "no Python"
  let refused ← IO.mkRef 0
  let kept ← IO.mkRef ([] : List String)
  discard <| moduleText st roots (look := fun w name f item => do
    let some h := ({ items := [item] } : PyFile).functions.head? | throwError "{name}: no function"
    let some g := w.fns.lookup name | throwError "{name}: no name"
    let some (ts, _) := w.sigs.lookup name | throwError "{name}: no type"
    let w := { w with types := Dyn.Tree.optional w.types, variant := Ruby.constant }
    let sp := Text.spelling w js id
    let types := .of w.types; let sigs := .of w.sigs
    let u : Unit' := { own := .of [(g, 0)], fns := .of w.fns, used := usedIn w [], no := .of ((Tree.taken [] []).map (·, ())) }
    let u := { u with vars := .of [(name, localsOf w.types (Dyn.Tree.unit sp (.of []) types sigs u name) u.used f ts)] }
    let bad := Tree.badArg (Dyn.Tree.world sp (.of []) types u.fns sigs)
    let ok (h : Check.Code.Fun) : Bool := Dyn.Tree.fnAgrees Tree.wr Tree.how bad (Dyn.Tree.unit sp (.of []) types sigs) [h] u name f g
    let text (h : Check.Code.Fun) : String := "\n".intercalate (h.params.map (·.1) ++ h.body.flatMap S.lines)
    unless ok h do throwError "{name}: refused as it was written\n{text h}"
    -- (two equal arguments, one for the other, are the same program)
    for (what, m) in (Small.Fun.mutants h).filter fun (_, m) => text m != text h do
      if ok m then kept.modify (s!"{name}: {what}" :: ·) else refused.modify (· + 1))
  if (← refused.get) < 10 * ids.size then throwError "only {← refused.get} refused"
  logInfo ("\n".intercalate (s!"accepted:" :: (← kept.get).reverse))

/-- info: accepted: -/
#guard_msgs in
#mutants_py Examples.Cart.subtotal Examples.Cart.tierPct
/-- info: accepted: -/
#guard_msgs in
#mutants_py Examples.Money.format Examples.Money.parse Examples.Money.convertCents Examples.Money.splitCharge
/-- info: accepted: -/
#guard_msgs in
#mutants_py Examples.Paxos.step Examples.Paxos.simulate Examples.Paxos.Cluster.agrees
/-- info: accepted: -/
#guard_msgs in
#mutants_py Examples.Validators.ibanValid Examples.Validators.luhnValid Examples.Validators.parseInt64 Examples.Validators.frameValid
/-- info: accepted: -/
#guard_msgs in
#mutants_py Small.Fixtures.CallbacksOrder.andOrder Small.Fixtures.CallbacksOrder.argOrder Small.Fixtures.CallbacksOrder.letOrder
/-- info: accepted: -/
#guard_msgs in
#mutants_py Small.Fixtures.OptionalFields.text
