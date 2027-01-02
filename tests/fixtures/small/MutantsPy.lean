import Leanto.Backend.Python.PyText
import Examples.Cart
import Examples.Money
import Examples.Paxos
import Examples.Validators
import tests.fixtures.small.Fixtures.CallbacksOrder
import tests.fixtures.small.Fixtures.OptionalFields
import tests.fixtures.small.Mutate
/-!
# The check of generated Python refuses Python that does something else

Each function's text with one word of its body changed, in every way of `mutants`: `fnAgrees`, which the proofs of a file rest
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
    let text := "\n".intercalate item.lines
    let some g := w.fns.lookup name | throwError "{name}: no name"
    let some (ts, _) := w.sigs.lookup name | throwError "{name}: no type"
    let w := { w with types := Dyn.Tree.optional w.types, variant := Ruby.constant }
    let sp := Text.spelling w js id
    let types := .of w.types; let sigs := .of w.sigs
    let u : Unit' := { own := .of [(g, 0)], fns := .of w.fns, used := usedIn w [], no := .of ((Tree.taken [] []).map (·, ())) }
    let u := { u with vars := .of [(name, localsOf w.types (Dyn.Tree.unit sp (.of []) types sigs u name) u.used f ts)] }
    let bad := Tree.badArg (Dyn.Tree.world sp (.of []) types u.fns sigs)
    let ok (text : String) : Bool := match Read.readFn text with
      | .ok h => Dyn.Tree.fnAgrees Tree.wr Tree.how bad (Dyn.Tree.unit sp (.of []) types sigs) [h] u name f g
      | .error _ => false
    unless ok text do throwError "{name}: refused as it was written\n{text}"
    let ps := pieces #[] text.toList
    for (i, what, m) in mutants "python" ps do
      let new := String.join m.toList
      if ok new then
        let near := (m.toList.drop (i - 8)).take 17 |>.map fun s => if s == "\n" then "¶" else s
        kept.modify ((s!"{name}: {what}: {String.join near}").trimAsciiEnd.toString :: ·)
      else refused.modify (· + 1))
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
-- (the names of annotations without a value, which do nothing when the function runs: what is left is the same program)
/--
info: accepted:
text: v to s: : str¶    s: str¶
text: v2 to s2: : str¶    s2: str¶
text: v3 to s3: : str¶    s3: str¶
-/
#guard_msgs in
#mutants_py Small.Fixtures.OptionalFields.text
