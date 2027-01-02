import Leanto.Backend.Java.JavaText
import Leanto.Frontend.TwinRun
import Examples.Cart
import Examples.Money
import Examples.Paxos
import Examples.Validators
import tests.fixtures.small.Fixtures.CallbacksOrder
import tests.fixtures.small.Fixtures.OptionalFields
import tests.fixtures.small.MutateJava
/-!
# The check of generated Java refuses Java that does something else

Each method with one thing in it changed, in every way of `javaMutants`: `fnAgrees`, which the proofs of a file rest on, has to refuse all of
them.
-/
open Lean Meta Elab Command Leanto.Frontend Leanto.Core Leanto.Verification Leanto.Verification.ToJS Leanto.Backend Leanto.Backend.Java Leanto.Backend.Tree

elab "#mutants_java " ids:ident+ : command => liftTermElabM do
  let roots ← ids.toList.mapM fun i => realizeGlobalConstNoOverloadWithInfo i.raw
  let (st, _) ← HostTwin.translateWith (roots.head! ++ `javaMutants) roots true
  let cfg := Leanto.Backend.cfgOf st
  let some js := toJS cfg (st.fns.toList.map fun f => (f.name, f.params, f.code)) | throwError "no Java"
  let (file, pub) ← moduleText st roots "M"
  let some w ← worldOf st roots "M" | throwError "no functions"
  let found := lookAt "gen.M" file cfg st w js (pub.map fun (f, n, _) => (f, n))
  unless found.not.isEmpty do throwError "refused as it was written: {found.not}\n{file.text}"
  let parts := File.partsOf file
  let E := File.envOf ⟨"", parts⟩ []
  let w := found.world
  let types := .of w.types; let sigs := .of w.sigs; let words := .of found.words
  let W := Dyn.Tree.world found.spelling words types (.of w.fns) sigs
  let bad := Tree.badArg W (·.inside) true
  -- a method alone, for its file
  let ok (m : Ast.Method) : Bool := match File.method E m with
    | .ok h =>
      let all := h :: found.own.filter (·.name != h.name)
      let own : Table Nat := .of (all.zipIdx.map fun (g, i) => (g.name, i))
      let shown := File.shown m
      match found.calls.find? (·.1 == h.name), w.fns.find? (·.2 == h.name), js.lookup ((w.fns.find? (·.2 == h.name)).map (·.1) |>.getD "") with
      | some (p, n, ts), _, _ => shown && Dyn.Tree.isWrapper bad (Tree.taken all found.classes) all p n ts
      | _, some (f, g), some fn => match found.units with
        | u :: _ => (shown || !(pub.any (·.2.1 == g))) && Dyn.Tree.fnAgrees Tree.wr Tree.how bad (Dyn.Tree.unit found.spelling words types sigs) all { u with own } f fn g
        | [] => false
      | _, _, _ => false
    | .error _ => false
  let refused ← IO.mkRef 0
  let kept ← IO.mkRef ([] : List String)
  for m in parts.fns do
    unless ok m do throwError "refused as it was written: {"\n".intercalate m.lines}"
    for (what, n) in Small.javaMutants m do
      -- (that a check of an argument is there, and the right one, is not said: no theorem is about what it refuses)
      if ok n then (unless Small.javaBare n.body == Small.javaBare m.body do kept.modify (s!"{m.name}: {what}" :: ·)) else refused.modify (· + 1)
  if (← refused.get) < 10 * ids.size then throwError "only {← refused.get} refused"
  logInfo ("\n".intercalate (s!"accepted:" :: (← kept.get).reverse))

/-- info: accepted: -/
#guard_msgs in
#mutants_java Examples.Cart.subtotal Examples.Cart.tierPct
/-- info: accepted: -/
#guard_msgs in
#mutants_java Examples.Money.format Examples.Money.parse Examples.Money.convertCents Examples.Money.splitCharge
/-- info: accepted: -/
#guard_msgs in
#mutants_java Examples.Paxos.step Examples.Paxos.simulate Examples.Paxos.Cluster.agrees
/-- info: accepted: -/
#guard_msgs in
#mutants_java Examples.Validators.ibanValid Examples.Validators.luhnValid Examples.Validators.parseInt64 Examples.Validators.frameValid
/-- info: accepted: -/
#guard_msgs in
#mutants_java Small.Fixtures.CallbacksOrder.andOrder Small.Fixtures.CallbacksOrder.argOrder Small.Fixtures.CallbacksOrder.letOrder
/-- info: accepted: -/
#guard_msgs in
#mutants_java Small.Fixtures.OptionalFields.text
