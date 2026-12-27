import Leanto.Backend.Java.JavaText
import Leanto.Frontend.TwinRun
import Examples.Cart
import Examples.Money
import Examples.Paxos
import Examples.Validators
import tests.fixtures.small.Fixtures.CallbacksOrder
import tests.fixtures.small.Fixtures.OptionalFields
import tests.fixtures.small.Mutate
/-!
# The check of generated Java refuses Java that does something else

Each function's text with one word of its body changed, in every way of `mutants`: `fnAgrees`, which the proofs of a file rest
on, has to refuse all of them.
-/
open Lean Meta Elab Command Leanto.Frontend Leanto.Core Leanto.Verification Leanto.Verification.ToJS Leanto.Backend Leanto.Backend.Java Leanto.Backend.Tree

elab "#mutants_java " ids:ident+ : command => liftTermElabM do
  let roots ← ids.toList.mapM fun i => realizeGlobalConstNoOverloadWithInfo i.raw
  let (st, _) ← HostTwin.translateWith (roots.head! ++ `javaMutants) roots true
  let cfg := Leanto.Backend.TypeScript.cfgOf st
  let some js := toJS cfg (st.fns.toList.map fun f => (f.name, f.params, f.code)) | throwError "no Java"
  let (text, pub) ← moduleText st roots "M"
  let some w ← worldOf st roots "M" | throwError "no functions"
  let found := lookAt "gen.M" text cfg st w js (pub.map fun (f, n, _) => (f, n))
  unless found.not.isEmpty do throwError "refused as it was written: {found.not}\n{text}"
  let .ok parts := File.parse text | throwError "not read"
  let E := File.envOf ⟨"", parts⟩ []
  let w := found.world
  let types := .of w.types; let sigs := .of w.sigs; let words := .of found.words
  let W := Dyn.Tree.world found.spelling words types (.of w.fns) sigs
  let bad := Tree.badArg W (·.inside) true
  -- a method alone, for its file
  let ok (text : String) : Bool := match Read.file reservedTypes s!"package gen;\nimport java.math.BigInteger;\nimport leanto.Rt;\nimport java.util.List;\npublic final class M \{\n{text}\n}" with
    | .ok { fns := [m], .. } => match File.method E m with
      | .ok h =>
        let all := h :: found.own.filter (·.name != h.name)
        let own : Table Nat := .of (all.zipIdx.map fun (g, i) => (g.name, i))
        match found.calls.find? (·.1 == h.name), w.fns.find? (·.2 == h.name), js.lookup ((w.fns.find? (·.2 == h.name)).map (·.1) |>.getD "") with
        | some (p, n, ts), _, _ => m.shown && Dyn.Tree.isWrapper bad (Tree.taken all found.classes) all p n ts
        | _, some (f, g), some fn => match found.units with
          | u :: _ => (m.shown || !(pub.any (·.2.1 == g))) && Dyn.Tree.fnAgrees Tree.wr Tree.how bad (Dyn.Tree.unit found.spelling words types sigs) all { u with own } f fn g
          | [] => false
        | _, _, _ => false
      | .error _ => false
    | _ => false
  let refused ← IO.mkRef 0
  let kept ← IO.mkRef ([] : List String)
  -- the methods, each with what is before and after it
  let ls := text.splitOn "\n"
  let starts := (List.range ls.length).filter fun i => let l := ls[i]!; l.startsWith "  p" && (l.splitOn " static ").length > 1 && (l.splitOn " final ").length == 1
  for i in starts do
    let rest := ls.drop i
    let body := rest.takeWhile (· != "  }") ++ ["  }"]
    unless ok ("\n".intercalate body) do throwError "refused as it was written: {body}"
    let ps := pieces #[] ("\n".intercalate body).toList
    for (i, what, m) in mutants "java" ps do
      -- (what a refusal says is not looked at: `refused(…);`)
      if ((ps.toList.take i).reverse.takeWhile (· != ";")).contains "refused" then continue
      if ok (String.join m.toList) then
        let near := (m.toList.drop (i - 8)).take 17 |>.map fun s => if s == "\n" then "¶" else s
        kept.modify ((s!"{what}: {String.join near}").trimAsciiEnd.toString :: ·)
      else refused.modify (· + 1)
  if (← refused.get) < 10 * ids.size then throwError "only {← refused.get} refused"
  logInfo ("\n".intercalate (s!"accepted:" :: (← kept.get).reverse))

/-- info: accepted: -/
#guard_msgs in
#mutants_java Examples.Cart.subtotal Examples.Cart.tierPct
/-- info: accepted: -/
#guard_msgs in
#mutants_java Examples.Money.format Examples.Money.parse Examples.Money.convertCents Examples.Money.splitCharge
-- (names that nothing uses)
/--
info: accepted:
idle to idle2:   case Phase.Idle idle2 -> {¶
idle2 to preparing:   case Phase.Idle preparing -> { return true
idle2 to preparing2:   case Phase.Idle preparing2 -> { return true
preparing to preparing2:   case Phase.Preparing preparing2 -> {¶
preparing to accepting:   case Phase.Preparing accepting -> {¶
preparing2 to accepting:   case Phase.Preparing accepting -> { return true
preparing2 to accepting2:   case Phase.Preparing accepting2 -> { return true
done to done2:   case Phase.Done done2 -> {¶
idle to idle2:   case Phase.Idle idle2 -> { return false
preparing to preparing2:   case Phase.Preparing preparing2 -> { return false
preparing to accepting:   case Phase.Preparing accepting -> { return false
accepting to accepting2:   case Phase.Accepting accepting2 -> { return false
accepting to v:   case Phase.Accepting v -> { return false
done2 to idle:   case Phase.Done idle -> { return true
-/
#guard_msgs in
#mutants_java Examples.Paxos.step Examples.Paxos.simulate Examples.Paxos.Cluster.agrees
/-- info: accepted: -/
#guard_msgs in
#mutants_java Examples.Validators.ibanValid Examples.Validators.luhnValid Examples.Validators.parseInt64 Examples.Validators.frameValid
-- (that a check of an argument is the right one is not said: no theorem is about what it refuses)
/--
info: accepted:
a to b:  if (Rt.badNat(b)) throw Rt.refused
a to b:  if (Rt.badNat(b)) throw Rt.refused
a to b:  if (Rt.badNat(b)) throw Rt.refused
-/
#guard_msgs in
#mutants_java Small.Fixtures.CallbacksOrder.andOrder Small.Fixtures.CallbacksOrder.argOrder Small.Fixtures.CallbacksOrder.letOrder
/-- info: accepted: -/
#guard_msgs in
#mutants_java Small.Fixtures.OptionalFields.text
