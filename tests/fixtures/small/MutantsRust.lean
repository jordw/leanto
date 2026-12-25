import Leanto.Backend.Rust.RustText
import Examples.Cart
import Examples.Money
import Examples.Paxos
import Examples.Validators
import tests.fixtures.small.Fixtures.CallbacksOrder
/-!
# The check of generated Rust refuses Rust that does something else

Each function's text with one word of its body changed, in every way of `mutants`: `Tree.fnAgrees`, which the proofs of a file rest
on, has to refuse all of them, but for one that does the same.
-/
open Lean Meta Elab Command Leanto.Core Leanto.Verification Leanto.Verification.ToJS Leanto.Backend.Rust

/-- `toks` with one word changed, in each way that this knows. -/
def mutants (toks : Array Read.Tok) : List (Nat × String × Array Read.Tok) :=
  let locals := (toks.toList.filterMap fun | .word w => if w.front.isLower && !Read.keywords.contains w && !["rt", "true", "false"].contains w then some w else none | _ => none).eraseDups
  let ctors := (toks.toList.filterMap fun | .word w => if w.front.isUpper then some w else none | _ => none).eraseDups
  let start := (toks.toList.findIdx? (· == .sym "{")).getD 0  -- (types are rustc's to check)
  let other (xs : List String) (w : String) : List String := ((xs.dropWhile (· != w)).drop 1 ++ xs.takeWhile (· != w)).take 2
  (List.range toks.size).drop (start + 1) |>.flatMap fun i =>
    let put (s : String) (t : Read.Tok) := (i, s, toks.set! i t)
    match toks[i]! with
    | .sym "<" => [put "< to <=" (.sym "<=")] | .sym "<=" => [put "<= to <" (.sym "<")] | .sym ">" => [put "> to >=" (.sym ">=")] | .sym ">=" => [put ">= to >" (.sym ">")]
    | .sym "==" => [put "== to !=" (.sym "!=")] | .sym "!=" => [put "!= to ==" (.sym "==")]
    | .sym "&&" => [put "&& to ||" (.sym "||")] | .sym "||" => [put "|| to &&" (.sym "&&")]
    | .sym "+" => [put "+ to -" (.sym "-"), put "+ to *" (.sym "*")] | .sym "-" => [put "- to +" (.sym "+")]
    | .sym "*" => [put "* to +" (.sym "+")] | .sym "/" => [put "/ to %" (.sym "%")] | .sym "%" => [put "% to /" (.sym "/")]
    | .sym "!" => match toks[i - 1]! with | .word _ => [] | _ => [(i, "no !", toks.eraseIdx! i)]
    | .int n s => [put s!"{n} to {n + 1}" (.int (n + 1) s)]
    | .chr n => [put s!"character {n} to {n + 1}" (.chr (n + 1))]
    | .str s => [put "a string" (.str (s ++ "x"))]
    | .word "true" => [put "true to false" (.word "false")] | .word "false" => [put "false to true" (.word "true")]
    | .word "continue" => [(i, "no continue", (toks.eraseIdx! i).eraseIdx! i)]
    | .word "is_some" => [put "is_some" (.word "is_none")] | .word "is_none" => [put "is_none" (.word "is_some")]
    | .word w =>
      if locals.contains w then (other locals w).map fun x => put s!"{w} to {x}" (.word x)
      else if ctors.contains w then (other ctors w).map fun x => put s!"{w} to {x}" (.word x) else []
    | _ => []

elab "#mutants " ids:ident+ : command => liftTermElabM do
  let roots ← ids.toList.mapM fun i => realizeGlobalConstNoOverloadWithInfo i.raw
  let (st, _) ← Leanto.Frontend.HostTwin.translateWith (roots.head! ++ `mutantsRust) roots true
  let some js := ToJS.toJS (cfgOf st) (st.fns.toList.map fun f => (f.name, f.params, f.code)) | throwError "no Rust"
  let refused ← IO.mkRef 0
  let kept ← IO.mkRef ([] : List String)
  discard <| moduleText st roots fun w name f text => do
    let cx := Tree.unit (Leanto.Backend.Text.spelling w js safe ["value"]) (.of w.types) (.of w.sigs)
    let some g := w.fns.lookup name | throwError "{name}: no name"
    let u : Leanto.Backend.Tree.Unit' := { own := .of [(g, 0)], fns := .of w.fns, used := Read.keywords ++ w.fns.map (·.2) }
    let ok (h : Read.Fn) := Tree.fnAgrees cx [h] u name f g
    let .ok toks := Read.words #[] text.toList | throwError "{name}: words"
    let .ok h := Read.readToks toks | throwError "{name}: not read"
    unless ok h do throwError "{name}: refused as it was written"
    for (i, what, m) in mutants toks do
      let .ok h := Read.readToks m | continue
      if ok h then kept.modify (s!"{name}: {what}: {" ".intercalate (((m.toList.drop (i - 4)).take 8).map Read.Tok.show)}" :: ·) else refused.modify (· + 1)
  if (← refused.get) < 10 * ids.size then throwError "only {← refused.get} refused"
  logInfo ("\n".intercalate ("accepted:" :: (← kept.get).reverse))

/-- info: accepted: -/
#guard_msgs in
#mutants Examples.Cart.subtotal Examples.Cart.tierPct
/-- info: accepted: -/
#guard_msgs in
#mutants Examples.Money.format Examples.Money.parse Examples.Money.convertCents Examples.Money.splitCharge
-- (a look at the same option)
/--
info: accepted:
onAccept: as_ref to clone: n . promised . clone ( ) .
-/
#guard_msgs in
#mutants Examples.Paxos.step Examples.Paxos.simulate Examples.Paxos.Cluster.agrees
/-- info: accepted: -/
#guard_msgs in
#mutants Examples.Validators.ibanValid Examples.Validators.luhnValid Examples.Validators.parseInt64 Examples.Validators.frameValid
/-- info: accepted: -/
#guard_msgs in
#mutants Small.Fixtures.CallbacksOrder.andOrder Small.Fixtures.CallbacksOrder.argOrder Small.Fixtures.CallbacksOrder.letOrder
