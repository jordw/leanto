import Leanto.Backend.Rust.RustPrint
import Examples.Cart
import Examples.Money
import Examples.Paxos
import Examples.Validators
import tests.fixtures.small.Fixtures.CallbacksOrder
/-!
# The check of generated Rust refuses Rust that does something else

Each function's text with one word of its body changed, in every way of `mutants`: `Check.checkFn` has to refuse all of them,
but for those listed, which rustc refuses for their types or which are in code that nothing reaches.
-/
open Lean Meta Elab Command Leanto.Core Leanto.Verification Leanto.Backend.Rust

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
  let st ← Leanto.Frontend.translateAll roots true
  let refused ← IO.mkRef 0
  let kept ← IO.mkRef ([] : List String)
  discard <| moduleText st roots fun w name f text => do
    Leanto.Backend.Check.insist "Rust" Check.check w name f text
    let .ok toks := Read.words #[] text.toList | throwError "{name}: words"
    for (i, what, m) in mutants toks do
      let .ok g := Read.readToks m | continue
      match Check.checkFn w name f g with
      | .error _ => refused.modify (· + 1)
      | .ok () => kept.modify (s!"{name}: {what}: {" ".intercalate (((m.toList.drop (i - 4)).take 8).map Read.Tok.show)}" :: ·)
  if (← refused.get) < 10 * ids.size then throwError "only {← refused.get} refused"
  logInfo ("\n".intercalate ("accepted:" :: (← kept.get).reverse))

/-- info: accepted: -/
#guard_msgs in
#mutants Examples.Cart.subtotal Examples.Cart.tierPct
/-- info: accepted: -/
#guard_msgs in
#mutants Examples.Money.format Examples.Money.parse Examples.Money.convertCents Examples.Money.splitCharge
-- (of a `None` that `on_accept` has already ruled out; and of a string, `to_string` is `to_owned`)
/--
info: accepted:
onAccept: n to src: } else { ( src , rt ::
onAccept: n to b: } else { ( b , rt ::
onAccept: List to Packet: n , rt :: Packet :: new (
onAccept: List to Some: n , rt :: Some :: new (
onAccept: new to accepted: rt :: List :: accepted ( ) )
onAccept: new to on_accept: rt :: List :: on_accept ( ) )
Cluster_init_foldl: to_owned to to_string: v : "v" . to_string ( ) +
-/
#guard_msgs in
#mutants Examples.Paxos.step Examples.Paxos.simulate Examples.Paxos.Cluster.agrees
/-- info: accepted: -/
#guard_msgs in
#mutants Examples.Validators.ibanValid Examples.Validators.luhnValid Examples.Validators.parseInt64 Examples.Validators.frameValid
/-- info: accepted: -/
#guard_msgs in
#mutants Small.Fixtures.CallbacksOrder.andOrder Small.Fixtures.CallbacksOrder.argOrder Small.Fixtures.CallbacksOrder.letOrder
