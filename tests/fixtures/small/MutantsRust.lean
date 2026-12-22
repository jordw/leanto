import Leanto.Backend.Rust.RustText
import tests.fixtures.small.CheckRust
/-!
# The proofs' check of a Rust function refuses what CheckRust.lean has refused

The same changed functions, compared with the tree that the proofs are about (`Tree.fnAgrees`).
-/
open Lean Meta Elab Command Leanto.Core Leanto.Verification Leanto.Verification.ToJS Leanto.Backend.Rust

elab "#tree_mutants " ids:ident+ : command => liftTermElabM do
  let roots ← ids.toList.mapM fun i => realizeGlobalConstNoOverloadWithInfo i.raw
  let st ← Leanto.Frontend.translateAll roots true
  let some js := ToJS.toJS (cfgOf st) (st.fns.toList.map fun f => (f.name, f.params, f.code)) | throwError "no Rust"
  let refused ← IO.mkRef 0
  let kept ← IO.mkRef ([] : List String)
  discard <| moduleText st roots fun w name f text => do
    let c := (spelling w js).unit w.types w.sigs { own := w.fns.map (·.2), fns := w.fns, used := Read.keywords ++ w.fns.map (·.2) }
    let some g := w.fns.lookup name | throwError "{name}: no name"
    let ok (h : Read.Fn) := Tree.fnAgrees c [h] name f g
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
#tree_mutants Examples.Cart.subtotal Examples.Cart.tierPct
/-- info: accepted: -/
#guard_msgs in
#tree_mutants Examples.Money.format Examples.Money.parse Examples.Money.convertCents Examples.Money.splitCharge
-- (a look at the same option)
/--
info: accepted:
onAccept: as_ref to clone: n . promised . clone ( ) .
-/
#guard_msgs in
#tree_mutants Examples.Paxos.step Examples.Paxos.simulate Examples.Paxos.Cluster.agrees
/-- info: accepted: -/
#guard_msgs in
#tree_mutants Examples.Validators.ibanValid Examples.Validators.luhnValid Examples.Validators.parseInt64 Examples.Validators.frameValid
/-- info: accepted: -/
#guard_msgs in
#tree_mutants Small.Fixtures.CallbacksOrder.andOrder Small.Fixtures.CallbacksOrder.argOrder Small.Fixtures.CallbacksOrder.letOrder
