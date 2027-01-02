import Leanto.Backend.Go.GoPrint
import Leanto.Backend.Go.GoAgree
import Leanto.Backend.Go.GoStmts
import tests.fixtures.small.Ops
import tests.fixtures.small.Fixtures.Lists
import tests.fixtures.small.Fixtures.Unions
import tests.fixtures.small.Fixtures.CallbacksOrder
import tests.fixtures.small.Samples.Raft
import tests.fixtures.small.Samples.RaftKit
import tests.fixtures.small.Samples.ORSet
import Examples.Cart
import Examples.Money
import Examples.Semver
import Examples.Validators
import Examples.Consent
import Examples.Paxos
/-!
# The tree that the proofs are about is the file's

For each function of the samples: the tree of GoStmts.lean and what GoPrint.lean's is to the proofs are one, but for types.
-/
open Lean Meta Elab Command Term Leanto.Frontend Leanto.Backend.Go

elab "#tree_go " ids:ident+ : command => liftTermElabM <| withoutModifyingEnv do
  let roots ← ids.toList.mapM fun i => realizeGlobalConstNoOverloadWithInfo i.raw
  let (st, _) ← Leanto.Frontend.HostTwin.translateWith (roots.head! ++ `treeGo) roots false
  let n ← IO.mkRef (0 : Nat)
  let bad ← IO.mkRef ([] : List MessageData)
  discard <| moduleText st roots "p" (look := fun w name f h => do
    let text := "\n".intercalate h.lines
    let some g := h.erase | throwError "{name}: a form that the model has no word for\n{text}"
    n.modify (· + 1)
    let some (ts, r) := w.sigs.lookup name | throwError "{name}"
    let names := reserved ++ w.types.flatMap (fun (_, d) => if d.kind == .user then d.base :: d.ctors.map (d.base ++ exported ·.1) else []) ++ w.fns.map (·.2)
    let locals := (f.params.zip ts ++ decls f.body).foldl (init := []) fun ls (x, t) =>
      if ls.any (·.1 == x) then ls else ls ++ [(x, freeName (names ++ ls.map (·.2.1)) x, t)]
    let stem (x : String) := match (x.toList.reverse.dropWhile Char.isDigit).reverse with | [] => "x" | cs => String.ofList cs
    let c : Tree.Cx := { types := .of w.types, sigs := .of w.sigs, fns := .of w.fns, field := w.field, variant := exported, free := Tree.naming stem locals, taken := names }
    match Tree.fn 1000 c g.name f ts r with
    | none => bad.modify (m!"{name}: no tree\n{text}" :: ·)
    | some t => unless t.params.map (·.1) == g.params.map (·.1) && Model.agreesS t.body g.body do
        bad.modify (m!"{name}: another tree\n{text}\n{(repr t.body).pretty.replace "Leanto.Backend.Check.Code." ""}\n--- written\n{(repr g.body).pretty.replace "Leanto.Backend.Check.Code." ""}" :: ·))
  let bad ← bad.get
  unless bad.isEmpty do throwError "{bad.length} of {← n.get}\n{MessageData.joinSep (bad.reverse.take 3) "\n"}"
  if (← n.get) < ids.size then throwError "only {← n.get} functions"

#tree_go Examples.Cart.subtotal Examples.Cart.tierPct
#tree_go Examples.Paxos.step Examples.Paxos.simulate Examples.Paxos.Cluster.agrees
#tree_go Examples.Money.parse Examples.Money.format Examples.Money.convertCents Examples.Money.splitCharge Examples.Money.percentOf
#tree_go Examples.Semver.Version.parse Examples.Semver.Version.toString Examples.Semver.Range.parse Examples.Semver.satisfies
#tree_go Examples.Validators.luhnValid Examples.Validators.ibanValid Examples.Validators.frameValid Examples.Validators.parseInt64
#tree_go Examples.Consent.decideConsent Examples.Consent.stepPhase Examples.Consent.start Examples.Consent.resume
#tree_go Small.Samples.Raft.step Small.Samples.Raft.simulate Small.Samples.Raft.Cluster.logMatching
#tree_go Small.Samples.RaftKit.Audit.step Small.Samples.RaftKit.audit
#tree_go Small.Samples.ORSet.run Small.Samples.ORSet.State.elements
#tree_go Small.Test.nats Small.Test.ints Small.Test.u8 Small.Test.u64 Small.Test.strs Small.Test.arrs Small.Test.stock Small.Test.text Small.Test.splits Small.Test.checked Small.Test.narrow Small.Test.depth Small.Test.notes Small.Test.lists Small.Test.slices Small.Test.bigStock
#tree_go Small.Fixtures.Unions.cmdSize Small.Fixtures.Unions.cmdTotal Small.Fixtures.Lists.shifted Small.Fixtures.Lists.sumOpt
#tree_go Small.Fixtures.CallbacksOrder.andOrder Small.Fixtures.CallbacksOrder.argOrder Small.Fixtures.CallbacksOrder.letOrder
