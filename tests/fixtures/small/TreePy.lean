import Leanto.Backend.Python.PyPrint
import Leanto.Backend.Python.PyFile
import tests.fixtures.small.Ops
import tests.fixtures.small.Fixtures.Lists
import tests.fixtures.small.Fixtures.Unions
import tests.fixtures.small.Fixtures.CallbacksOrder
import tests.fixtures.small.Fixtures.TypeArguments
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

For each function of the samples: the tree of Dyn/Stmts.lean and the one that PyPrint.lean writes are one, but for types.
-/
open Lean Meta Elab Command Term Leanto.Frontend Leanto.Backend.Python Leanto.Backend.Dyn.Tree
open Leanto.Backend.Go (freeName)

elab "#tree_py " ids:ident+ : command => liftTermElabM <| withoutModifyingEnv do
  let roots ← ids.toList.mapM fun i => realizeGlobalConstNoOverloadWithInfo i.raw
  let (st, _) ← Leanto.Frontend.HostTwin.translateWith (roots.head! ++ `treePy) roots true
  let n ← IO.mkRef (0 : Nat)
  let bad ← IO.mkRef ([] : List MessageData)
  discard <| moduleText st roots "." (look := fun w name f item => do
    let [g] := ({ items := [item] } : PyFile).functions | throwError "{name}: no function"
    let text := "\n".intercalate item.lines
    n.modify (· + 1)
    let some (ts, r) := w.sigs.lookup name | throwError "{name}"
    let c : Cx := { types := .of (optional w.types), sigs := .of w.sigs, fns := .of w.fns, field := w.field, variant := Leanto.Backend.Ruby.constant, free := fun l x => freeName l x }
    let vs := f.params.zip ts ++ scan Tree.how w.types { c with vars := (f.params.zip ts).map fun (x, t) => (x, x, t) } f.body
    let locals := vs.foldl (init := []) fun ls (x, t) =>
      if ls.any (·.1 == x) then ls else ls ++ [(x, freeName (reserved ++ w.fns.map (·.2) ++ (ls.map (·.2.1)).reverse) (wanted x), t)]
    match fn Tree.wr Tree.how 1000 { c with free := naming .empty locals } g.name f ts r with
    | none => bad.modify (m!"{name}: no tree\n{text}" :: ·)
    | some t => unless t.params.map (·.1) == g.params.map (·.1) && Leanto.Backend.Check.Code.oneSs t.body (bareS g.body) do
        bad.modify (m!"{name}: another tree\n{text}\n{(repr t.body).pretty.replace "Leanto.Backend.Check.Code." ""}\n--- read\n{(repr (bareS g.body)).pretty.replace "Leanto.Backend.Check.Code." ""}" :: ·))
  let bad ← bad.get
  unless bad.isEmpty do throwError "{bad.length} of {← n.get}\n{MessageData.joinSep (bad.reverse.take 3) "\n"}"
  if (← n.get) < ids.size then throwError "only {← n.get} functions"

#tree_py Examples.Cart.subtotal Examples.Cart.tierPct
#tree_py Examples.Paxos.step Examples.Paxos.simulate Examples.Paxos.Cluster.agrees
#tree_py Examples.Money.parse Examples.Money.format Examples.Money.convertCents Examples.Money.splitCharge Examples.Money.percentOf
#tree_py Examples.Semver.Version.parse Examples.Semver.Version.toString Examples.Semver.Range.parse Examples.Semver.satisfies
#tree_py Examples.Validators.luhnValid Examples.Validators.ibanValid Examples.Validators.frameValid Examples.Validators.parseInt64
#tree_py Examples.Consent.decideConsent Examples.Consent.stepPhase Examples.Consent.start Examples.Consent.resume
#tree_py Small.Samples.Raft.step Small.Samples.Raft.simulate Small.Samples.Raft.Cluster.logMatching
#tree_py Small.Samples.RaftKit.Audit.step Small.Samples.RaftKit.audit
#tree_py Small.Samples.ORSet.run Small.Samples.ORSet.State.elements
#tree_py Small.Test.nats Small.Test.ints Small.Test.u8 Small.Test.u64 Small.Test.strs Small.Test.arrs Small.Test.stock Small.Test.text Small.Test.splits Small.Test.checked Small.Test.narrow Small.Test.depth Small.Test.notes Small.Test.lists Small.Test.slices Small.Test.bigStock
#tree_py Small.Fixtures.Unions.cmdSize Small.Fixtures.Unions.cmdTotal Small.Fixtures.Lists.shifted Small.Fixtures.Lists.sumOpt
-- (a list that is written out for an array)
#tree_py Small.Fixtures.TypeArguments.inArray
#tree_py Small.Fixtures.CallbacksOrder.andOrder Small.Fixtures.CallbacksOrder.argOrder Small.Fixtures.CallbacksOrder.letOrder
