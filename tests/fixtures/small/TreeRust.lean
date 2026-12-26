import Leanto.Backend.Rust.RustPrint
import Leanto.Backend.Rust.RustFnProof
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

For each function of the samples: the tree that `Tree.fn` (RustFnProof.lean) writes and the one that RustPrint.lean's text is read as agree
(RustAgree.lean).
-/
open Lean Meta Elab Command Term Leanto.Frontend Leanto.Backend.Rust

elab "#tree_rust " ids:ident+ : command => liftTermElabM <| withoutModifyingEnv do
  let roots ← ids.toList.mapM fun i => realizeGlobalConstNoOverloadWithInfo i.raw
  let (st, _) ← Leanto.Frontend.HostTwin.translateWith (roots.head! ++ `treeRust) roots true
  let n ← IO.mkRef (0 : Nat)
  let bad ← IO.mkRef ([] : List MessageData)
  discard <| moduleText st roots fun w name f text => do
    let g ← Lean.ofExcept (Read.readFn text)
    n.modify (· + 1)
    let c : Tree.Cx := { types := .of w.types, sigs := .of w.sigs, fns := .of w.fns, field := w.field, variant := w.variant, free := fun taken x => Leanto.Backend.Go.freeName taken (safe x), taken := keywords ++ w.fns.map (·.2) }
    let some (ts, r) := w.sigs.lookup name | throwError "{name}"
    match Tree.fn 1000 c g.name f ts r with
    | none => bad.modify (m!"{name}: no tree\n{text}" :: ·)
    | some t => unless t.params == g.params && t.loop == g.loop && Model.agreesB t.body g.body do
        bad.modify (m!"{name}: another tree\n{text}\n{"\n".intercalate t.lines}" :: ·)
  let bad ← bad.get
  unless bad.isEmpty do throwError "{bad.length} of {← n.get}\n{MessageData.joinSep (bad.reverse.take 3) "\n"}"
  if (← n.get) < ids.size then throwError "only {← n.get} functions"

#tree_rust Examples.Cart.subtotal Examples.Cart.tierPct
#tree_rust Examples.Paxos.step Examples.Paxos.simulate Examples.Paxos.Cluster.agrees
#tree_rust Examples.Money.parse Examples.Money.format Examples.Money.convertCents Examples.Money.splitCharge Examples.Money.percentOf
#tree_rust Examples.Semver.Version.parse Examples.Semver.Version.toString Examples.Semver.Range.parse Examples.Semver.satisfies
#tree_rust Examples.Validators.luhnValid Examples.Validators.ibanValid Examples.Validators.frameValid Examples.Validators.parseInt64
#tree_rust Examples.Consent.decideConsent Examples.Consent.stepPhase Examples.Consent.start Examples.Consent.resume
#tree_rust Small.Samples.Raft.step Small.Samples.Raft.simulate Small.Samples.Raft.Cluster.logMatching
#tree_rust Small.Samples.RaftKit.Audit.step Small.Samples.RaftKit.audit
#tree_rust Small.Samples.ORSet.run Small.Samples.ORSet.State.elements
#tree_rust Small.Test.nats Small.Test.ints Small.Test.u8 Small.Test.u64 Small.Test.strs Small.Test.arrs Small.Test.stock Small.Test.text Small.Test.splits Small.Test.checked Small.Test.narrow Small.Test.depth Small.Test.notes Small.Test.lists Small.Test.slices Small.Test.bigStock
#tree_rust Small.Fixtures.Unions.cmdSize Small.Fixtures.Unions.cmdTotal Small.Fixtures.Lists.shifted Small.Fixtures.Lists.sumOpt
#tree_rust Small.Fixtures.CallbacksOrder.andOrder Small.Fixtures.CallbacksOrder.argOrder Small.Fixtures.CallbacksOrder.letOrder
