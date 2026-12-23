import Leanto.Backend.Java.JavaText
import Leanto.Frontend.TwinRun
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

For each function of the samples: the tree of Dyn/Stmts.lean and the one that JavaPrint.lean's text is read as are one, but for types.
-/
open Lean Meta Elab Command Term Leanto.Frontend Leanto.Backend.Java Leanto.Backend.Dyn.Tree
open Leanto.Backend.Check.Read (oneSs)
open Leanto.Backend.Go (freeName)

elab "#tree_java " ids:ident+ : command => liftTermElabM <| withoutModifyingEnv do
  let roots ← ids.toList.mapM fun i => realizeGlobalConstNoOverloadWithInfo i.raw
  let (st, _) ← HostTwin.translateWith (roots.head! ++ `javaTree) roots true
  let (text, pub) ← moduleText st roots "Sample" (package := "gen")
  let some w ← worldOf st roots "Sample" | throwError "no functions"
  let cfg := Leanto.Backend.TypeScript.cfgOf st
  let some js := Leanto.Verification.ToJS.toJS cfg (st.fns.toList.map fun f => (f.name, f.params, f.code)) | throwError "no Java"
  let found := lookAt "gen.Sample" text cfg st w js (pub.map fun (f, n, _) => (f, n))
  if found.not.isEmpty then return
  let show_ (b : List Leanto.Backend.Check.Read.S) := (repr b).pretty.replace "Leanto.Backend.Check.Read." ""
  let w := found.world
  let mut out : List MessageData := []
  for u in found.units.take 1 do for (f, fn') in js do
    let some g := w.fns.lookup f | continue
    if !found.not.contains f then continue
    let c := Leanto.Backend.Dyn.Tree.unit found.spelling (.of found.words) (.of w.types) (.of w.sigs) u f
    let some (ts, r) := w.sigs.lookup f | continue
    let some h := found.own.find? (·.name == g) | out := out ++ [m!"{f}: no method {g}"]; continue
    match fn Tree.wr Tree.how 1000 c g fn' ts r with
    | none => out := out ++ [m!"{f}: no tree; read as\n{show_ (bareS h.body)}"]
    | some t =>
      let b := h.body.drop (h.body.length - t.body.length)
      unless oneSs (bareS b) t.body do out := out ++ [m!"{f}: another tree\n{show_ t.body}\n--- read\n{show_ (bareS b)}"]
  throwError "{found.not.length} of {js.length}: {found.not.take 12}\n{MessageData.joinSep (out.take 3) "\n"}\n{if out.isEmpty then text else ""}"

#tree_java Examples.Cart.subtotal Examples.Cart.tierPct
#tree_java Examples.Paxos.step Examples.Paxos.simulate Examples.Paxos.Cluster.agrees
#tree_java Examples.Money.parse Examples.Money.format Examples.Money.convertCents Examples.Money.splitCharge Examples.Money.percentOf
#tree_java Examples.Semver.Version.parse Examples.Semver.Version.toString Examples.Semver.Range.parse Examples.Semver.satisfies
#tree_java Examples.Validators.luhnValid Examples.Validators.ibanValid Examples.Validators.frameValid Examples.Validators.parseInt64
#tree_java Examples.Consent.decideConsent Examples.Consent.stepPhase Examples.Consent.start Examples.Consent.resume
#tree_java Small.Samples.Raft.step Small.Samples.Raft.simulate Small.Samples.Raft.Cluster.logMatching
#tree_java Small.Samples.RaftKit.Audit.step Small.Samples.RaftKit.audit
#tree_java Small.Samples.ORSet.run Small.Samples.ORSet.State.elements
#tree_java Small.Test.nats Small.Test.ints Small.Test.u8 Small.Test.u64 Small.Test.strs Small.Test.arrs Small.Test.stock Small.Test.text Small.Test.splits Small.Test.checked Small.Test.narrow Small.Test.depth Small.Test.notes Small.Test.lists Small.Test.slices Small.Test.bigStock
#tree_java Small.Fixtures.Unions.cmdSize Small.Fixtures.Unions.cmdTotal Small.Fixtures.Lists.shifted Small.Fixtures.Lists.sumOpt
-- (a list that is written out for an array)
#tree_java Small.Fixtures.TypeArguments.inArray
#tree_java Small.Fixtures.CallbacksOrder.andOrder Small.Fixtures.CallbacksOrder.argOrder Small.Fixtures.CallbacksOrder.letOrder
