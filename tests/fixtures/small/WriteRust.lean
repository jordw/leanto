import Leanto.Backend.Rust.RustPrint
import Leanto.Backend.Rust.RustSyntax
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
# A Rust tree, written and read again, is the same tree

For each function of the samples: what RustRead.lean reads, RustSyntax.lean writes and RustRead.lean reads again. The text
is the same too, but for a few functions with long lines.
-/
open Lean Meta Elab Command Term Leanto.Frontend Leanto.Backend.Rust
deriving instance Repr for Read.RE, Read.St, Read.B

elab "#write_rust " ids:ident+ : command => liftTermElabM <| withoutModifyingEnv do
  let roots ← ids.toList.mapM fun i => realizeGlobalConstNoOverloadWithInfo i.raw
  let (st, _) ← Leanto.Frontend.HostTwin.translateWith (roots.head! ++ `writeRust) roots true
  let n ← IO.mkRef 0; let same ← IO.mkRef 0
  discard <| moduleText st roots fun _ name _ text => do
    let f ← Lean.ofExcept (Read.readFn text)
    -- (the head is the printer's: the tree has no types)
    let ls := text.splitOn "\n"
    let head := ls.takeWhile (!·.endsWith "{") ++ (ls.find? (·.endsWith "{")).toList
    let text' := "\n".intercalate (head ++ Read.inner f.lines ++ ["}"])
    let g ← match Read.readFn text' with | .ok g => pure g | .error e => throwError "{name}: {e}\n{text'}"
    unless f.name == g.name && f.params == g.params && f.loop == g.loop && reprStr f.body == reprStr g.body do
      let d := ((reprStr f.body).splitOn "\n" |>.zip ((reprStr g.body).splitOn "\n")).dropWhile (fun (a, b) => a == b)
      throwError "{name}: another tree\nread: {d.take 6 |>.map (·.1)}\nwritten: {d.take 6 |>.map (·.2)}\n{text'}"
    n.modify (· + 1); if text == text' then same.modify (· + 1)
  let (n, same) := (← n.get, ← same.get)
  if n < ids.size || same * 10 < n * 9 then throwError "of {n} functions, {same} have the same text"

#write_rust Examples.Cart.subtotal Examples.Cart.tierPct
#write_rust Examples.Paxos.step Examples.Paxos.simulate Examples.Paxos.Cluster.agrees
#write_rust Examples.Money.parse Examples.Money.format Examples.Money.convertCents Examples.Money.splitCharge Examples.Money.percentOf
#write_rust Examples.Semver.Version.parse Examples.Semver.Version.toString Examples.Semver.Range.parse Examples.Semver.satisfies
#write_rust Examples.Validators.luhnValid Examples.Validators.ibanValid Examples.Validators.frameValid Examples.Validators.parseInt64
#write_rust Examples.Consent.decideConsent Examples.Consent.stepPhase Examples.Consent.start Examples.Consent.resume
#write_rust Small.Samples.Raft.step Small.Samples.Raft.simulate Small.Samples.Raft.Cluster.logMatching
#write_rust Small.Samples.RaftKit.Audit.step Small.Samples.RaftKit.audit
#write_rust Small.Samples.ORSet.run Small.Samples.ORSet.State.elements
#write_rust Small.Test.nats Small.Test.ints Small.Test.u8 Small.Test.u64 Small.Test.strs Small.Test.arrs Small.Test.stock Small.Test.text Small.Test.splits Small.Test.checked Small.Test.narrow Small.Test.depth Small.Test.notes Small.Test.lists Small.Test.slices Small.Test.bigStock
#write_rust Small.Fixtures.Unions.cmdSize Small.Fixtures.Unions.cmdTotal Small.Fixtures.Lists.shifted Small.Fixtures.Lists.sumOpt
#write_rust Small.Fixtures.CallbacksOrder.andOrder Small.Fixtures.CallbacksOrder.foldrOrder Small.Fixtures.CallbacksOrder.recList Small.Fixtures.CallbacksOrder.matchOrder
