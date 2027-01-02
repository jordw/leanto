import tests.printer.Python
import Leanto.Backend.Python.PyPrint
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
# The generated files of the samples, against Python's parser

The whole file that is made of each group of functions, as the tree that its text is printed from. `tests/printer/python.sh samples` has it
write its lines; as a module it only compiles.
-/
open Lean Meta Elab Command Leanto.Frontend Leanto.Backend.Python PrinterTest PrinterTest.Python

namespace PrinterTest.PythonSamples

def sample (ids : Array (TSyntax `ident)) : TermElabM Unit := withoutModifyingEnv do
  let roots ← ids.toList.mapM fun i => realizeGlobalConstNoOverloadWithInfo i.raw
  let (st, _) ← HostTwin.translateWith (roots.head! ++ `samplePython) roots true
  let (f, _) ← moduleText st roots
  emit (line { id := s!"{roots.head!}'s file", of := .file f })
  -- (what gen has no file of isn't to be compiled)
  unless f.odd.isEmpty do throwError "{roots.head!}: {f.odd}"

syntax sampleGroup := "(" ident+ ")"
/-- All in one command: the last line says how many there were. -/
elab "#python_samples " groups:sampleGroup+ : command => do
  if (← IO.getEnv "PRINTER_SAMPLES").isNone then return
  for g in groups do
    let `(sampleGroup| ($ids*)) := g | throwUnsupportedSyntax
    liftTermElabM (sample ids)
  done groups.size

#python_samples
  (Examples.Cart.subtotal Examples.Cart.tierPct)
  (Examples.Paxos.Node.init Examples.Paxos.step Examples.Paxos.simulate Examples.Paxos.Cluster.agrees)
  (Examples.Money.parse Examples.Money.format Examples.Money.convertCents Examples.Money.splitCharge Examples.Money.percentOf)
  (Examples.Semver.Version.parse Examples.Semver.Version.toString Examples.Semver.Range.parse Examples.Semver.satisfies)
  (Examples.Validators.luhnValid Examples.Validators.ibanValid Examples.Validators.frameValid Examples.Validators.parseInt64)
  (Examples.Consent.decideConsent Examples.Consent.stepPhase Examples.Consent.start Examples.Consent.resume)
  (Small.Samples.Raft.step Small.Samples.Raft.simulate Small.Samples.Raft.Cluster.logMatching)
  (Small.Samples.RaftKit.Audit.step Small.Samples.RaftKit.audit)
  (Small.Samples.ORSet.run Small.Samples.ORSet.State.elements)
  (Small.Test.nats Small.Test.ints Small.Test.u8 Small.Test.u64 Small.Test.strs Small.Test.arrs Small.Test.stock Small.Test.text Small.Test.splits Small.Test.checked Small.Test.narrow Small.Test.depth Small.Test.notes Small.Test.lists Small.Test.slices Small.Test.bigStock)
  (Small.Fixtures.Unions.cmdSize Small.Fixtures.Unions.cmdTotal Small.Fixtures.Lists.shifted Small.Fixtures.Lists.sumOpt)
  (Small.Fixtures.CallbacksOrder.andOrder Small.Fixtures.CallbacksOrder.foldrOrder Small.Fixtures.CallbacksOrder.recList Small.Fixtures.CallbacksOrder.matchOrder)

end PrinterTest.PythonSamples
