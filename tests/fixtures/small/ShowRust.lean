import Leanto.Backend.Rust.RustPrint
import Leanto.Backend.Rust.RustRtTree
import tests.fixtures.small.Ops
import tests.fixtures.small.Fixtures.Lists
import tests.fixtures.small.Fixtures.Unions
import Examples.Cart
import Examples.Paxos
import tests.fixtures.small.Samples.Raft
import tests.fixtures.small.Samples.ORSet
import tests.fixtures.small.Samples.RaftKit
import Examples.Consent
import Examples.Money
import Examples.Semver
import Examples.Validators
import Examples.FeatureFlags
#eval show IO Unit from do
  IO.FS.createDirAll "../.lake/rust-new/src"
  IO.FS.writeFile "../.lake/rust-new/src/rt.rs" Leanto.Backend.Rust.rtText; IO.FS.writeFile "../.lake/rust-new/src/num.rs" Leanto.Backend.Rust.numText
#small_rust "../.lake/rust-new/src/cart.rs" Examples.Cart.subtotal Examples.Cart.tierPct
#small_rust "../.lake/rust-new/src/paxos.rs" Examples.Paxos.Node.init Examples.Paxos.step Examples.Paxos.simulate Examples.Paxos.Cluster.chosen Examples.Paxos.Cluster.agrees
#small_rust "../.lake/rust-new/src/ops.rs" Small.Test.nats Small.Test.ints Small.Test.intConv Small.Test.u8 Small.Test.u16 Small.Test.u32 Small.Test.u64 Small.Test.uConv Small.Test.strs Small.Test.initials Small.Test.digits Small.Test.total Small.Test.shift Small.Test.arrs Small.Test.noNats Small.Test.stock Small.Test.stockTotal Small.Test.noStock Small.Test.bigSum Small.Test.mulN53 Small.Test.addN53 Small.Test.mulI53 Small.Test.cmp53 Small.Test.bigMap Small.Test.bigFilter Small.Test.bigFoldr Small.Test.bigAppend Small.Test.bigFlatMap Small.Test.bigSumR Small.Test.bigDblR Small.Test.bigFilterR Small.Test.bigIdsR Small.Test.bigCountR Small.Test.bigPickR Small.Fixtures.Lists.totalBag Small.Fixtures.Lists.bagOf Small.Fixtures.Lists.sumOpt Small.Fixtures.Lists.shifted Small.Fixtures.Unions.cmdSize Small.Fixtures.Unions.cmdOf Small.Fixtures.Unions.innerOf Small.Fixtures.Unions.wrapCmd Small.Fixtures.Unions.cmdTotal Small.Test.bigStock Small.Test.sumDown Small.Test.stockUp Small.Test.text Small.Test.splits Small.Test.checked Small.Test.narrow Small.Test.depth Small.Test.stockList Small.Test.notes Small.Test.lists Small.Test.arrays Small.Test.slices Small.Test.remove
#small_rust "../.lake/rust-new/src/flags.rs" Examples.FeatureFlags.fnv1a Examples.FeatureFlags.bucket Examples.FeatureFlags.inRollout
#small_rust "../.lake/rust-new/src/money.rs" Examples.Money.digits Examples.Money.groupThousands Examples.Money.format Examples.Money.digitsValue Examples.Money.canonical Examples.Money.parseUnsigned Examples.Money.parse Examples.Money.roundDiv Examples.Money.convertCents Examples.Money.percentOf Examples.Money.centsAdd Examples.Money.ledgerBalance Examples.Money.splitCharge Examples.Money.chargeRemainder
#small_rust "../.lake/rust-new/src/semver.rs" Examples.Semver.Version.parse Examples.Semver.Version.toString Examples.Semver.Version.compare Examples.Semver.Range.parse Examples.Semver.Range.test Examples.Semver.satisfies
#small_rust "../.lake/rust-new/src/validators.rs" Examples.Validators.luhnValid Examples.Validators.luhnCheckDigit Examples.Validators.ibanValid Examples.Validators.ibanCheckDigits Examples.Validators.mod97 Examples.Validators.fitsI8 Examples.Validators.fitsI16 Examples.Validators.fitsI32 Examples.Validators.parseInt64 Examples.Validators.parseI8 Examples.Validators.parseI16 Examples.Validators.parseI32 Examples.Validators.wireCount Examples.Validators.byteChecksum Examples.Validators.frameValid
#small_rust "../.lake/rust-new/src/consent.rs" Examples.Consent.mkAction Examples.Consent.emailAction Examples.Consent.defaultPolicy Examples.Consent.decideConsent Examples.Consent.stepPhase Examples.Consent.start Examples.Consent.resume
#small_rust "../.lake/rust-new/src/raft.rs" Small.Samples.Raft.Node.init Small.Samples.Raft.Node.restart Small.Samples.Raft.step Small.Samples.Raft.simulate Small.Samples.Raft.Cluster.electionSafety Small.Samples.Raft.Cluster.logMatching Small.Samples.Raft.Cluster.stateMachineSafety Small.Samples.Raft.Cluster.leaderCompleteness Small.Samples.Raft.Cluster.leaders
#small_rust "../.lake/rust-new/src/raftkit.rs" Small.Samples.RaftKit.Audit.init Small.Samples.RaftKit.Audit.step Small.Samples.RaftKit.audit Small.Samples.RaftKit.Audit.observed Small.Samples.RaftKit.Audit.conforms Small.Samples.RaftKit.Faults.spec Small.Samples.RaftKit.Faults.none Small.Samples.RaftKit.Faults.names
def Small.Test.elements (s : Leanto.Set String) : List String := s.toList
#small_rust "../.lake/rust-new/src/orset.rs" Small.Samples.ORSet.run Small.Samples.ORSet.State.contains Small.Samples.ORSet.State.elements Small.Test.elements
