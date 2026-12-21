import Leanto.Backend.Java.JavaPrint
import Small.Ops
import Small.Fixtures.Lists
import Small.Fixtures.Unions
import Examples.Cart
import Examples.Paxos
import Small.Samples.Raft
import Small.Samples.ORSet
import Small.Samples.RaftKit
import Examples.Consent
import Examples.Money
import Examples.Semver
import Examples.Validators
import Examples.FeatureFlags
#small_java "../.lake/java-new/gen/Cart.java" Examples.Cart.subtotal Examples.Cart.tierPct
#small_java "../.lake/java-new/gen/Paxos.java" Examples.Paxos.Node.init Examples.Paxos.step Examples.Paxos.simulate Examples.Paxos.Cluster.chosen Examples.Paxos.Cluster.agrees
#small_java "../.lake/java-new/gen/Ops.java" Leanto.Small.Test.nats Leanto.Small.Test.ints Leanto.Small.Test.intConv Leanto.Small.Test.u8 Leanto.Small.Test.u16 Leanto.Small.Test.u32 Leanto.Small.Test.u64 Leanto.Small.Test.uConv Leanto.Small.Test.strs Leanto.Small.Test.json Leanto.Small.Test.initials Leanto.Small.Test.digits Leanto.Small.Test.total Leanto.Small.Test.shift Leanto.Small.Test.arrs Leanto.Small.Test.noNats Leanto.Small.Test.stock Leanto.Small.Test.stockTotal Leanto.Small.Test.noStock Leanto.Small.Test.bigSum Leanto.Small.Test.mulN53 Leanto.Small.Test.addN53 Leanto.Small.Test.mulI53 Leanto.Small.Test.cmp53 Leanto.Small.Test.bigMap Leanto.Small.Test.bigFilter Leanto.Small.Test.bigFoldr Leanto.Small.Test.bigAppend Leanto.Small.Test.bigFlatMap Leanto.Small.Test.bigSumR Leanto.Small.Test.bigDblR Leanto.Small.Test.bigFilterR Leanto.Small.Test.bigIdsR Leanto.Small.Test.bigCountR Leanto.Small.Test.bigPickR Small.Fixtures.Lists.totalBag Small.Fixtures.Lists.bagOf Small.Fixtures.Lists.sumOpt Small.Fixtures.Lists.shifted Small.Fixtures.Unions.cmdSize Small.Fixtures.Unions.cmdOf Small.Fixtures.Unions.innerOf Small.Fixtures.Unions.wrapCmd Small.Fixtures.Unions.cmdTotal Leanto.Small.Test.bigStock Leanto.Small.Test.sumDown Leanto.Small.Test.stockUp Leanto.Small.Test.text Leanto.Small.Test.splits Leanto.Small.Test.checked Leanto.Small.Test.narrow Leanto.Small.Test.depth Leanto.Small.Test.stockList Leanto.Small.Test.notes Leanto.Small.Test.lists Leanto.Small.Test.arrays Leanto.Small.Test.slices Leanto.Small.Test.remove
#small_java "../.lake/java-new/gen/Flags.java" Examples.FeatureFlags.fnv1a Examples.FeatureFlags.bucket Examples.FeatureFlags.inRollout
#small_java "../.lake/java-new/gen/Money.java" Examples.Money.digits Examples.Money.groupThousands Examples.Money.format Examples.Money.digitsValue Examples.Money.canonical Examples.Money.parseUnsigned Examples.Money.parse Examples.Money.roundDiv Examples.Money.convertCents Examples.Money.percentOf Examples.Money.centsAdd Examples.Money.ledgerBalance Examples.Money.splitCharge Examples.Money.chargeRemainder
#small_java "../.lake/java-new/gen/Semver.java" Examples.Semver.Version.parse Examples.Semver.Version.toString Examples.Semver.Version.compare Examples.Semver.Range.parse Examples.Semver.Range.test Examples.Semver.satisfies
#small_java "../.lake/java-new/gen/Validators.java" Examples.Validators.luhnValid Examples.Validators.luhnCheckDigit Examples.Validators.ibanValid Examples.Validators.ibanCheckDigits Examples.Validators.mod97 Examples.Validators.fitsI8 Examples.Validators.fitsI16 Examples.Validators.fitsI32 Examples.Validators.parseInt64 Examples.Validators.parseI8 Examples.Validators.parseI16 Examples.Validators.parseI32 Examples.Validators.wireCount Examples.Validators.byteChecksum Examples.Validators.frameValid
#small_java "../.lake/java-new/gen/Consent.java" Examples.Consent.mkAction Examples.Consent.emailAction Examples.Consent.defaultPolicy Examples.Consent.decideConsent Examples.Consent.stepPhase Examples.Consent.start Examples.Consent.resume
#small_java "../.lake/java-new/gen/Raft.java" Small.Samples.Raft.Node.init Small.Samples.Raft.Node.restart Small.Samples.Raft.step Small.Samples.Raft.simulate Small.Samples.Raft.Cluster.electionSafety Small.Samples.Raft.Cluster.logMatching Small.Samples.Raft.Cluster.stateMachineSafety Small.Samples.Raft.Cluster.leaderCompleteness Small.Samples.Raft.Cluster.leaders
#small_java "../.lake/java-new/gen/RaftKit.java" Small.Samples.RaftKit.Audit.init Small.Samples.RaftKit.Audit.step Small.Samples.RaftKit.audit Small.Samples.RaftKit.Audit.observed Small.Samples.RaftKit.Audit.conforms Small.Samples.RaftKit.Faults.spec Small.Samples.RaftKit.Faults.none Small.Samples.RaftKit.Faults.names
def Leanto.Small.Test.elements (s : Leanto.Set String) : List String := s.toList
#small_java "../.lake/java-new/gen/ORSet.java" Small.Samples.ORSet.run Small.Samples.ORSet.State.contains Small.Samples.ORSet.State.elements Leanto.Small.Test.elements
