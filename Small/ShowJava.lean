import Small.JavaPrint
import Small.Ops
import Examples.Cart
import Examples.Paxos
import Examples.Raft
import Examples.ORSet
import Examples.RaftKit
import Examples.Consent
import Examples.Money
import Examples.Semver
import Examples.Validators
import Examples.FeatureFlags
#small_java "../.lake/java-new/gen/Cart.java" Examples.Cart.subtotal Examples.Cart.tierPct
#small_java "../.lake/java-new/gen/Paxos.java" Examples.Paxos.Node.init Examples.Paxos.step Examples.Paxos.simulate Examples.Paxos.Cluster.chosen Examples.Paxos.Cluster.agrees
#small_java "../.lake/java-new/gen/Ops.java" Small.Test.nats Small.Test.ints Small.Test.intConv Small.Test.u8 Small.Test.u16 Small.Test.u32 Small.Test.u64 Small.Test.uConv Small.Test.strs Small.Test.json Small.Test.initials Small.Test.digits Small.Test.total Small.Test.shift Small.Test.arrs Small.Test.noNats Small.Test.stock Small.Test.stockTotal Small.Test.noStock Small.Test.stockUp Small.Test.text Small.Test.splits Small.Test.checked Small.Test.narrow Small.Test.depth Small.Test.stockList Small.Test.notes Small.Test.lists Small.Test.arrays Small.Test.slices Small.Test.remove
#small_java "../.lake/java-new/gen/Flags.java" Examples.FeatureFlags.fnv1a Examples.FeatureFlags.bucket Examples.FeatureFlags.inRollout
#small_java "../.lake/java-new/gen/Money.java" Examples.Money.digits Examples.Money.groupThousands Examples.Money.format Examples.Money.digitsValue Examples.Money.canonical Examples.Money.parseUnsigned Examples.Money.parse Examples.Money.roundDiv Examples.Money.convertCents Examples.Money.percentOf Examples.Money.centsAdd Examples.Money.ledgerBalance Examples.Money.splitCharge Examples.Money.chargeRemainder
#small_java "../.lake/java-new/gen/Semver.java" Examples.Semver.Version.parse Examples.Semver.Version.toString Examples.Semver.Version.compare Examples.Semver.Range.parse Examples.Semver.Range.test Examples.Semver.satisfies
#small_java "../.lake/java-new/gen/Validators.java" Examples.Validators.luhnValid Examples.Validators.luhnCheckDigit Examples.Validators.ibanValid Examples.Validators.ibanCheckDigits Examples.Validators.mod97 Examples.Validators.fitsI8 Examples.Validators.fitsI16 Examples.Validators.fitsI32 Examples.Validators.parseInt64 Examples.Validators.parseI8 Examples.Validators.parseI16 Examples.Validators.parseI32 Examples.Validators.wireCount Examples.Validators.byteChecksum Examples.Validators.frameValid
#small_java "../.lake/java-new/gen/Consent.java" Examples.Consent.mkAction Examples.Consent.emailAction Examples.Consent.defaultPolicy Examples.Consent.decideConsent Examples.Consent.stepPhase Examples.Consent.start Examples.Consent.resume
#small_java "../.lake/java-new/gen/Raft.java" Examples.Raft.Node.init Examples.Raft.Node.restart Examples.Raft.step Examples.Raft.simulate Examples.Raft.Cluster.electionSafety Examples.Raft.Cluster.logMatching Examples.Raft.Cluster.stateMachineSafety Examples.Raft.Cluster.leaderCompleteness Examples.Raft.Cluster.leaders
#small_java "../.lake/java-new/gen/RaftKit.java" Examples.RaftKit.Audit.init Examples.RaftKit.Audit.step Examples.RaftKit.audit Examples.RaftKit.Audit.observed Examples.RaftKit.Audit.conforms Examples.RaftKit.Faults.spec Examples.RaftKit.Faults.none Examples.RaftKit.Faults.names
def Small.Test.elements (s : Small.Set String) : List String := s.toList
#small_java "../.lake/java-new/gen/ORSet.java" Examples.ORSet.run Examples.ORSet.State.contains Examples.ORSet.State.elements Small.Test.elements
