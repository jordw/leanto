import Small.TSPrint
import Small.Ops
import Examples.Cart
import Examples.Paxos
import Examples.Consent
import Examples.Money
import Examples.Semver
import Examples.Validators
import Examples.FeatureFlags
#small_ts "../.lake/ts-new/cart.ts" Examples.Cart.subtotal Examples.Cart.tierPct
#small_ts "../.lake/ts-new/paxos.ts" Examples.Paxos.Node.init Examples.Paxos.step
#small_ts "../.lake/ts-new/ops.ts" Small.Test.nats Small.Test.ints Small.Test.intConv Small.Test.u8 Small.Test.u16 Small.Test.u32 Small.Test.u64 Small.Test.uConv Small.Test.strs Small.Test.initials Small.Test.digits Small.Test.total Small.Test.shift Small.Test.arrs Small.Test.noNats Small.Test.stock Small.Test.stockTotal Small.Test.noStock Small.Test.stockUp Small.Test.stockList Small.Test.notes Small.Test.lists Small.Test.arrays Small.Test.remove
#small_ts "../.lake/ts-new/flags.ts" Examples.FeatureFlags.fnv1a Examples.FeatureFlags.bucket Examples.FeatureFlags.inRollout
#small_ts "../.lake/ts-new/money.ts" Examples.Money.digits Examples.Money.groupThousands Examples.Money.format Examples.Money.digitsValue Examples.Money.canonical Examples.Money.parseUnsigned Examples.Money.parse
#small_ts "../.lake/ts-new/semver.ts" Examples.Semver.Version.parse Examples.Semver.Version.toString Examples.Semver.Version.compare Examples.Semver.Range.parse Examples.Semver.Range.test Examples.Semver.satisfies
#small_ts "../.lake/ts-new/validators.ts" Examples.Validators.luhnValid Examples.Validators.luhnCheckDigit Examples.Validators.ibanValid Examples.Validators.ibanCheckDigits Examples.Validators.mod97
#small_ts "../.lake/ts-new/consent.ts" Examples.Consent.mkAction Examples.Consent.emailAction Examples.Consent.defaultPolicy Examples.Consent.decideConsent Examples.Consent.stepPhase Examples.Consent.start Examples.Consent.resume
