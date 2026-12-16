import Small.TSPrint
import Small.Ops
import Examples.Cart
import Examples.Paxos
#small_ts "../.lake/ts-new/cart.ts" Examples.Cart.subtotal Examples.Cart.tierPct
#small_ts "../.lake/ts-new/paxos.ts" Examples.Paxos.Node.init Examples.Paxos.step
#small_ts "../.lake/ts-new/ops.ts" Small.Test.nats Small.Test.ints Small.Test.intConv Small.Test.u8 Small.Test.u16 Small.Test.u32 Small.Test.u64 Small.Test.uConv Small.Test.strs Small.Test.initials Small.Test.digits Small.Test.total Small.Test.shift Small.Test.arrs Small.Test.noNats Small.Test.stock Small.Test.stockTotal Small.Test.noStock Small.Test.stockUp Small.Test.stockList Small.Test.notes Small.Test.lists Small.Test.arrays Small.Test.remove
