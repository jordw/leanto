import Leanto
import CorpusHard.Inventory.Ledger

/-! # Inventory: the value of stock (hard corpus, program 6, refused)

Stock valuation: the on-hand quantity of each SKU times its unit price, in
cents, summed. A SKU with no price has no value, so the valuation is refused
(`none`) rather than valued at zero.

This is the version that takes the SKUs from the ledger itself, through a
`HashMap`'s `toList`. leanto refuses that (the order of a hash table is not
reproduced, `docs/limitations.md`), so the module is refused as a whole. The
same valuation with the SKUs kept in a list is `ValuationKeys` (lowered).
Keeping the two apart lets the report show the workaround's outcome on its own. -/

namespace Valuation

open Std Ledger

/-- The value, in cents, of the on-hand stock at the given unit prices. A SKU
with no price is an error (`none`), since its value cannot be stated. -/
@[leanto] def valueCents (wire : List (String × String × Int)) (prices : List (String × Nat)) : Option Int := do
  let rows ← parseRows wire
  let bal := balancesOf rows
  let skus := bal.toList.map (·.1)
  let mut total : Int := 0
  for sku in skus do
    let some p := prices.find? (fun q => q.1 == sku) | none
    total := total + bal.getD sku 0 * (p.2 : Int)
  pure total

end Valuation
