import Leanto
import CorpusHard.Inventory.Ledger

/-! # Inventory: the value of stock (hard corpus, program 6)

Stock valuation: the on-hand quantity of each SKU times its unit price, in
cents, summed. A SKU with no price has no value, so the valuation is refused
(`none`) rather than valued at zero.

This is the version that takes the SKUs from the ledger itself, through
`Map.toList`, whose order is that of the keys. `ValuationKeys` is the same
valuation with the SKUs given by the caller. -/

namespace Valuation

open Ledger

/-- `total` and the value of the stock of `skus`; `none` if one of them has no price. -/
def valueFrom (bal : Leanto.Map String Int) (prices : List (String × Nat)) (total : Int) : List String → Option Int
  | [] => some total
  | sku :: rest => do
    let p ← prices.find? (fun q => q.1 == sku)
    valueFrom bal prices (total + bal.getD sku 0 * (p.2 : Int)) rest

/-- The value, in cents, of the on-hand stock at the given unit prices. A SKU
with no price is an error (`none`), since its value cannot be stated. -/
@[leanto] def valueCents (wire : List (String × String × Int)) (prices : List (String × Nat)) : Option Int := do
  let rows ← parseRows wire
  let bal := balancesOf rows
  let skus := bal.toList.map (·.1)
  valueFrom bal prices 0 skus

end Valuation
