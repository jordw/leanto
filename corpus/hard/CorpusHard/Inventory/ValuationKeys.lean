import Leanto
import CorpusHard.Inventory.Ledger

/-! # Inventory: the value of stock, SKUs kept in a list (hard corpus, program 7)

The same valuation as `Valuation`, with the caller giving the SKUs to value.
The ledger's balances are a `HashMap`, which leanto reads for lookups only;
the SKUs come from a list the caller keeps next to the ledger, so the order of
the sum is the order of that list. A SKU that is in the list and has no price
makes the valuation `none`, the same as in `Valuation`. -/

namespace ValuationKeys

open Std Ledger

/-- The value, in cents, of the on-hand stock of the listed SKUs at the given
unit prices. `none` if a listed SKU has no price, or a row has an unknown kind. -/
@[leanto] def valueByKeys (wire : List (String × String × Int)) (skus : List String) (prices : List (String × Nat)) : Option Int := do
  let rows ← parseRows wire
  let bal := balancesOf rows
  let mut total : Int := 0
  for sku in skus do
    let some p := prices.find? (fun q => q.1 == sku) | none
    total := total + bal.getD sku 0 * (p.2 : Int)
  pure total

/-- The number of listed SKUs that have a balance in the ledger. -/
@[leanto] def listedInLedger (wire : List (String × String × Int)) (skus : List String) : Option Nat := do
  let rows ← parseRows wire
  let bal := balancesOf rows
  pure (skus.foldl (fun n s => if bal.contains s then n + 1 else n) 0)

end ValuationKeys
