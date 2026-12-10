import Leanto
import Std.Data.HashMap
import Std.Data.HashSet
import Std.Data.TreeMap

/-! # Inventory: the stock ledger (hard corpus, program 4)

Stock is not stored as a number. It is the sum of a ledger: receipts (goods
in), issues (goods out to an order or a transfer), and adjustments (a count
correction, positive or negative). A stock count is compared with the ledger
balance; the difference is a discrepancy to investigate.

Business rules:

* An issue may not take a SKU's on-hand below zero. The ledger does not
  apply such an issue in a host: `firstNegative` finds the first entry that
  would drive some SKU negative, so the host can refuse the batch.
* Balances are per SKU. The ledger is read in order, so a receipt after an
  issue can cover it only once it is posted.
* A reconciliation report lists discrepancies in SKU order (a `TreeMap`),
  so two runs print the same lines.

Entries are wire rows: (SKU, kind, quantity) with kind `receipt`, `issue` or
`adjust`. A row with an unknown kind is an error of the batch.
-/

namespace Ledger

open Std

/-- The kind of a ledger row. -/
inductive Kind where
  | receipt
  | issue
  | adjust
  deriving DecidableEq, Repr

/-- The kind a wire name stands for. -/
def Kind.ofName : String → Option Kind
  | "receipt" => some .receipt
  | "issue" => some .issue
  | "adjust" => some .adjust
  | _ => none

/-- A row: the SKU, the kind and the signed quantity (receipts and issues are
given as positive counts; an adjustment may be negative). -/
structure Row where
  sku : String
  kind : Kind
  qty : Int
  deriving Repr

/-- The signed effect of a row on its SKU's on-hand quantity. -/
def Row.delta (r : Row) : Int :=
  match r.kind with
  | .receipt => r.qty
  | .issue => -r.qty
  | .adjust => r.qty

/-- Parses wire rows. `none` if any row has an unknown kind. -/
def parseRows (wire : List (String × String × Int)) : Option (List Row) :=
  let rows := wire.filterMap fun (s, k, q) => (Kind.ofName k).map fun kind => ({ sku := s, kind, qty := q } : Row)
  if rows.length == wire.length then some rows else none

/-- The on-hand quantities after the rows, per SKU. -/
def balancesOf (rows : List Row) : HashMap String Int :=
  rows.foldl (fun m r => m.insert r.sku (m.getD r.sku 0 + r.delta)) {}

/-- The on-hand quantity of one SKU after the wire rows (zero if the SKU is
unknown). An unknown kind is treated as zero: callers that need to reject it
use `onHandChecked`. -/
@[leanto] def onHand (wire : List (String × String × Int)) (sku : String) : Int :=
  let rows := wire.filterMap fun (s, k, q) => (Kind.ofName k).map fun kind => ({ sku := s, kind, qty := q } : Row)
  (balancesOf rows).getD sku 0

/-- As `onHand`, but `none` if a row has an unknown kind. -/
@[leanto] def onHandChecked (wire : List (String × String × Int)) (sku : String) : Option Int :=
  (parseRows wire).map fun rows => (balancesOf rows).getD sku 0

/-- The index (0-based) of the first row after which some SKU is negative, or
none if the ledger never goes negative. Rows are applied in order. -/
def firstNegativeFrom (m : HashMap String Int) (i : Nat) : List Row → Option Nat
  | [] => none
  | r :: rs =>
    let now := m.getD r.sku 0 + r.delta
    if now < 0 then some i
    else firstNegativeFrom (m.insert r.sku now) (i + 1) rs

/-- The first row that would drive its SKU negative, by position. -/
@[leanto] def firstNegative (wire : List (String × String × Int)) : Option Nat :=
  match parseRows wire with
  | none => none
  | some rows => firstNegativeFrom {} 0 rows

/-- The number of distinct SKUs in the ledger. -/
@[leanto] def skuCount (wire : List (String × String × Int)) : Nat :=
  let skus : HashSet String := wire.foldl (fun s (sku, _, _) => s.insert sku) {}
  skus.size

/-- A count against the ledger: a discrepancy per SKU whose count differs from
the ledger balance, in SKU order. A SKU counted but absent from the ledger has
a balance of zero. -/
@[leanto] def discrepancies (wire : List (String × String × Int)) (counted : List (String × Int)) : Option (List (String × Int)) := do
  let rows ← parseRows wire
  let bal := balancesOf rows
  let mut diffs : TreeMap String Int := {}
  for (sku, n) in counted do
    let d := n - bal.getD sku 0
    if d != 0 then
      diffs := diffs.insert sku d
  pure diffs.toList

/-- The number of rows of each kind: (receipts, issues, adjustments). -/
@[leanto] def kindCounts (wire : List (String × String × Int)) : Nat × Nat × Nat :=
  wire.foldl (fun (r, i, a) (_, k, _) =>
    match Kind.ofName k with
    | some .receipt => (r + 1, i, a)
    | some .issue => (r, i + 1, a)
    | some .adjust => (r, i, a + 1)
    | none => (r, i, a)) (0, 0, 0)

/-- The total quantity received minus issued, across every SKU. -/
@[leanto] def netMovement (wire : List (String × String × Int)) : Option Int := do
  let rows ← parseRows wire
  pure (rows.foldl (fun acc r => acc + r.delta) 0)

end Ledger
