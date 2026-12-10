import CorpusHard.Inventory.Ledger
import CorpusHard.Inventory.ValuationKeys
import CorpusHard.Inventory.Reserve
import Corpus.Enc

/-! Lean's results for the Ledger program (hard corpus): the stock ledger
(on hand, negatives, discrepancies, kind counts), the SKU valuation by key list,
and the lot reservation (expiry order, shortage, expired stock, holds).
Inputs are chosen by the author: an adjustment that goes negative, an unknown
kind, a SKU that is not in the ledger, an empty ledger, a tie on expiry, lots
that expire today, and a need larger than the stock. Expected results are
Lean's own values (`Corpus.enc`). -/

def wire : List (String × String × Int) :=
  [("A-1", "receipt", 10), ("A-1", "issue", 3), ("B-2", "receipt", 5),
   ("B-2", "adjust", -2), ("C-3", "issue", 1), ("A-1", "bogus", 4)]

def wireNegative : List (String × String × Int) :=
  [("A-1", "receipt", 2), ("A-1", "issue", 5), ("B-2", "receipt", 1)]

def wireEmpty : List (String × String × Int) := []

def wires : List (List (String × String × Int)) := [wire, wireNegative, wireEmpty]

def skus : List String := ["A-1", "B-2", "C-3", "Z-9"]

def casesOnHand : List Lean.Json :=
  (wires.flatMap fun w => skus.map fun s => (w, s)).map fun (w, s) =>
    Corpus.case [Corpus.enc w, Corpus.enc s] (Corpus.enc (Ledger.onHand w s))

def casesOnHandChecked : List Lean.Json :=
  (wires.flatMap fun w => skus.map fun s => (w, s)).map fun (w, s) =>
    Corpus.case [Corpus.enc w, Corpus.enc s] (Corpus.enc (Ledger.onHandChecked w s))

def casesFirstNegative : List Lean.Json :=
  wires.map fun w => Corpus.case [Corpus.enc w] (Corpus.enc (Ledger.firstNegative w))

def casesSkuCount : List Lean.Json :=
  wires.map fun w => Corpus.case [Corpus.enc w] (Corpus.enc (Ledger.skuCount w))

def casesDiscrepancies : List Lean.Json :=
  ([[("A-1", 7), ("B-2", 3)], [("A-1", 7)], [], [("Z-9", 0)], [("A-1", 7), ("C-3", 0), ("Q", 2)]] : List (List (String × Int))).flatMap fun counted =>
    wires.map fun w =>
      Corpus.case [Corpus.enc w, Corpus.enc counted] (Corpus.enc (Ledger.discrepancies w counted))

def casesKindCounts : List Lean.Json :=
  wires.map fun w => Corpus.case [Corpus.enc w] (Corpus.enc (Ledger.kindCounts w))

def casesNetMovement : List Lean.Json :=
  wires.map fun w => Corpus.case [Corpus.enc w] (Corpus.enc (Ledger.netMovement w))

def prices : List (String × Nat) := [("A-1", 250), ("B-2", 1000), ("C-3", 7)]

def casesValueByKeys : List Lean.Json :=
  (wires.flatMap fun w => [skus, ["A-1"], []].map fun ks => (w, ks)).map fun (w, ks) =>
    Corpus.case [Corpus.enc w, Corpus.enc ks, Corpus.enc prices]
      (Corpus.enc (ValuationKeys.valueByKeys w ks prices))

def casesListedInLedger : List Lean.Json :=
  (wires.flatMap fun w => [skus, ["A-1"], []].map fun ks => (w, ks)).map fun (w, ks) =>
    Corpus.case [Corpus.enc w, Corpus.enc ks] (Corpus.enc (ValuationKeys.listedInLedger w ks))

/-- Lots: (id, quantity, expiry day). -/
def lotsSorted : List (String × Nat × Nat) := [("L1", 5, 10), ("L2", 3, 20), ("L3", 8, 30)]
def lotsTie : List (String × Nat × Nat) := [("T1", 4, 15), ("T2", 4, 15), ("T3", 2, 9)]
def lotsUnsorted : List (String × Nat × Nat) := [("U1", 6, 40), ("U2", 2, 12), ("U3", 9, 25)]
def lotsExpiringToday : List (String × Nat × Nat) := [("X1", 3, 7), ("X2", 5, 8)]
def lotsEmpty : List (String × Nat × Nat) := []

def lotSets : List (List (String × Nat × Nat)) :=
  [lotsSorted, lotsTie, lotsUnsorted, lotsExpiringToday, lotsEmpty]

def needs : List (Nat × Nat) := [(0, 7), (6, 7), (14, 7), (100, 7), (5, 9)]

def casesAllocate : List Lean.Json :=
  (lotSets.flatMap fun rs => needs.map fun nt => (rs, nt)).map fun (rs, (need, today)) =>
    Corpus.case [Corpus.enc rs, Corpus.enc need, Corpus.enc today]
      (Corpus.enc (Reserve.allocate rs need today))

def casesShortage : List Lean.Json :=
  (lotSets.flatMap fun rs => needs.map fun nt => (rs, nt)).map fun (rs, (need, today)) =>
    Corpus.case [Corpus.enc rs, Corpus.enc need, Corpus.enc today]
      (Corpus.enc (Reserve.shortage rs need today))

def casesExpiredQty : List Lean.Json :=
  (lotSets.flatMap fun rs => [0, 7, 8, 30].map fun t => (rs, t)).map fun (rs, t) =>
    Corpus.case [Corpus.enc rs, Corpus.enc t] (Corpus.enc (Reserve.expiredQty rs t))

def casesAvailable : List Lean.Json :=
  ([([] : List (String × Nat × Nat)), [("H1", 2, 10)], [("H2", 50, 10)]].flatMap fun hs =>
    lotSets.map fun rs => (rs, hs)).map fun (rs, hs) =>
    Corpus.case [Corpus.enc rs, Corpus.enc hs, Corpus.enc 7] (Corpus.enc (Reserve.available rs hs 7))

def casesPlan : List Lean.Json :=
  (lotSets.flatMap fun rs => needs.map fun nt => (rs, nt)).map fun (rs, (need, today)) =>
    Corpus.case [Corpus.enc rs, Corpus.enc need, Corpus.enc today]
      (Corpus.enc (Reserve.plan rs need today))

def casesIsSortedByExpiry : List Lean.Json :=
  lotSets.map fun rs => Corpus.case [Corpus.enc rs] (Corpus.enc (Reserve.isSortedByExpiry rs))

def casesHoldEnds : List Lean.Json :=
  ([(0, 0), (7, 1), (7, 30), (100, 365)] : List (Nat × Nat)).map fun (t, d) =>
    Corpus.case [Corpus.enc t, Corpus.enc d] (Corpus.enc (Reserve.holdEnds t d))

def casesLotsTouched : List Lean.Json :=
  (lotSets.flatMap fun rs => needs.map fun nt => (rs, nt)).map fun (rs, (need, today)) =>
    Corpus.case [Corpus.enc rs, Corpus.enc need, Corpus.enc today]
      (Corpus.enc (Reserve.lotsTouched rs need today))

def main : IO Unit :=
  IO.println (Lean.Json.mkObj [
    ("Ledger.onHand", Lean.Json.arr casesOnHand.toArray),
    ("Ledger.onHandChecked", Lean.Json.arr casesOnHandChecked.toArray),
    ("Ledger.firstNegative", Lean.Json.arr casesFirstNegative.toArray),
    ("Ledger.skuCount", Lean.Json.arr casesSkuCount.toArray),
    ("Ledger.discrepancies", Lean.Json.arr casesDiscrepancies.toArray),
    ("Ledger.kindCounts", Lean.Json.arr casesKindCounts.toArray),
    ("Ledger.netMovement", Lean.Json.arr casesNetMovement.toArray),
    ("ValuationKeys.valueByKeys", Lean.Json.arr casesValueByKeys.toArray),
    ("ValuationKeys.listedInLedger", Lean.Json.arr casesListedInLedger.toArray),
    ("Reserve.allocate", Lean.Json.arr casesAllocate.toArray),
    ("Reserve.shortage", Lean.Json.arr casesShortage.toArray),
    ("Reserve.expiredQty", Lean.Json.arr casesExpiredQty.toArray),
    ("Reserve.available", Lean.Json.arr casesAvailable.toArray),
    ("Reserve.plan", Lean.Json.arr casesPlan.toArray),
    ("Reserve.isSortedByExpiry", Lean.Json.arr casesIsSortedByExpiry.toArray),
    ("Reserve.holdEnds", Lean.Json.arr casesHoldEnds.toArray),
    ("Reserve.lotsTouched", Lean.Json.arr casesLotsTouched.toArray)
  ]).compress
