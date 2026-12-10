import CorpusHard.Billing.Invoice
import CorpusHard.Billing.Dunning
import Corpus.Enc

/-! Lean's results for the Invoice program (hard corpus, `corpus/hard`): the
rate tables, invoice totals under the two rounding rules, and the dunning stage
boundaries (days 30, 45, 60). Inputs are chosen by the author: a half-cent tie,
a 100% and an over-100% discount, a fixed discount above the gross, an unknown
tax class, an empty invoice, and unknown jurisdictions. Every expected result is
Lean's own value (`Corpus.enc`). -/

def casesStageName : List Lean.Json :=
  ([0, 29, 30, 44, 45, 59, 60, 400] : List Nat).map fun d =>
    Corpus.case [Corpus.enc d] (Corpus.enc (Dunning.stageNameForDays d))

def casesNextStageDay : List Lean.Json :=
  (["current", "reminded", "final-notice", "suspended", "cancelled", "paid", "", "bogus"] : List String).map fun s =>
    Corpus.case [Corpus.enc s] (Corpus.enc (Dunning.nextStageDay s))

def casesReinstatable : List Lean.Json :=
  (["current", "reminded", "final-notice", "suspended", "cancelled", "paid", "bogus"] : List String).map fun s =>
    Corpus.case [Corpus.enc s] (Corpus.enc (Dunning.reinstatable s))

def casesCancelDay : List Lean.Json :=
  ([(100, 10, 3), (100, 0, 0), (100, 5, 0), (100, 5, 2), (0, 30, 1), (7, 1, 1)] : List (Nat × Nat × Nat)).map fun (s, g, r) =>
    Corpus.case [Corpus.enc s, Corpus.enc g, Corpus.enc r] (Corpus.enc (Dunning.cancelDay s g r))

def casesRateFor : List Lean.Json :=
  ([("DE", "standard"), ("DE", "reduced"), ("DE", "zero"), ("AU", "reduced"), ("NZ", "standard"),
    ("US-CA", "standard"), ("US-CA", "reduced"), ("XX", "standard"), ("DE", "bogus"), ("", "")] : List (String × String)).map fun (j, t) =>
    Corpus.case [Corpus.enc j, Corpus.enc t] (Corpus.enc (Invoice.rateFor j t))

def casesTaxOn : List Lean.Json :=
  ([("DE", "standard", 0), ("DE", "standard", 1), ("DE", "standard", 50), ("DE", "reduced", 999),
    ("AU", "standard", 12345), ("XX", "standard", 100), ("DE", "zero", 100), ("US-CA", "standard", 1000),
    ("GB", "bogus", 100)] : List (String × String × Nat)).map fun (j, t, n) =>
    Corpus.case [Corpus.enc j, Corpus.enc t, Corpus.enc n] (Corpus.enc (Invoice.taxOn j t n))

def casesKnown : List Lean.Json :=
  (["DE", "US-CA", "XX", ""] : List String).map fun j =>
    Corpus.case [Corpus.enc j] (Corpus.enc (Invoice.known j))

def casesFirstAtLeast : List Lean.Json :=
  ([0, 500, 700, 1000, 1500, 1900, 2000, 5000] : List Nat).map fun bp =>
    Corpus.case [Corpus.enc bp] (Corpus.enc (Invoice.firstAtLeast bp))

def casesTableCount : List Lean.Json := [Corpus.case [] (Corpus.enc Invoice.tableCount)]

/-- Invoice lines: (SKU, unit cents, quantity, tax class, percent off in bp, fixed off in cents). -/
def linesTie : List (String × Nat × Nat × String × Nat × Nat) :=
  [("A", 333, 3, "standard", 0, 0), ("B", 1250, 1, "reduced", 1000, 0), ("C", 100, 5, "zero", 0, 0)]
def linesEmpty : List (String × Nat × Nat × String × Nat × Nat) := []
def linesFullDiscount : List (String × Nat × Nat × String × Nat × Nat) :=
  [("D", 999, 1, "standard", 10000, 0)]
def linesOverDiscount : List (String × Nat × Nat × String × Nat × Nat) :=
  [("G", 2000, 1, "standard", 10001, 0)]
def linesFixedAboveGross : List (String × Nat × Nat × String × Nat × Nat) :=
  [("E", 50, 7, "standard", 0, 400)]
def linesBadClass : List (String × Nat × Nat × String × Nat × Nat) :=
  [("F", 1, 1, "bogus", 0, 0)]
def linesHalfCent : List (String × Nat × Nat × String × Nat × Nat) :=
  [("H", 5, 1, "standard", 0, 0), ("I", 5, 1, "standard", 0, 0), ("J", 15, 1, "standard", 0, 0)]

def invoiceCases : List (List (String × Nat × Nat × String × Nat × Nat)) :=
  [linesTie, linesEmpty, linesFullDiscount, linesOverDiscount, linesFixedAboveGross, linesBadClass, linesHalfCent]

def casesTotalPerLine : List Lean.Json :=
  (["DE", "AU", "XX"].flatMap fun j => invoiceCases.map fun ls => (j, ls)).map fun (j, ls) =>
    Corpus.case [Corpus.enc j, Corpus.enc ls] (Corpus.enc (Invoice.totalPerLine j ls))

def casesTotalPerInvoice : List Lean.Json :=
  (["DE", "AU", "XX"].flatMap fun j => invoiceCases.map fun ls => (j, ls)).map fun (j, ls) =>
    Corpus.case [Corpus.enc j, Corpus.enc ls] (Corpus.enc (Invoice.totalPerInvoice j ls))

def casesRoundingGap : List Lean.Json :=
  (["DE", "AU", "XX"].flatMap fun j => invoiceCases.map fun ls => (j, ls)).map fun (j, ls) =>
    Corpus.case [Corpus.enc j, Corpus.enc ls] (Corpus.enc (Invoice.roundingGap j ls))

def main : IO Unit :=
  IO.println (Lean.Json.mkObj [
    ("Dunning.stageNameForDays", Lean.Json.arr casesStageName.toArray),
    ("Dunning.nextStageDay", Lean.Json.arr casesNextStageDay.toArray),
    ("Dunning.reinstatable", Lean.Json.arr casesReinstatable.toArray),
    ("Dunning.cancelDay", Lean.Json.arr casesCancelDay.toArray),
    ("Invoice.rateFor", Lean.Json.arr casesRateFor.toArray),
    ("Invoice.totalPerLine", Lean.Json.arr casesTotalPerLine.toArray),
    ("Invoice.totalPerInvoice", Lean.Json.arr casesTotalPerInvoice.toArray),
    ("Invoice.roundingGap", Lean.Json.arr casesRoundingGap.toArray),
    ("Invoice.taxOn", Lean.Json.arr casesTaxOn.toArray),
    ("Invoice.known", Lean.Json.arr casesKnown.toArray),
    ("Invoice.tableCount", Lean.Json.arr casesTableCount.toArray),
    ("Invoice.firstAtLeast", Lean.Json.arr casesFirstAtLeast.toArray)
  ]).compress
