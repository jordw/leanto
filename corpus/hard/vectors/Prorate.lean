import CorpusHard.Billing.Prorate
import Corpus.Enc

/-! Lean's results for the Prorate program (hard corpus, `corpus/hard`).

The inputs are chosen by the author, for the cases the domain must get right:
rounding ties (1 day of 2 at 1 cent is exactly one half, so the rules
differ), zero and whole-cycle days, unknown rule names, empty cycles, leap
and century years, out-of-range days, and a credit larger than the charge.
Every expected result is Lean's own value of the call (`Corpus.enc`). -/

open Prorate

def ruleNames : List String := ["half-up", "half-even", "floor", "ceil", "bogus"]

def casesProrated : List Lean.Json :=
  ([(0, 0, 30), (1000, 0, 30), (1000, 30, 30), (1000, 1, 2), (1, 1, 2), (1, 1, 3),
    (5, 1, 2), (999, 15, 31), (2999, 7, 31), (100, 31, 30), (10, 0, 0), (3, 2, 4),
    (7, 5, 2)] : List (Nat × Nat × Nat)).flatMap fun (c, d, n) =>
    ruleNames.map fun r =>
      Corpus.case [Corpus.enc c, Corpus.enc d, Corpus.enc n, Corpus.enc r]
        (Corpus.enc (prorated c d n r))

def casesSwitchDelta : List Lean.Json :=
  ([(900, 2400, 15, 31), (2400, 900, 15, 31), (2400, 2400, 0, 28), (900, 0, 31, 31),
    (0, 900, 1, 31), (19900, 4900, 16, 30), (4900, 19900, 16, 30), (1, 2, 7, 7),
    (100, 100, 8, 7), (10, 5, 0, 0)] : List (Nat × Nat × Nat × Nat)).flatMap fun (o, n, d, c) =>
    ruleNames.map fun r =>
      Corpus.case [Corpus.enc o, Corpus.enc n, Corpus.enc d, Corpus.enc c, Corpus.enc r]
        (Corpus.enc (switchDelta o n d c r))

def casesCycleCharge : List Lean.Json :=
  ([(1000, 30, []), (1000, 30, [(10, 2000)]), (999, 31, [(0, 500), (15, 1000)]),
    (100, 28, [(14, 200), (14, 300)]), (100, 28, [(20, 5), (10, 5)]),
    (100, 28, [(40, 5)]), (5, 0, []), (2400, 31, [(1, 4900), (2, 900), (30, 0)]),
    (2400, 31, [(0, 0)]), (900, 30, [(29, 900), (29, 4900)])] :
    List (Nat × Nat × List (Nat × Nat))).flatMap fun (s, n, cs) =>
    ruleNames.map fun r =>
      Corpus.case [Corpus.enc s, Corpus.enc n, Corpus.enc cs, Corpus.enc r]
        (Corpus.enc (cycleCharge s n cs r))

def casesPayable : List Lean.Json :=
  ([(0, 0, 0), (0, 100, 50), (100, 0, 50), (100, 60, 50), (100, 100, 50),
    (100, 150, 50), (30, 0, 50), (30, 10, 50), (5, 3, 0), (9000, 1200, 500)] :
    List (Nat × Nat × Nat)).map fun (c, cr, m) =>
    Corpus.case [Corpus.enc c, Corpus.enc cr, Corpus.enc m] (Corpus.enc (payable c cr m))

def casesDaysInMonth : List Lean.Json :=
  ([(2023, 1), (2023, 2), (2024, 2), (1900, 2), (2000, 2), (2100, 2), (2400, 2),
    (2023, 4), (2023, 6), (2023, 9), (2023, 11), (2023, 12), (2023, 0), (2023, 13)] :
    List (Nat × Nat)).map fun (y, m) =>
    Corpus.case [Corpus.enc y, Corpus.enc m] (Corpus.enc (daysInMonth y m))

def casesUnusedDays : List Lean.Json :=
  ([(2024, 2, 1), (2024, 2, 29), (2024, 2, 30), (2023, 2, 28), (2023, 4, 30),
    (2023, 4, 0), (2023, 13, 5), (2023, 1, 1), (2023, 1, 31)] :
    List (Nat × Nat × Nat)).map fun (y, m, d) =>
    Corpus.case [Corpus.enc y, Corpus.enc m, Corpus.enc d] (Corpus.enc (unusedDays y m d))

def casesCancelQuote : List Lean.Json :=
  ([(2400, 2024, 2, 10), (2400, 2024, 2, 29), (900, 2023, 9, 1), (19900, 2023, 12, 31),
    (4900, 2023, 6, 0), (4900, 2023, 6, 31), (0, 2023, 3, 15)] : List (Nat × Nat × Nat × Nat)).flatMap
    fun (c, y, m, d) => ruleNames.map fun r =>
      Corpus.case [Corpus.enc c, Corpus.enc y, Corpus.enc m, Corpus.enc d, Corpus.enc r]
        (Corpus.enc (cancelQuote c y m d r))

def casesPlanPrice : List Lean.Json :=
  ["basic", "plus", "team", "enterprise", "free", "", "Basic", "missing"].map fun n =>
    Corpus.case [Corpus.enc n] (Corpus.enc (planPrice n))

def casesPlanChange : List Lean.Json :=
  ([("basic", "plus", 2024, 2, 10), ("plus", "basic", 2024, 2, 10), ("team", "team", 2023, 4, 15),
    ("enterprise", "free", 2023, 12, 31), ("free", "enterprise", 2023, 1, 1),
    ("plus", "missing", 2023, 6, 9), ("missing", "plus", 2023, 6, 9),
    ("plus", "team", 2023, 2, 29)] : List (String × String × Nat × Nat × Nat)).flatMap
    fun (a, b, y, m, d) => ruleNames.map fun r =>
      Corpus.case [Corpus.enc a, Corpus.enc b, Corpus.enc y, Corpus.enc m, Corpus.enc d, Corpus.enc r]
        (Corpus.enc (planChange a b y m d r))

def casesChangePayable : List Lean.Json :=
  ([("basic", "plus", 2024, 2, 10, 0), ("plus", "basic", 2024, 2, 10, 50),
    ("basic", "enterprise", 2023, 9, 30, 500), ("team", "basic", 2023, 1, 1, 1000),
    ("free", "basic", 2023, 3, 31, 200), ("plus", "team", 2023, 6, 0, 0)] :
    List (String × String × Nat × Nat × Nat × Nat)).flatMap fun (a, b, y, m, d, mc) =>
    ["half-up", "floor", "ceil"].map fun r =>
      Corpus.case [Corpus.enc a, Corpus.enc b, Corpus.enc y, Corpus.enc m, Corpus.enc d,
        Corpus.enc r, Corpus.enc mc]
        (Corpus.enc (changePayable a b y m d r mc))

def casesBundleTotal : List Lean.Json :=
  ([[], ["basic"], ["basic", "plus", "team"], ["plus", "missing"], ["free", "free"],
    ["enterprise", "basic", "basic", "basic"]] : List (List String)).map fun ns =>
    Corpus.case [Corpus.enc ns] (Corpus.enc (bundleTotal ns))

def main : IO Unit :=
  IO.println (Lean.Json.mkObj [
    ("Prorate.prorated", Lean.Json.arr casesProrated.toArray),
    ("Prorate.switchDelta", Lean.Json.arr casesSwitchDelta.toArray),
    ("Prorate.cycleCharge", Lean.Json.arr casesCycleCharge.toArray),
    ("Prorate.payable", Lean.Json.arr casesPayable.toArray),
    ("Prorate.daysInMonth", Lean.Json.arr casesDaysInMonth.toArray),
    ("Prorate.unusedDays", Lean.Json.arr casesUnusedDays.toArray),
    ("Prorate.cancelQuote", Lean.Json.arr casesCancelQuote.toArray),
    ("Prorate.planPrice", Lean.Json.arr casesPlanPrice.toArray),
    ("Prorate.planChange", Lean.Json.arr casesPlanChange.toArray),
    ("Prorate.changePayable", Lean.Json.arr casesChangePayable.toArray),
    ("Prorate.bundleTotal", Lean.Json.arr casesBundleTotal.toArray)
  ]).compress
