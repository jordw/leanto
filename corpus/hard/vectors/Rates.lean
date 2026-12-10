import CorpusHard.Rates.Tariff
import CorpusHard.Rates.Currency
import Corpus.Enc

/-! Lean's results for the Rates program (hard corpus): the parcel tariff (weight
brackets, zones, surcharges, rate-card drift, batch totals) and currency
conversion and display (minor units, half-even rounding, cross rates).
Inputs are chosen by the author: bracket limits and one gram over each, the
largest bracket and above it, zones and an unknown zone, the express surcharge,
batches with a refused parcel, and currencies with 0, 2 and 3 minor units, a tie
at half a minor unit, and an unknown code. The max-zone figures are in the
TariffMax module and are refused, so they are not here. Expected results are
Lean's own values (`Corpus.enc`). -/

def grams : List Nat := [0, 499, 500, 501, 1000, 2000, 2001, 30000, 30001]
def zoneNames : List String := ["local", "regional", "national", "remote", "moon", ""]
def serviceNames : List String := ["standard", "express", "signed", "bogus"]

def casesBaseFor : List Lean.Json :=
  grams.map fun g => Corpus.case [Corpus.enc g] (Corpus.enc (Tariff.baseFor g))

def casesBracketLimit : List Lean.Json :=
  grams.map fun g => Corpus.case [Corpus.enc g] (Corpus.enc (Tariff.bracketLimit g))

def casesZoneBp : List Lean.Json :=
  zoneNames.map fun z => Corpus.case [Corpus.enc z] (Corpus.enc (Tariff.zoneBp z))

def casesSurchargeOf : List Lean.Json :=
  serviceNames.map fun s => Corpus.case [Corpus.enc s] (Corpus.enc (Tariff.surchargeOf s))

def casesPrice : List Lean.Json :=
  (grams.flatMap fun g => zoneNames.flatMap fun z => ["standard", "express"].map fun s => (g, z, s)).map fun (g, z, s) =>
    Corpus.case [Corpus.enc g, Corpus.enc z, Corpus.enc s] (Corpus.enc (Tariff.price g z s))

def casesPriceStandard : List Lean.Json :=
  (grams.flatMap fun g => ["local", "remote", "moon"].map fun z => (g, z)).map fun (g, z) =>
    Corpus.case [Corpus.enc g, Corpus.enc z] (Corpus.enc (Tariff.priceStandard g z))

def casesCardPrice : List Lean.Json :=
  (grams.flatMap fun g => ["local", "regional", "remote"].map fun z => (g, z)).map fun (g, z) =>
    Corpus.case [Corpus.enc g, Corpus.enc z] (Corpus.enc (Tariff.cardPrice g z))

def casesCardDrift : List Lean.Json :=
  (grams.flatMap fun g => ["local", "regional", "remote"].map fun z => (g, z)).map fun (g, z) =>
    Corpus.case [Corpus.enc g, Corpus.enc z] (Corpus.enc (Tariff.cardDrift g z))

def batches : List (List (Nat × String × String)) :=
  [[(500, "local", "standard"), (1000, "regional", "express")],
   [(500, "local", "standard"), (99999, "local", "standard")],
   [(700, "moon", "standard")],
   [],
   [(10, "remote", "signed"), (20, "national", "standard"), (30, "regional", "express")]]

def casesBatchTotal : List Lean.Json :=
  batches.map fun b => Corpus.case [Corpus.enc b] (Corpus.enc (Tariff.batchTotal b))

def casesFirstRefused : List Lean.Json :=
  batches.map fun b => Corpus.case [Corpus.enc b] (Corpus.enc (Tariff.firstRefused b))

def casesPricedCount : List Lean.Json :=
  batches.map fun b => Corpus.case [Corpus.enc b] (Corpus.enc (Tariff.pricedCount b))

def casesTooHeavy : List Lean.Json :=
  grams.map fun g => Corpus.case [Corpus.enc g] (Corpus.enc (Tariff.tooHeavy g))

def casesBracketCount : List Lean.Json := [Corpus.case [] (Corpus.enc Tariff.bracketCount)]

def casesZoneCount : List Lean.Json := [Corpus.case [] (Corpus.enc Tariff.zoneCount)]

def casesMaxGrams : List Lean.Json := [Corpus.case [] (Corpus.enc Tariff.maxGrams)]

def codes : List String := ["USD", "EUR", "GBP", "JPY", "KWD", "XXX", ""]

def casesMinorUnits : List Lean.Json :=
  codes.map fun c => Corpus.case [Corpus.enc c] (Corpus.enc (Currency.minorUnits c))

def amounts : List Nat := [0, 1, 5, 99, 100, 1234, 1000000]

def convertPairs : List (String × String) :=
  [("USD", "EUR"), ("EUR", "USD"), ("USD", "JPY"), ("JPY", "USD"), ("KWD", "USD"), ("USD", "KWD"), ("USD", "XXX"), ("EUR", "GBP")]

def casesConvert : List Lean.Json :=
  (convertPairs.flatMap fun p => amounts.map fun a => (a, p)).map fun (a, (f, t)) =>
    Corpus.case [Corpus.enc a, Corpus.enc f, Corpus.enc t] (Corpus.enc (Currency.convert a f t))

def casesRoundTripDrift : List Lean.Json :=
  ([(100, "USD", "EUR"), (1234, "EUR", "KWD"), (5, "JPY", "GBP"), (99, "KWD", "JPY")] : List (Nat × String × String)).map fun (a, f, t) =>
    Corpus.case [Corpus.enc a, Corpus.enc f, Corpus.enc t] (Corpus.enc (Currency.roundTripDrift a f t))

def casesCrossRate : List Lean.Json :=
  ([("USD", "EUR"), ("EUR", "USD"), ("JPY", "KWD"), ("KWD", "JPY"), ("XXX", "USD")] : List (String × String)).map fun (f, t) =>
    Corpus.case [Corpus.enc f, Corpus.enc t] (Corpus.enc (Currency.crossRate f t))

def casesFormat : List Lean.Json :=
  (amounts.flatMap fun a => ["USD", "JPY", "KWD", "XXX"].map fun c => (a, c)).map fun (a, c) =>
    Corpus.case [Corpus.enc a, Corpus.enc c] (Corpus.enc (Currency.format a c))

def casesIsWhole : List Lean.Json :=
  (amounts.flatMap fun a => ["USD", "JPY", "KWD"].map fun c => (a, c)).map fun (a, c) =>
    Corpus.case [Corpus.enc a, Corpus.enc c] (Corpus.enc (Currency.isWhole a c))

def payouts : List (List (Nat × String)) :=
  [[(100, "USD"), (5000, "JPY")], [(1000, "KWD"), (50, "EUR")], [(10, "XXX")], []]

def casesTotalUsdCents : List Lean.Json :=
  payouts.map fun p => Corpus.case [Corpus.enc p] (Corpus.enc (Currency.totalUsdCents p))

def casesCurrencyCount : List Lean.Json := [Corpus.case [] (Corpus.enc Currency.currencyCount)]

def casesSameMinor : List Lean.Json :=
  ([("USD", "EUR"), ("USD", "JPY"), ("KWD", "USD"), ("XXX", "USD")] : List (String × String)).map fun (a, b) =>
    Corpus.case [Corpus.enc a, Corpus.enc b] (Corpus.enc (Currency.sameMinor a b))

def main : IO Unit :=
  IO.println (Lean.Json.mkObj [
    ("Tariff.baseFor", Lean.Json.arr casesBaseFor.toArray),
    ("Tariff.bracketLimit", Lean.Json.arr casesBracketLimit.toArray),
    ("Tariff.zoneBp", Lean.Json.arr casesZoneBp.toArray),
    ("Tariff.surchargeOf", Lean.Json.arr casesSurchargeOf.toArray),
    ("Tariff.price", Lean.Json.arr casesPrice.toArray),
    ("Tariff.priceStandard", Lean.Json.arr casesPriceStandard.toArray),
    ("Tariff.cardPrice", Lean.Json.arr casesCardPrice.toArray),
    ("Tariff.cardDrift", Lean.Json.arr casesCardDrift.toArray),
    ("Tariff.batchTotal", Lean.Json.arr casesBatchTotal.toArray),
    ("Tariff.firstRefused", Lean.Json.arr casesFirstRefused.toArray),
    ("Tariff.pricedCount", Lean.Json.arr casesPricedCount.toArray),
    ("Tariff.tooHeavy", Lean.Json.arr casesTooHeavy.toArray),
    ("Tariff.bracketCount", Lean.Json.arr casesBracketCount.toArray),
    ("Tariff.zoneCount", Lean.Json.arr casesZoneCount.toArray),
    ("Tariff.maxGrams", Lean.Json.arr casesMaxGrams.toArray),
    ("Currency.minorUnits", Lean.Json.arr casesMinorUnits.toArray),
    ("Currency.convert", Lean.Json.arr casesConvert.toArray),
    ("Currency.roundTripDrift", Lean.Json.arr casesRoundTripDrift.toArray),
    ("Currency.crossRate", Lean.Json.arr casesCrossRate.toArray),
    ("Currency.format", Lean.Json.arr casesFormat.toArray),
    ("Currency.isWhole", Lean.Json.arr casesIsWhole.toArray),
    ("Currency.totalUsdCents", Lean.Json.arr casesTotalUsdCents.toArray),
    ("Currency.currencyCount", Lean.Json.arr casesCurrencyCount.toArray),
    ("Currency.sameMinor", Lean.Json.arr casesSameMinor.toArray)
  ]).compress
