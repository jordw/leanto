import Leanto
import Std.Data.HashMap
import Std.Data.TreeMap

/-! # Rates: the parcel tariff (hard corpus, program 21)

A parcel's price is a base charge for its weight bracket, times a zone
multiplier, plus a surcharge for the service. The tariff sheet has three
tables, and each has its own shape:

* **Weight brackets** are ordered by their upper limit (grams), in a
  `TreeMap`, so the bracket of a weight is the first limit at or above it.
  A parcel above the last limit is not carried (`none`), never priced at the
  top bracket.
* **Zone multipliers** are per destination zone, in basis points (10000 is
  1.0), in a `HashMap`. An unknown zone is refused, not priced at 1.0.
* **Service surcharges** are per service, in cents, in a list: a service the
  sheet does not name has no surcharge and is refused.

Rounding: the zone-adjusted charge is rounded half-up to a whole cent, once, at
the end; the surcharge is added after rounding, so it is never rounded away.

A quote is the price for one parcel. A batch quote prices many parcels, skipping
none: one refused parcel refuses the batch, and the refusal names the parcel.
-/

namespace Tariff

open Std

/-- The base charge per weight bracket, by the bracket's upper limit in grams. -/
def brackets : TreeMap Nat Nat :=
  TreeMap.ofList ([(500, 350), (1000, 480), (2000, 640), (5000, 1020), (10000, 1590),
    (20000, 2480), (30000, 3290)] : List (Nat × Nat))

/-- The zone multipliers, in basis points. -/
def zones : HashMap String Nat :=
  HashMap.ofList [("local", 10000), ("regional", 12500), ("national", 16000),
    ("remote", 21000)]

/-- The service surcharges, in cents. -/
def services : List (String × Nat) := [("standard", 0), ("express", 900), ("signed", 250)]

/-- The base charge for a weight: the first bracket whose limit is at or above
the weight. `none` above the largest limit. -/
@[leanto] def baseFor (grams : Nat) : Option Nat :=
  (brackets.toList.find? fun p => grams ≤ p.1).map (·.2)

/-- The limit of a weight's bracket, if it has one. -/
@[leanto] def bracketLimit (grams : Nat) : Option Nat :=
  (brackets.toList.find? fun p => grams ≤ p.1).map (·.1)

/-- The multiplier of a zone, in basis points, if the sheet has the zone. -/
@[leanto] def zoneBp (zone : String) : Option Nat := zones.get? zone

/-- The surcharge of a service, in cents, if the sheet names the service. -/
@[leanto] def surchargeOf (service : String) : Option Nat :=
  (services.find? fun p => p.1 == service).map (·.2)

/-- The zone-adjusted charge: base times multiplier, rounded half-up to a cent. -/
def adjusted (base bp : Nat) : Nat := (base * bp + 5000) / 10000

/-- The price of one parcel: the zone-adjusted base plus the service surcharge.
`none` if the weight is above the largest bracket, the zone is unknown, or the
service is unknown. -/
@[leanto] def price (grams : Nat) (zone service : String) : Option Nat := do
  let base ← baseFor grams
  let bp ← zoneBp zone
  let extra ← surchargeOf service
  pure (adjusted base bp + extra)

/-- The price of a parcel without its surcharge (the standard service). -/
@[leanto] def priceStandard (grams : Nat) (zone : String) : Option Nat :=
  price grams zone "standard"

/-- The price of a parcel's weight class, by the zone, for the rate card: the
base is rounded to the card's cents before the multiplier, which is how the old
card was printed. -/
@[leanto] def cardPrice (grams : Nat) (zone : String) : Option Nat := do
  let base ← baseFor grams
  let bp ← zoneBp zone
  pure ((base + 4) / 5 * 5 * bp / 10000)

/-- The difference between the current price and the rate card's, for one parcel
(current minus card), as a signed number of cents. -/
@[leanto] def cardDrift (grams : Nat) (zone : String) : Option Int := do
  let cur ← priceStandard grams zone
  let card ← cardPrice grams zone
  pure ((cur : Int) - (card : Int))

/-- One parcel of a batch: its weight, zone and service. -/
structure Item where
  grams : Nat
  zone : String
  service : String
  deriving Repr

/-- The total of a batch of parcels, each priced; `none` if any parcel is
refused. -/
@[leanto] def batchTotal (items : List (Nat × String × String)) : Option Nat :=
  items.foldl (fun acc (g, z, s) => do
    let t ← acc
    let p ← price g z s
    pure (t + p)) (some 0)

/-- The index (0-based) of the first parcel of a batch that is refused, or none
when every parcel is priced. -/
@[leanto] def firstRefused (items : List (Nat × String × String)) : Option Nat :=
  let rec go : List (Nat × String × String) → Nat → Option Nat
    | [], _ => none
    | (g, z, s) :: rest, i =>
      match price g z s with
      | some _ => go rest (i + 1)
      | none => some i
  go items 0

/-- The number of parcels in a batch that can be priced. -/
@[leanto] def pricedCount (items : List (Nat × String × String)) : Nat :=
  (items.filter fun (g, z, s) => (price g z s).isSome).length

/-- The bracket count of the sheet: how many weight classes it prices. -/
@[leanto] def bracketCount : Nat := brackets.size

/-- The zone count of the sheet. -/
@[leanto] def zoneCount : Nat := zones.size

/-- The heaviest weight the sheet carries. -/
@[leanto] def maxGrams : Nat :=
  (brackets.toList.map (·.1)).foldl max 0

/-- Whether a parcel is above the sheet's maximum weight. -/
@[leanto] def tooHeavy (grams : Nat) : Bool := grams > maxGrams

end Tariff
