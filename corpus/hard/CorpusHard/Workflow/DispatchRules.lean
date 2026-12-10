import Leanto

/-! # Workflow: carrier and service rules for dispatch (hard corpus, program 20, second module)

The dispatch workflow asks the warehouse's rules three questions: which carrier
a parcel goes with, how long an approval may wait, and what the parcel's
service-level promise is. The answers depend on weight and speed only, so they
are pure functions here, and the workflow calls them.

Carrier bands (grams, inclusive upper bound):

* up to 2000 g: `parcel-post`;
* up to 30000 g: `courier`;
* above that: `freight`;
* an express parcel goes with `express` whatever its weight, if it is under
  30000 g; a heavier express parcel is `freight-express`.

The fallback carrier is `parcel-post`, the cheapest national service. It takes
parcels up to 2000 g only: a heavier parcel that falls back is booked with it
anyway, and the carrier's refusal holds the parcel (`no-carrier`). An express
parcel that falls back loses its express promise (below), and the operations
board says so.

Service promise, in hours from the booking: express 24, courier 72,
parcel-post 120, freight 168.
-/

namespace DispatchRules

/-- The carrier a parcel goes with, from its weight in grams and its speed. -/
@[leanto] def carrierFor (weightGrams : Nat) (express : Bool) : String :=
  if express then
    (if weightGrams ≤ 30000 then "express" else "freight-express")
  else if weightGrams ≤ 2000 then "parcel-post"
  else if weightGrams ≤ 30000 then "courier"
  else "freight"

/-- The carrier a fallback booking uses. -/
@[leanto] def fallbackCarrier : String := "parcel-post"

/-- How many hours a manager has to approve an express parcel. -/
@[leanto] def approvalHours : Nat := 24

/-- The service promise of a carrier, in hours from the booking. An unknown
carrier promises nothing (0). -/
@[leanto] def promiseHours (carrier : String) : Nat :=
  match carrier with
  | "express" => 24
  | "courier" => 72
  | "parcel-post" => 120
  | "freight" => 168
  | "freight-express" => 48
  | _ => 0

/-- Whether a parcel needs a manager's approval before it is labelled. -/
@[leanto] def needsApproval (express : Bool) : Bool := express

/-- Whether a parcel's booking is the fallback: its carrier is the fallback
one, and it is not the carrier its weight and speed call for. -/
@[leanto] def isFallback (weightGrams : Nat) (express : Bool) (carrier : String) : Bool :=
  carrier == fallbackCarrier && carrierFor weightGrams express != fallbackCarrier

/-- The hours a parcel is promised once it is booked with `carrier`, after the
approval wait if it is express. -/
@[leanto] def deadlineHours (carrier : String) (express : Bool) : Nat :=
  promiseHours carrier + (if express then approvalHours else 0)

/-- Whether a carrier takes a parcel of this weight, by the bands above. -/
@[leanto] def accepts (carrier : String) (weightGrams : Nat) : Bool :=
  match carrier with
  | "parcel-post" => weightGrams ≤ 2000
  | "courier" => weightGrams ≤ 30000
  | "express" => weightGrams ≤ 30000
  | "freight" => true
  | "freight-express" => true
  | _ => false

/-- Whether the carrier a parcel is booked with is one that accepts its weight. -/
@[leanto] def bookingOk (weightGrams : Nat) (express : Bool) : Bool :=
  accepts (carrierFor weightGrams express) weightGrams

end DispatchRules
