import Leanto
import CorpusHard.Workflow.DispatchRules

/-! # Workflow: parcel dispatch with approval (hard corpus, program 20)

A parcel leaves the warehouse in four steps: a carrier is reserved, an express
parcel waits for a manager's approval, a label is printed, and the parcel is
handed over. The effects are the host's: the carrier API, the approval queue,
the label printer and the timer. The workflow decides what happens next.

Business rules (the carrier and service-level rules are in `DispatchRules`):

* **One fallback carrier.** If the carrier refuses the reservation, the
  workflow tries the fallback carrier once. A second refusal holds the parcel.
* **Express needs approval.** An express parcel waits for a manager. The
  approval waits 24 hours; a timeout holds the parcel, it does not approve it.
  A refusal holds it too, with the reason `refused`.
* **A held parcel is never shipped silently.** `held` names its reason, so the
  operations board can show it.
* **Labels come last.** A label is printed only after the carrier is booked
  (and approved, if express), so a label never names a booking that does not
  exist.
* **A stray response** (an approval answered for a carrier request) holds the
  parcel as `unexpected`; the workflow never picks an interpretation for it.
-/

namespace Dispatch

open Leanto

/-- The parcel to send. -/
@[leanto] structure Parcel where
  id : String
  weightGrams : Nat
  express : Bool
  deriving Repr, BEq, Inhabited, EncodeJson, DecodeJson

/-- The approval decision from the manager's queue. -/
@[leanto] inductive Decision where
  | granted
  | refused
  | timeout
  deriving Repr, BEq, Inhabited, EncodeJson, DecodeJson

/-- The effects the workflow asks the host for. -/
@[leanto] inductive Request where
  /-- HTTP: book a carrier for the parcel. -/
  | book (id : String) (carrier : String)
  /-- Queue: ask a manager to approve an express parcel, within `hours`. -/
  | approve (id : String) (hours : Nat)
  /-- Printer: print the label for the booking. -/
  | label (id : String) (carrier : String)
  /-- Timer: resume after `ms` milliseconds. -/
  | wait (ms : Nat)
  deriving Repr, BEq, Inhabited, EncodeJson, DecodeJson

/-- What the host reports back. -/
@[leanto] inductive Response where
  /-- The carrier's answer to `book`. -/
  | booked (ok : Bool)
  /-- The manager's decision to `approve`. -/
  | decided (decision : Decision)
  /-- The printer's answer to `label`: the tracking number. -/
  | printed (tracking : String)
  /-- The timer fired. -/
  | fired
  deriving Repr, BEq, Inhabited, EncodeJson, DecodeJson

/-- Where the workflow is between two requests. -/
@[leanto] inductive Phase where
  | booking (fallback : Bool)
  | approving
  | printing (carrier : String)
  | waiting (carrier : String)
  deriving Repr, BEq, Inhabited, EncodeJson, DecodeJson

/-- The state the host stores between requests. -/
@[leanto] structure State where
  id : String
  express : Bool
  weightGrams : Nat
  phase : Phase
  deriving Repr, BEq, Inhabited, EncodeJson, DecodeJson

/-- How the workflow ended. -/
@[leanto] inductive Outcome where
  /-- Handed over to the carrier, under this tracking number. -/
  | dispatched (id : String) (carrier : String) (tracking : String)
  /-- Held for a person; the reason is shown on the operations board. -/
  | held (id : String) (reason : String)
  /-- A response the workflow did not ask for. -/
  | unexpected (id : String)
  deriving Repr, BEq, Inhabited, EncodeJson, DecodeJson

/-- The request for a booking with a carrier, from the phase it is in. -/
def bookingStep (s : State) (fallback : Bool) : Step State Request Outcome :=
  let carrier := if fallback then DispatchRules.fallbackCarrier else DispatchRules.carrierFor s.weightGrams s.express
  .await { s with phase := .booking fallback } (.book s.id carrier)

/-- The step after a booking answer. -/
def afterBooking (s : State) (fallback : Bool) (ok : Bool) : Step State Request Outcome :=
  let carrier := if fallback then DispatchRules.fallbackCarrier else DispatchRules.carrierFor s.weightGrams s.express
  if ok then
    if s.express then .await { s with phase := .approving } (.approve s.id DispatchRules.approvalHours)
    else .await { s with phase := .printing carrier } (.label s.id carrier)
  else if !fallback then bookingStep s true
  else .done (.held s.id "no-carrier")

/-- The first request: book the carrier the parcel's weight and speed call for. -/
@[leanto] def start (p : Parcel) : Step State Request Outcome :=
  let s : State := { id := p.id, express := p.express, weightGrams := p.weightGrams, phase := .booking false }
  bookingStep s false

/-- The workflow's next step, given the stored state and the host's response. -/
@[leanto] def resume (s : State) (r : Response) : Step State Request Outcome :=
  match s.phase, r with
  | .booking fb, .booked ok => afterBooking s fb ok
  | .approving, .decided .granted =>
    let carrier := DispatchRules.carrierFor s.weightGrams s.express
    .await { s with phase := .printing carrier } (.label s.id carrier)
  | .approving, .decided .refused => .done (.held s.id "refused")
  | .approving, .decided .timeout => .done (.held s.id "approval-timeout")
  | .printing carrier, .printed tracking => .done (.dispatched s.id carrier tracking)
  | _, _ => .done (.unexpected s.id)

/-- The workflow, as the host runs it. -/
@[leanto] def workflow : Workflow Parcel State Request Response Outcome := { start, resume }

/-- A response from a code: 0 booked, 1 refused, 2 granted, 3 refused by a
manager, 4 timed out, 5 printed, 6 timer fired; any other code is a stray
response. The codes stand for what the host reports, in the order the tests
replay them. -/
@[leanto] def responseOf (code : Nat) : Response :=
  match code with
  | 0 => .booked true
  | 1 => .booked false
  | 2 => .decided .granted
  | 3 => .decided .refused
  | 4 => .decided .timeout
  | 5 => .printed "TRK"
  | _ => .fired

/-- The requests the workflow makes for a parcel, given response codes. -/
@[leanto] def requestsFor (p : Parcel) (codes : List Nat) : List Request :=
  Workflow.requests workflow p (codes.map responseOf)

/-- The final outcome for a parcel, given response codes. -/
@[leanto] def outcomeFor (p : Parcel) (codes : List Nat) : Outcome :=
  match (Workflow.steps workflow p (codes.map responseOf)).getLast? with
  | some (.done o) => o
  | _ => .unexpected p.id

/-- The number of requests the host performs, given response codes. -/
@[leanto] def requestCount (p : Parcel) (codes : List Nat) : Nat :=
  (requestsFor p codes).length

/-- The carrier each booking request names, in order, given response codes. -/
@[leanto] def carriersTried (p : Parcel) (codes : List Nat) : List String :=
  (requestsFor p codes).filterMap fun r =>
    match r with
    | .book _ c => some c
    | _ => none

/-- The outcome as a short tag for the operations board. -/
@[leanto] def outcomeTag (p : Parcel) (codes : List Nat) : String :=
  match outcomeFor p codes with
  | .dispatched _ c _ => s!"dispatched:{c}"
  | .held _ reason => s!"held:{reason}"
  | .unexpected _ => "unexpected"

end Dispatch
