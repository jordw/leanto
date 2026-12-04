import Leanto

/-!
# Refunds: a workflow with effects (docs/design.md §3.7)

A customer asks for (part of) a payment back. The workflow loads the
payment, checks the amount, asks the payment provider for the refund over
HTTP (retrying with backoff when the provider is unavailable), records the
refund in the database, and tells the customer.

It performs none of this itself. `start` and `resume` return a `Step`: the
next `Request` for the host to perform, with the `State` to resume from, or
the `Outcome`. The host performs the request (a database read or write, an
HTTP call, a timer, an email) and calls `resume` with the `Response`.

Every call to the provider for one refund carries the same idempotency key
(the refund's id), so a retry after a timeout can never refund twice; and
there are at most `maxAttempts` calls (Proofs/Refund.lean).
-/

namespace Refund
open Leanto

/-- A payment, as the database holds it. -/
@[leanto] structure Payment where
  id : String
  customer : String
  amountCents : Nat
  /-- Refunded so far. -/
  refundedCents : Nat
  deriving Repr, BEq, Inhabited, EncodeJson, DecodeJson

/-- What support asks for. `refundId` is ours: the provider's idempotency key. -/
@[leanto] structure RefundRequest where
  refundId : String
  paymentId : String
  amountCents : Nat
  reason : String
  deriving Repr, BEq, Inhabited, EncodeJson, DecodeJson

/-- The effects the workflow asks the host for. -/
@[leanto] inductive Request where
  /-- Database read: the payment. -/
  | loadPayment (paymentId : String)
  /-- HTTP: `POST /refunds` at the payment provider. -/
  | providerRefund (paymentId : String) (amountCents : Nat) (idempotencyKey : String)
  /-- Timer: resume after `ms` milliseconds. -/
  | sleep (ms : Nat)
  /-- Database write: record the refund (and add it to the payment's
  `refundedCents`), in one transaction. -/
  | recordRefund (refundId : String) (paymentId : String) (amountCents : Nat) (providerRef : String)
  /-- Email the customer. -/
  | notify (customer : String) (message : String)
  deriving Repr, BEq, Inhabited, EncodeJson, DecodeJson

/-- What the provider said, as the host reads its HTTP response. -/
@[leanto] inductive ProviderResult where
  /-- 2xx: refunded; `ref` is the provider's id for it. -/
  | accepted (ref : String)
  /-- 4xx: refused for good (`reason` from the body). -/
  | declined (reason : String)
  /-- 5xx, a timeout, no connection: worth trying again. -/
  | unavailable
  deriving Repr, BEq, Inhabited, EncodeJson, DecodeJson

/-- The host's answer to a `Request`, one constructor per request. -/
@[leanto] inductive Response where
  | payment (payment : Option Payment)
  | provider (result : ProviderResult)
  | timerFired
  | recorded
  | notified
  deriving Repr, BEq, Inhabited, EncodeJson, DecodeJson

@[leanto] inductive Outcome where
  | refunded (providerRef : String)
  /-- Refused before the provider was asked, or declined by it. -/
  | rejected (reason : String)
  /-- The provider stayed unavailable: nothing was refunded. -/
  | failed (reason : String)
  deriving Repr, BEq, Inhabited, EncodeJson, DecodeJson

/-- What the workflow is waiting for. -/
@[leanto] inductive Waiting where
  | payment
  /-- The provider's answer to attempt `attempt` (from 0). -/
  | provider (attempt : Nat)
  /-- The timer after attempt `attempt` failed. -/
  | backoff (attempt : Nat)
  | record (providerRef : String)
  /-- The email; then the workflow ends with `outcome`. -/
  | notify (outcome : Outcome)
  deriving Repr, BEq, Inhabited, EncodeJson, DecodeJson

@[leanto] structure State where
  request : RefundRequest
  /-- Known once the payment is loaded. -/
  customer : String
  waiting : Waiting
  deriving Repr, BEq, Inhabited, EncodeJson, DecodeJson

/-- A call to the payment provider (for specs and proofs). -/
def Request.isProviderCall : Request → Bool
  | .providerRefund .. => true
  | _ => false

/-- Calls to the provider for one refund, at most. -/
def maxAttempts : Nat := 3

/-- The wait after attempt `n` failed: 1 s, 2 s, 4 s, ... -/
def backoffMs (n : Nat) : Nat := 1000 * 2 ^ n

def refundable (p : Payment) : Nat := p.amountCents - p.refundedCents

def callProvider (s : State) (n : Nat) : Step State Request Outcome :=
  .await { s with waiting := .provider n }
    (.providerRefund s.request.paymentId s.request.amountCents s.request.refundId)

/-- Tell the customer, then end with `o`. -/
def finish (s : State) (o : Outcome) : Step State Request Outcome :=
  let msg := match o with
    | .refunded _ => s!"We refunded {s.request.amountCents} cents of payment {s.request.paymentId}."
    | .rejected why => s!"We could not refund payment {s.request.paymentId}: {why}."
    | .failed _ => s!"Your refund for payment {s.request.paymentId} could not be issued yet; support will contact you."
  .await { s with waiting := .notify o } (.notify s.customer msg)

@[leanto] def start (r : RefundRequest) : Step State Request Outcome :=
  if r.amountCents == 0 then .done (.rejected "the amount must be positive")
  else .await { request := r, customer := "", waiting := .payment } (.loadPayment r.paymentId)

@[leanto] def resume (s : State) (r : Response) : Step State Request Outcome :=
  match s.waiting, r with
  | .payment, .payment none => .done (.rejected s!"no payment {s.request.paymentId}")
  | .payment, .payment (some p) =>
    if p.id != s.request.paymentId then .done (.failed s!"asked for payment {s.request.paymentId}, got {p.id}")
    else if s.request.amountCents > refundable p then
      .done (.rejected s!"at most {refundable p} cents of payment {p.id} can be refunded")
    else callProvider { s with customer := p.customer } 0
  | .provider _, .provider (.accepted ref) =>
    .await { s with waiting := .record ref }
      (.recordRefund s.request.refundId s.request.paymentId s.request.amountCents ref)
  | .provider _, .provider (.declined why) => finish s (.rejected s!"the provider declined: {why}")
  | .provider n, .provider .unavailable =>
    if n + 1 < maxAttempts then .await { s with waiting := .backoff n } (.sleep (backoffMs n))
    else finish s (.failed s!"the provider was unavailable {maxAttempts} times")
  | .backoff n, .timerFired => callProvider s (n + 1)
  | .record ref, .recorded => finish s (.refunded ref)
  | .notify o, .notified => .done o
  | _, _ => .done (.failed "the host answered with the wrong kind of response")

/-- The workflow, for Lean (vectors, proofs, `leanto replay`) and for the
generated trace recorder (`workflowRecorder` in TypeScript). -/
@[leanto] def workflow : Workflow RefundRequest State Request Response Outcome := { start, resume }

end Refund
