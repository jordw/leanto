import Leanto

/-!
# Refunds: a workflow with effects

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

A call whose answer is lost may have refunded all the same. If the retries
don't tell, the outcome is `unsettled`, never "not refunded". The host keeps
the request, holds other refunds of that payment, and runs `reconcile` later,
when no call can still be under way: it asks the provider what became of the
refund, and records it or says that there was none.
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
  `refundedCents`), in one transaction, and once: a `refundId` that is
  recorded already changes nothing. -/
  | recordRefund (refundId : String) (paymentId : String) (amountCents : Nat) (providerRef : String)
  /-- HTTP: `GET /refunds?key=...`, the refund made with this key, if any. -/
  | findRefund (idempotencyKey : String)
  /-- Email the customer. -/
  | notify (customer : String) (message : String)
  deriving Repr, BEq, Inhabited, EncodeJson, DecodeJson

/-- What the provider said, as the host reads its HTTP response. -/
@[leanto] inductive ProviderResult where
  /-- 2xx: refunded; `ref` is the provider's id for it. -/
  | accepted (ref : String)
  /-- 4xx: refused for good (`reason` from the body). -/
  | declined (reason : String)
  /-- 5xx, a timeout, no connection: worth trying again. It may have refunded. -/
  | unavailable
  deriving Repr, BEq, Inhabited, EncodeJson, DecodeJson

/-- What the provider has under an idempotency key. -/
@[leanto] inductive Lookup where
  | found (ref : String)
  /-- It answered, and there is no such refund. -/
  | absent
  /-- No answer. -/
  | unavailable
  deriving Repr, BEq, Inhabited, EncodeJson, DecodeJson

/-- The host's answer to a `Request`, one constructor per request. -/
@[leanto] inductive Response where
  | payment (payment : Option Payment)
  | provider (result : ProviderResult)
  | timerFired
  | recorded
  | lookup (result : Lookup)
  | notified
  deriving Repr, BEq, Inhabited, EncodeJson, DecodeJson

@[leanto] inductive Outcome where
  | refunded (providerRef : String)
  /-- Refused before the provider was asked, or declined by it. -/
  | rejected (reason : String)
  /-- Nothing was refunded: something else was wrong before the provider was
  asked, or it has no such refund (`reconcile`). -/
  | failed (reason : String)
  /-- The refund may have been made, and isn't known to be recorded: run
  `reconcile` later. -/
  | unsettled (reason : String)
  deriving Repr, BEq, Inhabited, EncodeJson, DecodeJson

/-- What the workflow is waiting for. -/
@[leanto] inductive Waiting where
  | payment
  /-- The provider's answer to attempt `attempt` (from 0). -/
  | provider (attempt : Nat)
  /-- The timer after attempt `attempt` failed. -/
  | backoff (attempt : Nat)
  | record (providerRef : String)
  /-- `reconcile`: the payment, for its customer. -/
  | reconcile
  /-- `reconcile`: what the provider has. -/
  | lookup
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
    | .unsettled _ => s!"We are still checking whether your refund for payment {s.request.paymentId} went through, and will write again."
  .await { s with waiting := .notify o } (.notify s.customer msg)

@[leanto] def start (r : RefundRequest) : Step State Request Outcome :=
  if r.amountCents == 0 then .done (.rejected "the amount must be positive")
  else .await { request := r, customer := "", waiting := .payment } (.loadPayment r.paymentId)

/-- Settle a refund whose outcome was `unsettled`: `r` is its request, unchanged. -/
@[leanto] def reconcile (r : RefundRequest) : Step State Request Outcome :=
  .await { request := r, customer := "", waiting := .reconcile } (.loadPayment r.paymentId)

def record (s : State) (ref : String) : Step State Request Outcome :=
  .await { s with waiting := .record ref }
    (.recordRefund s.request.refundId s.request.paymentId s.request.amountCents ref)

/-- The outcome when the host answers with another kind of response than it was asked for. -/
def wrongKind (w : Waiting) : Outcome :=
  let why := "the host answered with the wrong kind of response"
  match w with
  -- nothing was asked of the provider yet
  | .payment => .failed why
  -- only the email is in doubt
  | .notify o => o
  | _ => .unsettled why

@[leanto] def resume (s : State) (r : Response) : Step State Request Outcome :=
  match s.waiting, r with
  | .payment, .payment none => .done (.rejected s!"no payment {s.request.paymentId}")
  | .payment, .payment (some p) =>
    if p.id != s.request.paymentId then .done (.failed s!"asked for payment {s.request.paymentId}, got {p.id}")
    else if s.request.amountCents > refundable p then
      .done (.rejected s!"at most {refundable p} cents of payment {p.id} can be refunded")
    else callProvider { s with customer := p.customer } 0
  | .provider _, .provider (.accepted ref) => record s ref
  | .provider n, .provider (.declined why) =>
    -- an error on a retry says nothing of the call before it, whose answer was lost
    if n == 0 then finish s (.rejected s!"the provider declined: {why}")
    else finish s (.unsettled s!"the provider declined a retry: {why}")
  | .provider n, .provider .unavailable =>
    if n + 1 < maxAttempts then .await { s with waiting := .backoff n } (.sleep (backoffMs n))
    else finish s (.unsettled s!"the provider was unavailable {maxAttempts} times")
  | .backoff n, .timerFired => callProvider s (n + 1)
  | .record ref, .recorded => finish s (.refunded ref)
  | .reconcile, .payment none => .done (.unsettled s!"no payment {s.request.paymentId}")
  | .reconcile, .payment (some p) =>
    if p.id != s.request.paymentId then .done (.unsettled s!"asked for payment {s.request.paymentId}, got {p.id}")
    else .await { s with customer := p.customer, waiting := .lookup } (.findRefund s.request.refundId)
  | .lookup, .lookup (.found ref) => record s ref
  | .lookup, .lookup .absent => finish s (.failed "the provider has no such refund")
  -- (the customer was told that we are checking)
  | .lookup, .lookup .unavailable => .done (.unsettled "the provider was unavailable")
  | .notify o, .notified => .done o
  | w, _ => .done (wrongKind w)

/-- The workflow, for Lean (vectors, proofs). -/
def workflow : Workflow RefundRequest State Request Response Outcome := { start, resume }

/-- `reconcile`, as a workflow. -/
def reconciliation : Workflow RefundRequest State Request Response Outcome := { start := reconcile, resume }

end Refund
