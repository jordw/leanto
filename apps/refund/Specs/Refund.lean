import Refund

/-!
# What the refund workflow promises

The statements a reviewer reads instead of the code, for every sequence of
responses the database, the provider, the clock and the mail server give, in
whatever order (including answers of the wrong kind). Proofs are in
`Proofs/`; `leanto check Specs Proofs` pairs them up.

Assumptions: the host performs the requests it is given and resumes the
workflow with each answer. Several refunds of one payment racing are out of
scope (the host serializes them per payment).

A call to the provider whose answer is lost may have refunded. The workflow
never reports such a refund as not made, if a provider's `declined` to a first
call means that that call refunded nothing, and `absent` that no call will still
do so: the host runs `reconcile` only when none can be under way.
-/

namespace Refund.Spec
open Leanto Refund

/-- Every call to the payment provider is for the requested payment and
amount, and carries the refund's id as its idempotency key: retrying after
a timeout cannot refund twice. -/
def providerCallsIdempotent : Prop :=
  ∀ (input : RefundRequest) (responses : List Response) p a k,
    .providerRefund p a k ∈ workflow.requests input responses →
      p = input.paymentId ∧ a = input.amountCents ∧ k = input.refundId

/-- At most `maxAttempts` calls to the provider per refund, whatever it
answers. -/
def providerCallsBounded : Prop :=
  ∀ (input : RefundRequest) (responses : List Response),
    ((workflow.requests input responses).filter Request.isProviderCall).length ≤ maxAttempts

/-- What was asked of the host, each with its answer. -/
def exchanges (w : Workflow RefundRequest State Request Response Outcome) (input : RefundRequest) (responses : List Response) :
    List (Request × Response) :=
  (w.requests input responses).zip responses

/-- The run is over, with the outcome `o`. -/
def EndsWith (w : Workflow RefundRequest State Request Response Outcome) (input : RefundRequest) (responses : List Response) (o : Outcome) : Prop :=
  (w.steps input responses).getLast? = some (.done o)

/-- The outcome says that no money went back. -/
def SaysNotRefunded (o : Outcome) : Prop :=
  (∃ why, o = .rejected why) ∨ (∃ why, o = .failed why)

/-- "Not refunded" is said only if the provider declined every call there was:
none was accepted, and no answer was lost. -/
def notRefundedMeansDeclined : Prop :=
  ∀ (input : RefundRequest) (responses : List Response) (o : Outcome),
    EndsWith workflow input responses o → SaysNotRefunded o →
      ∀ q r, (q, r) ∈ exchanges workflow input responses → q.isProviderCall = true →
        ∃ why, r = .provider (.declined why)

/-- Reconciling says "not refunded" only if the provider answered that it has
no refund with this one's id. -/
def reconciledMeansAbsent : Prop :=
  ∀ (input : RefundRequest) (responses : List Response) (o : Outcome),
    EndsWith reconciliation input responses o → SaysNotRefunded o →
      (.findRefund input.refundId, .lookup .absent) ∈ exchanges reconciliation input responses

/-- "Refunded" is said only once the refund is recorded, for the payment and
the amount asked for, under the provider's id for it. -/
def refundedMeansRecorded : Prop :=
  ∀ (input : RefundRequest) (responses : List Response) (ref : String), ∀ w ∈ [workflow, reconciliation],
    EndsWith w input responses (.refunded ref) →
      (.recordRefund input.refundId input.paymentId input.amountCents ref, .recorded) ∈ exchanges w input responses

/-- Reconciling never asks the provider to refund. -/
def reconcilingOnlyAsks : Prop :=
  ∀ (input : RefundRequest) (responses : List Response),
    ∀ q ∈ reconciliation.requests input responses, q.isProviderCall = false

end Refund.Spec
