import Refund

/-!
# What the refund workflow promises

The statements a reviewer reads instead of the code, for every sequence of
responses the database, the provider, the clock and the mail server give, in
whatever order (including answers of the wrong kind). Proofs are in
`Proofs/`; `leanto check Specs Proofs` pairs them up.

Assumptions: none beyond the workflow itself; the host performs the requests
it is given and resumes the workflow with each answer. Several refunds of one
payment racing are out of scope (the host serializes them per payment).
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

end Refund.Spec
