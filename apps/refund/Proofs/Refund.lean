import Specs.Refund
import Proofs.Settled
import Leanto.Specs

/-!
# What the refund workflow promises, for every sequence of responses

Whatever the database, the provider, the clock and the mail server answer,
in whatever order (including answers of the wrong kind):

* `provider_calls_idempotent`: every call to the provider is for the
  requested payment and amount and carries the refund's id as its
  idempotency key, so a retry can never refund twice;
* `provider_calls_le`: there are at most `maxAttempts` calls to the
  provider in a run.

They prove `Refund.Spec.providerCallsIdempotent` and
`Refund.Spec.providerCallsBounded` (Specs/Refund.lean); the others are proved
in Settled.lean.
-/

namespace Refund.Proofs
open Leanto Refund

/-- The step makes a call to the provider. -/
def callsProvider : Step State Request Outcome → Bool
  | .await _ q => Request.isProviderCall q
  | .done _ => false

/-- Every step of the run for `input`: its state keeps `input`, and a call
to the provider is for `input`'s payment and amount, keyed by its id. -/
def ForInput (input : RefundRequest) : Step State Request Outcome → Prop
  | .await st q => st.request = input ∧
      ∀ p a k, q = .providerRefund p a k → p = input.paymentId ∧ a = input.amountCents ∧ k = input.refundId
  | .done _ => True

theorem resume_forInput (input : RefundRequest) (st : State) (q : Request) (r : Response)
    (h : ForInput input (.await st q)) : ForInput input (resume st r) := by
  obtain ⟨hreq, -⟩ := h
  unfold resume
  split <;> (try split) <;> (try split) <;>
    simp_all [ForInput, callProvider, finish, record]

theorem provider_calls_idempotent (input : RefundRequest) (responses : List Response) :
    ∀ p a k, .providerRefund p a k ∈ workflow.requests input responses →
      p = input.paymentId ∧ a = input.amountCents ∧ k = input.refundId := by
  have hall := workflow.steps_invariant (ForInput input) input
    (by simp only [workflow, start]; split <;> simp [ForInput])
    (fun st q r h => resume_forInput input st q r h) responses
  intro p a k hmem
  simp only [Workflow.requests, List.mem_filterMap] at hmem
  obtain ⟨s, hs, hq⟩ := hmem
  cases s with
  | await st q =>
    simp at hq; subst hq
    exact (hall _ hs).2 p a k rfl
  | done _ => simp at hq

/-- The states the workflow is in, with what it asks for in each. -/
def Inv : Step State Request Outcome → Prop
  | .await st q => match st.waiting with
    | .provider n => n < maxAttempts ∧ Request.isProviderCall q = true
    | .backoff n => n + 1 < maxAttempts ∧ Request.isProviderCall q = false
    | _ => Request.isProviderCall q = false
  | .done _ => True

/-- Calls to the provider still possible from a step, counting its own. -/
def budget : Step State Request Outcome → Nat
  | .await st _ => match st.waiting with
    | .payment => maxAttempts
    | .provider n => maxAttempts - n
    | .backoff n => maxAttempts - (n + 1)
    | _ => 0
  | .done _ => 0

theorem resume_inv (st : State) (q : Request) (r : Response) (h : Inv (.await st q)) :
    Inv (resume st r) ∧
      (if callsProvider (.await st q) then 1 else 0) + budget (resume st r) ≤ budget (.await st q) := by
  obtain ⟨req, cust, w⟩ := st
  cases w <;> simp only [Inv, maxAttempts] at h
  case provider n =>
    obtain ⟨hn, hq⟩ := h
    have hb : 1 ≤ 3 - n := by omega
    cases r <;> simp only [resume, callProvider, finish, record] <;> (repeat' split) <;>
      simp_all [Inv, budget, callsProvider, Request.isProviderCall, maxAttempts] <;> omega
  all_goals
    cases r <;> simp only [resume, callProvider, finish, record] <;> (repeat' split) <;>
      simp_all [Inv, budget, callsProvider, Request.isProviderCall, maxAttempts] <;> omega

theorem provider_calls_le (input : RefundRequest) (responses : List Response) :
    ((workflow.requests input responses).filter Request.isProviderCall).length ≤ maxAttempts := by
  have h := workflow.countP_stepsFrom_le callsProvider budget Inv
    (fun st q r h => (resume_inv st q r h).1)
    (by intro s hs; cases s with
      | await st q =>
        obtain ⟨req, cust, w⟩ := st
        cases w <;> cases q <;> simp_all [Inv, budget, callsProvider, Request.isProviderCall, maxAttempts] <;> omega
      | done _ => simp [callsProvider])
    (fun st q r h => (resume_inv st q r h).2) responses (workflow.start input)
    (by simp only [workflow, start]; split <;> simp [Inv, Request.isProviderCall])
  have hb : budget (workflow.start input) ≤ maxAttempts := by
    simp only [workflow, start]; split <;> simp [budget]
  have : ((workflow.requests input responses).filter Request.isProviderCall).length =
      (workflow.steps input responses).countP callsProvider := by
    simp only [Workflow.requests, Workflow.steps]
    generalize workflow.stepsFrom (workflow.start input) responses = ss
    induction ss with
    | nil => rfl
    | cons s ss ih =>
      cases s with
      | await st q => cases h : Request.isProviderCall q <;> simp_all [callsProvider]
      | done _ => simp_all [callsProvider]
  simp only [Workflow.steps] at this
  omega

end Refund.Proofs

theorem Refund.providerCallsIdempotent : Refund.Spec.providerCallsIdempotent :=
  Refund.Proofs.provider_calls_idempotent

theorem Refund.providerCallsBounded : Refund.Spec.providerCallsBounded :=
  Refund.Proofs.provider_calls_le

/- `lake build` fails unless every spec in `Specs/` is proved and no theorem
in `Proofs/` uses `sorryAx` or a non-standard axiom. -/
#leanto_check_specs Specs Proofs
