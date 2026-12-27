import proposals.Settled
import Leanto.Specs

/-!
# What the refund workflow says of the money is so

The proofs of proposals/Settled.lean: an invariant of each step together with
every request so far and its answer.
-/

namespace Refund.Proofs
open Leanto Refund Refund.Spec

abbrev Exchanges := List (Request × Response)
abbrev Steps := Workflow RefundRequest State Request Response Outcome

/-- What holds of a run's start with no exchange, and is kept by every answer, holds at its end with all of them. -/
theorem ends (w : Steps) (P : Step State Request Outcome → Exchanges → Prop)
    (h : ∀ st q r before, P (.await st q) before → P (w.resume st r) (before ++ [(q, r)])) {input : RefundRequest}
    (h0 : P (w.start input) []) {responses : List Response} {o : Outcome} (he : EndsWith w input responses o) :
    P (.done o) (exchanges w input responses) := by
  have go : ∀ (rs : List Response) (s : Step State Request Outcome) (before : Exchanges), P s before →
      (w.stepsFrom s rs).getLast? = some (.done o) →
      P (.done o) (before ++ ((w.stepsFrom s rs).filterMap fun | .await _ q => some q | .done _ => none).zip rs) := by
    intro rs
    induction rs with
    | nil => intro s before hs hl; cases s <;> simp_all [Workflow.stepsFrom]
    | cons r rs ih =>
      intro s before hs hl
      cases s with
      | done a => simp_all [Workflow.stepsFrom]
      | await st q =>
        have hne : w.stepsFrom (w.resume st r) rs ≠ [] := by
          cases hw : w.resume st r <;> cases rs <;> simp [Workflow.stepsFrom]
        have := ih (w.resume st r) (before ++ [(q, r)]) (h st q r before hs)
          (by simpa [Workflow.stepsFrom, List.getLast?_cons, List.getLast?_eq_some_getLast hne] using hl)
        simpa [Workflow.stepsFrom] using this
  have h := go responses (w.start input) [] h0 he
  have same : w.requests input responses =
      (w.stepsFrom (w.start input) responses).filterMap fun | .await _ q => some q | .done _ => none := by
    unfold Workflow.requests Workflow.steps
    congr 1; funext s; cases s <;> rfl
  rwa [List.nil_append, ← same] at h

/-- Every call to the provider so far was declined. -/
def Declined (xs : Exchanges) : Prop :=
  ∀ q r, (q, r) ∈ xs → q.isProviderCall = true → ∃ why, r = .provider (.declined why)

/-- An outcome that says "not refunded" has only declined calls before it, and before the first call's answer there is none. -/
def Money : Step State Request Outcome → Exchanges → Prop
  | .done o, xs => SaysNotRefunded o → Declined xs
  | .await st q, xs => match st.waiting with
    | .payment => q.isProviderCall = false ∧ Declined xs
    | .provider n => n = 0 → Declined xs
    | .notify o => q.isProviderCall = false ∧ (SaysNotRefunded o → Declined xs)
    -- (these belong to `reconcile`)
    | .reconcile | .lookup => False
    | _ => True

theorem resume_money (st : State) (q : Request) (r : Response) (xs : Exchanges) (h : Money (.await st q) xs) :
    Money (resume st r) (xs ++ [(q, r)]) := by
  obtain ⟨req, cust, w⟩ := st
  cases w <;> cases r <;> simp only [resume, callProvider, finish, record, wrongKind] <;> (repeat' split) <;>
    simp_all [Money, SaysNotRefunded, Declined, Request.isProviderCall] <;> grind

/-- What `reconcile` for `input` is at, and what it knows. -/
def Checking (input : RefundRequest) : Step State Request Outcome → Exchanges → Prop
  | .done o, xs => SaysNotRefunded o → (.findRefund input.refundId, .lookup .absent) ∈ xs
  | .await st q, xs => st.request = input ∧ match st.waiting with
    | .lookup => q = .findRefund input.refundId
    | .notify o => SaysNotRefunded o → (.findRefund input.refundId, .lookup .absent) ∈ xs
    | .payment | .provider _ | .backoff _ => False
    | _ => True

theorem resume_checking (input : RefundRequest) (st : State) (q : Request) (r : Response) (xs : Exchanges)
    (h : Checking input (.await st q) xs) : Checking input (resume st r) (xs ++ [(q, r)]) := by
  obtain ⟨req, cust, w⟩ := st
  cases w <;> cases r <;> simp only [resume, callProvider, finish, record, wrongKind] <;> (repeat' split) <;>
    simp_all [Checking, SaysNotRefunded] <;> grind

/-- "Refunded" comes after the record of it. -/
def Recorded (input : RefundRequest) : Step State Request Outcome → Exchanges → Prop
  | .done o, xs => ∀ ref, o = .refunded ref → (.recordRefund input.refundId input.paymentId input.amountCents ref, .recorded) ∈ xs
  | .await st q, xs => st.request = input ∧ match st.waiting with
    | .record ref => q = .recordRefund input.refundId input.paymentId input.amountCents ref
    | .notify o => ∀ ref, o = .refunded ref → (.recordRefund input.refundId input.paymentId input.amountCents ref, .recorded) ∈ xs
    | _ => True

theorem resume_recorded (input : RefundRequest) (st : State) (q : Request) (r : Response) (xs : Exchanges)
    (h : Recorded input (.await st q) xs) : Recorded input (resume st r) (xs ++ [(q, r)]) := by
  obtain ⟨req, cust, w⟩ := st
  cases w <;> cases r <;> simp only [resume, callProvider, finish, record, wrongKind] <;> (repeat' split) <;>
    simp_all [Recorded] <;> grind

/-- A step of `reconcile`, which asks for no refund. -/
def OnlyAsks : Step State Request Outcome → Prop
  | .await st q => q.isProviderCall = false ∧ match st.waiting with
    | .payment | .provider _ | .backoff _ => False
    | _ => True
  | .done _ => True

theorem resume_onlyAsks (st : State) (q : Request) (r : Response) (h : OnlyAsks (.await st q)) : OnlyAsks (resume st r) := by
  obtain ⟨req, cust, w⟩ := st
  cases w <;> cases r <;> simp only [resume, callProvider, finish, record, wrongKind] <;> (repeat' split) <;>
    simp_all [OnlyAsks, Request.isProviderCall]

end Refund.Proofs

open Refund Refund.Spec Refund.Proofs

theorem Refund.notRefundedMeansDeclined : Refund.Spec.notRefundedMeansDeclined := fun input _ _ he =>
  ends workflow Money resume_money (by
    simp only [workflow, start]; split <;> simp [Money, Declined, Request.isProviderCall]) he

theorem Refund.reconciledMeansAbsent : Refund.Spec.reconciledMeansAbsent := fun input _ _ he =>
  ends reconciliation (Checking input) (resume_checking input) (by simp [reconciliation, reconcile, Checking]) he

theorem Refund.refundedMeansRecorded : Refund.Spec.refundedMeansRecorded := fun input _ ref w hw he => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact ends workflow (Recorded input) (resume_recorded input)
      (by simp only [workflow, start]; split <;> simp [Recorded]) he ref rfl
  · exact ends reconciliation (Recorded input) (resume_recorded input) (by simp [reconciliation, reconcile, Recorded]) he ref rfl

theorem Refund.reconcilingOnlyAsks : Refund.Spec.reconcilingOnlyAsks := fun input responses q hq => by
  have hall := reconciliation.steps_invariant OnlyAsks input (by simp [reconciliation, reconcile, OnlyAsks, Request.isProviderCall])
    resume_onlyAsks responses
  simp only [Leanto.Workflow.requests, List.mem_filterMap] at hq
  obtain ⟨s, hs, hq⟩ := hq
  cases s with
  | await st q' => simp at hq; subst hq; exact (hall _ hs).1
  | done _ => simp at hq

#leanto_check_specs proposals Proofs
