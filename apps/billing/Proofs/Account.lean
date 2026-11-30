import Proofs.Rounding

/-!
# Proofs: accounts (`step`)

The invariants over every event: refunds never exceed payments
(`RefundsOk`) and dunning ends (`DunningOk`), each from a lemma per piece
of `step` (`issue`, `renew`, `retry`, `change`, `setInvoice`); and the
same-day switch back, whose two invoices cancel because tax rounding is
symmetric (`taxOf_neg`).
-/

namespace Billing.Proofs
open Billing Billing.Spec

def InvOk (i : Invoice) : Prop := i.refunded ≤ i.amountPaid ∧ (i.status ≠ .paid → i.refunded = 0)

theorem refundsOk_iff (a : Account) : RefundsOk a ↔ ∀ i ∈ a.invoices, InvOk i := Iff.rfl

theorem build_fresh (number day currency lines coupon tax credit) :
    (buildInvoice number day currency lines coupon tax credit).1.refunded = 0 ∧
    (buildInvoice number day currency lines coupon tax credit).1.amountPaid = 0 := by
  simp [buildInvoice]

theorem issue_invoices (a : Account) (l u) : ∃ inv, (a.issue l u).1.invoices = a.invoices ++ [inv] ∧ inv.refunded = 0 := by
  unfold Account.issue
  exact ⟨_, rfl, (build_fresh ..).1⟩

theorem issue_sub (a : Account) (l u) :
    (a.issue l u).1.sub.status = a.sub.status ∧ (a.issue l u).1.sub.failedAttempts = a.sub.failedAttempts := by
  unfold Account.issue
  simp only
  split <;> (try split) <;> (try split) <;> simp

@[simp] theorem issue_status (a : Account) (l u) : (a.issue l u).1.sub.status = a.sub.status := (issue_sub a l u).1
@[simp] theorem issue_failed (a : Account) (l u) : (a.issue l u).1.sub.failedAttempts = a.sub.failedAttempts :=
  (issue_sub a l u).2

theorem issue_refundsOk {a : Account} (h : RefundsOk a) (l u) : RefundsOk (a.issue l u).1 := by
  obtain ⟨inv, e, h0⟩ := issue_invoices a l u
  intro i hi
  rw [e, List.mem_append] at hi
  rcases hi with hi | hi
  · exact h i hi
  · simp at hi; subst hi; exact ⟨by omega, fun _ => h0⟩

theorem renew_refundsOk : ∀ (fuel : Nat) (a : Account) acts, RefundsOk a → RefundsOk (a.renew acts fuel).1 := by
  intro fuel
  induction fuel with
  | zero => intro a acts h; simpa [Account.renew] using h
  | succ k ih =>
    intro a acts h
    unfold Account.renew
    simp only
    split
    · exact h
    · split
      · exact h
      · exact ih _ _ (issue_refundsOk h _ _)

theorem renew_dunningOk : ∀ (fuel : Nat) (a : Account) acts, DunningOk a → DunningOk (a.renew acts fuel).1 := by
  intro fuel
  induction fuel with
  | zero => intro a acts h; simpa [Account.renew] using h
  | succ k ih =>
    intro a acts h
    unfold Account.renew
    simp only
    split
    · exact h
    · split
      · intro hc; simp at hc
      · apply ih
        intro hc
        simp only [issue_status, issue_failed] at hc ⊢
        apply h
        intro hc'
        rename_i h1 _
        rw [hc'] at h1
        have e : (Status.canceled == Status.canceled) = true := by decide
        exact h1 (by rw [e]; rfl)

theorem retry_same (a : Account) : (a.retry).1.invoices = a.invoices ∧ (a.retry).1.sub.status = a.sub.status ∧
    (a.retry).1.sub.failedAttempts = a.sub.failedAttempts := by
  unfold Account.retry
  split <;> (try split) <;> (try split) <;> simp

theorem change_ok {a a' : Account} {p s acts} (hc : a.change p s = .ok (a', acts)) :
    (RefundsOk a → RefundsOk a') ∧ (DunningOk a → DunningOk a') := by
  unfold Account.change at hc
  simp only at hc
  split at hc; · cases hc
  split at hc; · cases hc
  split at hc; · cases hc
  split at hc
  · cases hc; exact ⟨id, id⟩
  split at hc
  · cases hc; exact ⟨id, fun h => h⟩
  split at hc
  · cases hc
    refine ⟨fun h => issue_refundsOk h _ _, fun h => ?_⟩
    intro hc; simp only at hc ⊢; exact h hc
  · cases hc
    refine ⟨fun h => issue_refundsOk h _ _, fun h => ?_⟩
    intro hc; simp only at hc ⊢; exact h hc

theorem setInvoice_ok {a : Account} (h : RefundsOk a) (n) (f : Invoice → Invoice)
    (hf : ∀ i, InvOk i → InvOk (f i)) : RefundsOk (a.setInvoice n f) := by
  intro i hi
  simp only [Account.setInvoice, List.mem_map] at hi
  obtain ⟨j, hj, rfl⟩ := hi
  split
  · exact hf j (h j hj)
  · exact h j hj

theorem refund_ok {i i' : Invoice} {amt} (h : refund i amt = .ok i') : InvOk i' := by
  unfold refund at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  cases h
  rename_i h1 h2 h3
  refine ⟨by simp only; omega, fun hp => ?_⟩
  simp only at hp
  have : i.status = .paid := by revert h1; cases i.status <;> decide
  exact absurd this hp

theorem advance_inv {a a' : Account} {day acts} (hs : step a (.advance day) = .ok (a', acts)) :
    ∃ fuel, a' = (({ a with today := day }.renew [] fuel).1.retry).1 := by
  simp only [step] at hs
  split at hs
  · cases hs
  · generalize hr : Account.renew _ _ _ = r at hs
    obtain ⟨b, out⟩ := r
    simp only at hs
    generalize hq : b.retry = q at hs
    obtain ⟨c, rs⟩ := q
    simp only [Except.ok.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    refine ⟨day - a.sub.period.start + 1, ?_⟩
    rw [hr]; simp [hq]

theorem refundsOk_of {a b : Account} (e : b.invoices = a.invoices) (h : RefundsOk a) : RefundsOk b := by
  intro i hi; rw [e] at hi; exact h i hi

/-- Split `hs : step … = .ok (a', acts)` into its cases: the `error` ones
close, each `ok` one leaves its result substituted for `a'`. -/
macro "step_cases " hs:ident : tactic => `(tactic|
  ((simp only [step, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at $hs:ident) <;>
   (repeat' split at $hs:ident) <;>
    first
    | (simp at $hs:ident; done)
    | (simp only [Except.ok.injEq, Prod.mk.injEq] at $hs:ident; obtain ⟨e1, e2⟩ := $hs:ident; subst e1; subst e2)))

/-- Paying an open invoice: it had no refunds. -/
theorem pay_ok (i : Invoice) (h : InvOk i) :
    InvOk (if (i.status == .open) = true then { i with status := .paid, amountPaid := i.amountDue } else i) := by
  split
  · rename_i ho
    have : i.status = .open := by revert ho; cases i.status <;> decide
    have := h.2 (by rw [this]; decide)
    exact ⟨by simp only; omega, fun hp => by simp at hp⟩
  · exact h

theorem void_ok (i : Invoice) (h : InvOk i) :
    InvOk (if (i.status == .open) = true then { i with status := .void } else i) := by
  split
  · rename_i ho
    have : i.status = .open := by revert ho; cases i.status <;> decide
    have := h.2 (by rw [this]; decide)
    exact ⟨by simp only; omega, fun _ => by simp only; exact this⟩
  · exact h

theorem refundsNeverExceedPayments : Spec.refundsNeverExceedPayments := by
  intro a e a' acts h hs
  cases e with
  | advance day =>
    obtain ⟨fuel, rfl⟩ := advance_inv hs
    exact refundsOk_of (retry_same _).1 (renew_refundsOk _ _ _ h)
  | changePlan p => exact (change_ok (a := a) (p := p) (s := a.sub.seats) hs).1 h
  | changeSeats s => exact (change_ok (a := a) (p := a.sub.plan) (s := s) hs).1 h
  | change p s => exact (change_ok (a := a) (p := p) (s := s) hs).1 h
  | applyCoupon c => step_cases hs <;> exact h
  | cancel b => step_cases hs <;> exact h
  | resume => step_cases hs <;> exact h
  | paymentSucceeded n => step_cases hs <;> exact refundsOk_of rfl (setInvoice_ok h n _ pay_ok)
  | paymentFailed n =>
    step_cases hs <;> first | exact refundsOk_of rfl (setInvoice_ok h n _ void_ok) | exact h
  | refund n amt =>
    step_cases hs
    apply setInvoice_ok h n
    intro _ _
    apply refund_ok
    assumption

theorem dunningEnds : Spec.dunningEnds := by
  intro a e a' acts h hs
  cases e with
  | advance day =>
    obtain ⟨fuel, rfl⟩ := advance_inv hs
    intro hc
    rw [(retry_same _).2.1] at hc
    rw [(retry_same _).2.2]
    exact renew_dunningOk _ _ _ h hc
  | changePlan p => exact (change_ok (a := a) (p := p) (s := a.sub.seats) hs).2 h
  | changeSeats s => exact (change_ok (a := a) (p := a.sub.plan) (s := s) hs).2 h
  | change p s => exact (change_ok (a := a) (p := p) (s := s) hs).2 h
  | applyCoupon c => step_cases hs <;> exact h
  | cancel b => step_cases hs <;> first | exact h | (intro hc; exact absurd rfl hc)
  | resume => step_cases hs <;> exact h
  | paymentSucceeded n => step_cases hs <;> (intro _; simp only; decide)
  | paymentFailed n =>
    step_cases hs <;> first | (intro hc; exact absurd rfl hc) | (intro _; simp only; omega)
  | refund n amt => step_cases hs; exact h

theorem currency_beq_comm (a b : Currency) : (a == b) = (b == a) := by cases a <;> cases b <;> rfl
theorem interval_beq_comm (a b : Interval) : (a == b) = (b == a) := by cases a <;> cases b <;> rfl
theorem currency_beq_self (a : Currency) : (a == a) = true := by cases a <;> rfl
theorem interval_beq_self (a : Interval) : (a == a) = true := by cases a <;> rfl

theorem plan_beq_comm (p q : Plan) : (p == q) = (q == p) := by
  cases p; cases q
  simp only [BEq.beq, instBEqPlan.beq]
  have hc := currency_beq_comm; have hi := interval_beq_comm
  simp only [BEq.beq] at hc hi
  rw [hc, hi]
  simp [eq_comm]

theorem plan_beq_self (p : Plan) : (p == p) = true := by
  cases p
  have hc := currency_beq_self; have hi := interval_beq_self
  simp only [BEq.beq] at hc hi
  simp [BEq.beq, instBEqPlan.beq, hc, hi]

theorem percentOf_neg (z : Int) (b : Nat) : percentOf (-z) b = -percentOf z b := by
  simp only [percentOf, Int.neg_mul]; exact Billing.Proofs.roundingSymmetric _ _

theorem taxOf_neg (r : TaxRate) (z : Int) : taxOf r (-z) = -taxOf r z := by
  obtain ⟨_, b, m⟩ := r
  cases m
  · exact percentOf_neg z b
  · simp only [taxOf, Int.neg_mul]
    rw [Billing.Proofs.roundingSymmetric]; omega

@[simp] theorem issue_false_invoices (a : Account) (l) :
    (a.issue l false).1.invoices = a.invoices ++ [(buildInvoice a.nextNumber a.today a.currency l none a.tax a.credit).1] := by
  simp [Account.issue]
@[simp] theorem issue_false_sub (a : Account) (l) : (a.issue l false).1.sub = a.sub := by simp [Account.issue]
@[simp] theorem issue_today (a : Account) (l u) : (a.issue l u).1.today = a.today := by simp [Account.issue]
@[simp] theorem issue_currency (a : Account) (l u) : (a.issue l u).1.currency = a.currency := by simp [Account.issue]
@[simp] theorem issue_tax (a : Account) (l u) : (a.issue l u).1.tax = a.tax := by simp [Account.issue]

theorem total_build (number day cur l tax credit) :
    (buildInvoice number day cur l none tax credit).1.total =
      withTax tax.mode (sumAmounts (l.map (·.amount))) (taxOf tax (sumAmounts (l.map (·.amount)))) := by
  simp [buildInvoice, couponDiscount]

theorem noProfitFromSwitchingBack : Spec.noProfitFromSwitchingBack := by
  intro a plan a1 acts1 a2 acts2 hact hint h1 h2
  simp only [step, Account.change] at h1
  split at h1; · simp at h1
  split at h1; · simp at h1
  split at h1; · simp at h1
  split at h1
  next =>
    -- no change at all: the second change is none either
    simp only [Except.ok.injEq, Prod.mk.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1
    simp only [step, Account.change] at h2
    repeat' split at h2
    all_goals first | (simp at h2; done) | skip
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h2; obtain ⟨rfl, rfl⟩ := h2
      simp [sumAmounts]
    all_goals exact absurd (by simp [plan_beq_self] : (a.sub.plan == a.sub.plan && a.sub.seats == a.sub.seats) = true) ‹_›
  next hid =>
  split at h1
  next ht => rw [hact] at ht; exact absurd ht (by decide)
  next =>
  split at h1
  next =>
    rw [Except.ok.injEq] at h1
    have e := congrArg Prod.fst h1
    simp only at e
    subst e
    simp only [step, Account.change, issue_false_sub, issue_currency, issue_today] at h2
    repeat' split at h2
    all_goals first | (injection h2; done) | skip
    all_goals first | (exfalso; apply hid; rw [plan_beq_comm]; assumption) | skip
    all_goals first | (exfalso; rename_i hi; rw [hint, interval_beq_self] at hi; exact hi rfl) | skip
    have e := congrArg Prod.fst (Except.ok.inj h2)
    simp only at e
    subst e
    simp only [issue_false_invoices, issue_tax, List.append_assoc, List.singleton_append, List.drop_left,
      List.map_cons, List.map_nil, total_build]
    simp only [sumAmounts, List.foldl_cons, List.foldl_nil]
    rw [show (0 + -prorate (plan.price a.sub.seats) a.sub.period a.today +
          prorate (a.sub.plan.price a.sub.seats) a.sub.period a.today) =
        -(0 + -prorate (a.sub.plan.price a.sub.seats) a.sub.period a.today +
          prorate (plan.price a.sub.seats) a.sub.period a.today) by omega, taxOf_neg]
    cases a.tax.mode <;> simp only [withTax] <;> omega
  next hi => rw [hint, interval_beq_self] at hi; exact absurd rfl hi

end Billing.Proofs
