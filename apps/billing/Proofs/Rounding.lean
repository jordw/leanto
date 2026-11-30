import Specs.Billing

/-!
# Proofs: rounding, invoices, discounts and proration

The arithmetic specs of `Specs/Billing.lean`. `divmod` is Lean's Euclidean
division facts for a positive divisor; with them, each case of `divRound`
is linear and `omega` closes it.
-/

namespace Billing.Proofs
open Billing Billing.Spec

theorem divmod (n : Int) {d : Nat} (hd : 0 < d) :
    n % d + d * (n / d) = n ∧ 0 ≤ n % d ∧ n % d < d :=
  (Int.ediv_emod_unique (by omega)).1 ⟨rfl, rfl⟩

theorem roundsToNearest : Spec.roundsToNearest := by
  intro n d hd
  have ⟨h1, h2, h3⟩ := divmod n hd
  unfold divRound
  simp only [show d ≠ 0 by omega, ite_false]
  split <;> (try split) <;> (try split) <;> (try simp only [Int.mul_add, Int.mul_one]) <;> omega

theorem roundingSymmetric : Spec.roundingSymmetric := by
  intro n d
  by_cases hd : d = 0
  · simp [divRound, hd]
  have hd : 0 < d := by omega
  have ⟨h1, h2, h3⟩ := divmod n hd
  have ⟨k1, k2, k3⟩ := divmod (-n) hd
  -- the quotient and remainder of -n
  have key : ((-n) / d = -(n / d) ∧ (-n) % d = 0 ∧ n % d = 0) ∨
             ((-n) / d = -(n / d) - 1 ∧ (-n) % d = d - n % d ∧ n % d ≠ 0) := by
    by_cases h0 : n % d = 0
    · left
      have := (Int.ediv_emod_unique (a := -n) (b := d) (r := 0) (q := -(n / d)) (by omega)).2
        ⟨by rw [Int.mul_neg]; omega, by omega, by omega⟩
      exact ⟨this.1, this.2, h0⟩
    · right
      have := (Int.ediv_emod_unique (a := -n) (b := d) (r := d - n % d) (q := -(n / d) - 1) (by omega)).2
        ⟨by rw [Int.mul_sub, Int.mul_neg, Int.mul_one]; omega, by omega, by omega⟩
      exact ⟨this.1, this.2, h0⟩
  unfold divRound
  simp only [show d ≠ 0 by omega, ite_false]
  rcases key with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ <;> rw [e1, e2] <;> (try simp only [e3]) <;>
    split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem divRound_nonneg {n : Int} (hn : 0 ≤ n) (d : Nat) : 0 ≤ divRound n d := by
  unfold divRound
  by_cases hd : d = 0
  · simp [hd]
  have : 0 ≤ n / d := Int.ediv_nonneg hn (by omega)
  simp only [hd, ite_false]
  split <;> (try split) <;> (try split) <;> omega

/-- `n ≤ a·d` rounds to at most `a`. -/
theorem divRound_le {n a : Int} {d : Nat} (hd : 0 < d) (hn : n ≤ a * d) : divRound n d ≤ a := by
  have ⟨h1, h2, h3⟩ := divmod n hd
  have hq : n / d ≤ a := by
    apply Int.not_lt.mp; intro hlt
    have := Int.mul_le_mul_of_nonneg_left (show a + 1 ≤ n / d by omega) (show (0:Int) ≤ d by omega)
    rw [Int.mul_add, Int.mul_one, Int.mul_comm] at this
    omega
  unfold divRound
  simp only [show d ≠ 0 by omega, ite_false]
  by_cases hqa : n / d = a
  · have : (d:Int) * (n / d) = a * d := by rw [hqa, Int.mul_comm]
    have hr : n % d = 0 := by omega
    simp [hr]; omega
  · split <;> (try split) <;> (try split) <;> omega

theorem invoiceAddsUp : Spec.invoiceAddsUp := by
  intro number day currency lines coupon tax credit
  obtain ⟨r, b, m⟩ := tax
  cases m <;> simp [buildInvoice, withTax]

theorem amountDueExact : Spec.amountDueExact := by
  intro number day currency lines coupon tax credit
  simp only [buildInvoice]
  split <;> omega

theorem creditConserved : Spec.creditConserved := by
  intro number day currency lines coupon tax credit
  simp only [buildInvoice]
  split <;> omega

theorem discountBounded : Spec.discountBounded := by
  intro k s
  unfold discountOf
  by_cases hs : s ≤ 0
  · simp [hs]; omega
  · simp only [hs, ite_false]
    cases k with
    | percent bps =>
      have := divRound_nonneg (n := s * ↑(min bps 10000)) (Int.mul_nonneg (by omega) (by omega)) 10000
      simp only [percentOf]; omega
    | amount c => simp only; omega

theorem prorationBounded : Spec.prorationBounded := by
  intro amount p day
  unfold prorate
  constructor
  · exact divRound_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)) _
  · by_cases hl : p.length = 0
    · simp [divRound, hl]
    · apply divRound_le (by omega)
      have : p.remaining day ≤ p.length := by
        simp only [Period.remaining, Period.length]; omega
      exact Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr this) (Int.natCast_nonneg _)

end Billing.Proofs
