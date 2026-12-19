import proposals.MoneyArith

/-! # Proofs: the proposed money-arithmetic spec (`proposals/MoneyArith.lean`)

The core is `roundDiv_bounds`: the error of `roundDiv n d` is at most half a
unit, and which way a tie goes. Everything else about rounding follows from it. -/

namespace Examples.Money.ProofArith
open Examples.Money

theorem roundDiv_zero_d (n : Int) : roundDiv n 0 = 0 := by simp [roundDiv]

theorem roundDiv_zero_n (d : Nat) : roundDiv 0 d = 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | h
  · simp [roundDiv]
  · simp only [roundDiv]
    have : (2 * (0 : Int).natAbs + d) / (2 * d) = 0 := Nat.div_eq_of_lt (by simp; omega)
    rw [this]; simp

/-- With `q = roundDiv n d`: the error `n - q d` lies in `[-d/2, d/2)` for `n ≥ 0`
and in `(-d/2, d/2]` for `n < 0`, and `q` has the sign of `n`. -/
theorem roundDiv_bounds (n : Int) (d : Nat) (hd : 0 < d) :
    (0 ≤ n → -(d : Int) ≤ 2 * (n - roundDiv n d * d) ∧ 2 * (n - roundDiv n d * d) < d ∧ 0 ≤ roundDiv n d) ∧
    (n < 0 → -(d : Int) < 2 * (n - roundDiv n d * d) ∧ 2 * (n - roundDiv n d * d) ≤ d ∧ roundDiv n d ≤ 0) := by
  have h1 := Nat.div_add_mod (2 * n.natAbs + d) (2 * d)
  have h2 := Nat.mod_lt (2 * n.natAbs + d) (show 2 * d > 0 by omega)
  generalize hq : (2 * n.natAbs + d) / (2 * d) = q at h1
  generalize hr : (2 * n.natAbs + d) % (2 * d) = r at h1 h2
  have e : roundDiv n d = if n < 0 then -(q : Int) else q := by simp [roundDiv, hq]
  have h1' : 2 * (d * q) + r = 2 * n.natAbs + d := by rw [← h1, Nat.mul_assoc]
  have hc : (q : Int) * d = ((d * q : Nat) : Int) := by rw [Int.natCast_mul, Int.mul_comm]
  generalize d * q = P at h1' hc
  rw [e]
  constructor
  · intro hn
    have : ¬ n < 0 := by omega
    simp only [this, ite_false, hc]
    omega
  · intro hn
    simp only [hn, ite_true, Int.neg_mul, hc]
    omega

theorem roundDiv_odd (n : Int) (d : Nat) : roundDiv (-n) d = -roundDiv n d := by
  rcases Int.lt_trichotomy n 0 with h | h | h
  · have : ¬ (-n < 0) := by omega
    simp only [roundDiv, Int.natAbs_neg, h, this, ite_true, ite_false]
    simp
  · subst h; simp [roundDiv_zero_n]
  · have h1 : -n < 0 := by omega
    have h2 : ¬ n < 0 := by omega
    simp only [roundDiv, Int.natAbs_neg, h1, h2, ite_true, ite_false]

theorem roundDiv_mono (n m : Int) (d : Nat) (h : n ≤ m) : roundDiv n d ≤ roundDiv m d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [roundDiv_zero_d]
  · refine Int.not_lt.mp ?_
    intro hc
    have hc : roundDiv m d + 1 ≤ roundDiv n d := hc
    have hmul : roundDiv m d * d + d ≤ roundDiv n d * d := by
      have := Int.mul_le_mul_of_nonneg_right hc (Int.natCast_nonneg d)
      rwa [Int.add_mul, Int.one_mul] at this
    have bn := roundDiv_bounds n d hd
    have bm := roundDiv_bounds m d hd
    rcases Int.lt_or_le n 0 with hn | hn <;> rcases Int.lt_or_le m 0 with hm | hm
    · have := bn.2 hn; have := bm.2 hm; omega
    · have := bn.2 hn; have := bm.1 hm; omega
    · omega
    · have := bn.1 hn; have := bm.1 hm; omega

theorem _root_.Examples.Money.roundDivNearest : Spec.roundDivNearest := by
  intro n d
  refine ⟨fun h => by subst h; exact roundDiv_zero_d n, fun hd => ⟨?_, ?_⟩⟩
  · intro k
    have b := roundDiv_bounds n d hd
    have hk : roundDiv n d = k ∨ roundDiv n d + 1 ≤ k ∨ k + 1 ≤ roundDiv n d := by omega
    rcases hk with hk | hk | hk
    · rw [hk]; exact Nat.le_refl _
    · have := Int.mul_le_mul_of_nonneg_right hk (Int.natCast_nonneg d)
      rw [Int.add_mul, Int.one_mul] at this
      rcases Int.lt_or_le n 0 with hn | hn
      · have := b.2 hn; omega
      · have := b.1 hn; omega
    · have := Int.mul_le_mul_of_nonneg_right hk (Int.natCast_nonneg d)
      rw [Int.add_mul, Int.one_mul] at this
      rcases Int.lt_or_le n 0 with hn | hn
      · have := b.2 hn; omega
      · have := b.1 hn; omega
  · intro htie
    have b := roundDiv_bounds n d hd
    rcases Int.lt_or_le n 0 with hn | hn
    · have := b.2 hn
      -- n < 0, tie: n - q d = -d/2, so q d < n, i.e. |q| d > |n|
      have h3 : (roundDiv n d * d).natAbs = (roundDiv n d).natAbs * d := by
        rw [Int.natAbs_mul]; simp
      omega
    · have := b.1 hn
      have h3 : (roundDiv n d * d).natAbs = (roundDiv n d).natAbs * d := by
        rw [Int.natAbs_mul]; simp
      omega

theorem _root_.Examples.Money.roundDivOdd : Spec.roundDivOdd := fun n d => roundDiv_odd n d

theorem _root_.Examples.Money.roundDivMonotone : Spec.roundDivMonotone := fun n m d h => roundDiv_mono n m d h

theorem half_cent (n : Int) : (10000 * roundDiv n 10000 - n).natAbs ≤ 5000 := by
  have b := roundDiv_bounds n 10000 (by omega)
  have e : ((10000 : Nat) : Int) = 10000 := rfl
  rcases Int.lt_or_le n 0 with hn | hn
  · have := b.2 hn; simp only [e] at this; omega
  · have := b.1 hn; simp only [e] at this; omega

theorem _root_.Examples.Money.convertWithinHalfCent : Spec.convertWithinHalfCent := fun a r => half_cent (a * r)
theorem _root_.Examples.Money.percentWithinHalfCent : Spec.percentWithinHalfCent := fun a r => half_cent (a * r)

theorem roundDiv_exact (a : Int) : roundDiv (a * 10000) 10000 = a := by
  have b := roundDiv_bounds (a * 10000) 10000 (by omega)
  have e : ((10000 : Nat) : Int) = 10000 := rfl
  rcases Int.lt_or_le (a * 10000) 0 with hn | hn
  · have := b.2 hn; simp only [e] at this; omega
  · have := b.1 hn; simp only [e] at this; omega

theorem _root_.Examples.Money.identityRates : Spec.identityRates := by
  intro a
  refine ⟨roundDiv_exact a, roundDiv_exact a, ?_, ?_⟩ <;> simp [convertCents, percentOf, roundDiv_zero_n]

theorem _root_.Examples.Money.convertMonotone : Spec.convertMonotone := by
  intro a b r hr hab
  exact roundDiv_mono _ _ _ (Int.mul_le_mul_of_nonneg_right hab hr)

theorem _root_.Examples.Money.percentMonotone : Spec.percentMonotone := by
  intro a p q ha hpq
  exact roundDiv_mono _ _ _ (Int.mul_le_mul_of_nonneg_left hpq ha)

/-! ## Ledger and splitting -/

theorem foldl_add (l : List Int) (a : Int) : l.foldl centsAdd a = a + l.sum := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih => simp [centsAdd, ih]; omega

theorem perm_sum {l₁ l₂ : List Int} (h : l₁.Perm l₂) : l₁.sum = l₂.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem ledger_sum (l : List Int) : ledgerBalance l = l.sum := by
  simp [ledgerBalance, foldl_add]

theorem _root_.Examples.Money.ledgerOrderFree : Spec.ledgerOrderFree := by
  intro l₁ l₂
  refine ⟨by simp [ledger_sum], fun h => ?_⟩
  rw [ledger_sum, ledger_sum]; exact perm_sum h

theorem replicate_sum (k : Nat) (s : Int) : (List.replicate k s).sum = k * s := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih, Int.add_mul]; omega

theorem _root_.Examples.Money.splitConserves : Spec.splitConserves := by
  intro amount n hn
  obtain ⟨m, rfl⟩ : ∃ m : Nat, n = (m : Int) + 1 := ⟨n.toNat - 1, by omega⟩
  have : ((m : Int) + 1).toNat - 1 = m := by omega
  rw [this, ledger_sum]
  simp only [chargeRemainder, List.sum_append, replicate_sum, List.sum_cons, List.sum_nil]
  generalize splitCharge amount ((m : Int) + 1) = s
  rw [Int.mul_add, Int.mul_one, Int.mul_comm s m]
  simp
  omega

/-- The remainder of a split is `r = |amount| % |n|`, signed like `amount`. -/
theorem split_rem (amount n : Int) (hn : n ≠ 0) :
    ∃ r : Nat, r < n.natAbs ∧
      ((chargeRemainder amount n = r ∧ 0 ≤ amount) ∨ (chargeRemainder amount n = -(r : Int) ∧ amount < 0)) := by
  have h1 := Nat.div_add_mod amount.natAbs n.natAbs
  have h2 := Nat.mod_lt amount.natAbs (show n.natAbs > 0 by omega)
  have hsc : splitCharge amount n =
      if (amount < 0) == (n < 0) then ((amount.natAbs / n.natAbs : Nat) : Int)
      else -((amount.natAbs / n.natAbs : Nat) : Int) := by simp [splitCharge]
  generalize amount.natAbs / n.natAbs = q at h1 hsc
  generalize amount.natAbs % n.natAbs = r at h1 h2
  have hr : chargeRemainder amount n = amount - splitCharge amount n * n := rfl
  rw [hr, hsc]
  refine ⟨r, h2, ?_⟩
  generalize hm : n.natAbs = m at h1 h2
  have hP : (m : Int) * q = ((m * q : Nat) : Int) := by rw [Int.natCast_mul]
  generalize m * q = P at h1 hP
  have hn0 : n = m ∨ n = -(m : Int) := by omega
  have hq : (q : Int) * m = P := by rw [Int.mul_comm]; exact hP
  rcases Int.lt_or_le amount 0 with ha | ha <;> rcases hn0 with rfl | rfl
  · have hc : ((amount < 0) == ((m : Int) < 0)) = false := by first | (simp [ha]; omega) | simp [ha]
    rw [if_neg (by rw [hc]; exact Bool.false_ne_true)]
    have : -(q : Int) * m = -(P : Int) := by rw [Int.neg_mul, hq]
    rw [this]; right; omega
  · have hc : ((amount < 0) == (-(m : Int) < 0)) = true := by first | (simp [ha]; omega) | simp [ha]
    rw [if_pos hc]
    have : (q : Int) * -(m : Int) = -(P : Int) := by rw [Int.mul_neg, hq]
    rw [this]; right; omega
  · have hc : ((amount < 0) == ((m : Int) < 0)) = true := by first | (simp; omega) | simp
    rw [if_pos hc]
    rw [hq]; left; omega
  · have hc : ((amount < 0) == (-(m : Int) < 0)) = false := by first | (simp; omega) | simp
    rw [if_neg (by rw [hc]; exact Bool.false_ne_true)]
    have : -(q : Int) * -(m : Int) = P := by rw [Int.neg_mul_neg, hq]
    rw [this]; left; omega

theorem _root_.Examples.Money.remainderBounded : Spec.remainderBounded := by
  intro amount n hn
  obtain ⟨r, hr, h⟩ := split_rem amount n hn
  rcases h with ⟨h, ha⟩ | ⟨h, ha⟩
  · rw [h]; refine ⟨by simpa using hr, Int.mul_nonneg (Int.natCast_nonneg r) ha⟩
  · rw [h]
    refine ⟨by simpa using hr, ?_⟩
    have := Int.mul_nonneg (Int.natCast_nonneg r) (show 0 ≤ -amount by omega)
    rw [Int.neg_mul]; rw [Int.mul_neg] at this; omega

end Examples.Money.ProofArith
