import Std
import Leanto.Unrecurse

/-!
# Unrecurse: what is proved (proofs-0.8 M3, first part)

`Leanto/Unrecurse.lean` rewrites a function that calls itself into a loop with
explicit stacks. This file proves the claims about the pass that do not need
the evaluator. **Not proved here:** that `Leanto.IR.unrecurse` preserves the
meaning of a function, the statement the milestone asks for. That needs the
frame-and-stack invariant of the rewritten loop, the renaming of the unwinding
copies, and `cursorize`; none of that is proved yet (docs/findings.md).

What is proved, each for every input:

* `firstFree_spec`, `firstFree_is_first`: `firstFree` (the bounded search that
  replaced the `while` loops of `freshName` (Unrecurse) and of `cursorize`
  (Leanto/IR.lean)) returns the first candidate that is not taken, the one the
  unbounded loop returns, as long as some candidate within its bound is free.
* `exists_free_candidate`: a set `S` leaves one of the first `S.size + 1`
  candidates free.
* `fresh_name_exact`: for `taken = S.contains` and bound `S.size + 1`, which is
  `freshName`'s bound, the bounded search returns the first candidate not in
  `S`. `cursor_name_exact` does the same for `cursorize`'s search (blocked by
  `used` or `reserved`, bound `used.size + reserved.length + 1`). So the
  totalised passes compute what the `while` loops did: the bounds change
  nothing.

The candidates are `candName base 0 = base` and `candName base k = base ++
toString (k + 1)` for `k ≥ 1`: the sequence the loops tried (`base`, `base2`,
`base3`, …). Only `candName`'s definition and the Lean library (Std, core)
are assumed; no host language is modelled.
-/

namespace Correctness.Passes

open Leanto.IR

/-- The `k`th name a fresh-name search tries: `base`, then `base2`, `base3`, … -/
def candName (base : String) (k : Nat) : String :=
  if k == 0 then base else s!"{base}{k + 1}"

theorem candName_zero (base : String) : candName base 0 = base := rfl

theorem candName_succ (base : String) (k : Nat) :
    candName base (k + 1) = base ++ toString (k + 2) := rfl

/-- `firstFree` one step: test the candidate, then continue from the next one. -/
theorem firstFree_succ (taken : String → Bool) (base : String) (fuel k : Nat) :
    firstFree taken base (fuel + 1) k =
      if taken (candName base k) then firstFree taken base fuel (k + 1) else candName base k :=
  rfl

/-- The search returns `candName base j` when `j` is the first free candidate
from `k` on, and the bound reaches it. -/
theorem firstFree_spec (taken : String → Bool) (base : String) :
    ∀ (fuel k j : Nat), k ≤ j → j < k + fuel →
      (∀ i, k ≤ i → i < j → taken (candName base i) = true) →
      taken (candName base j) = false →
      firstFree taken base fuel k = candName base j := by
  intro fuel
  induction fuel with
  | zero =>
    intro k j hkj hj
    exfalso
    omega
  | succ fuel ih =>
    intro k j hkj hj hbefore hfree
    rw [firstFree_succ]
    by_cases ht : taken (candName base k) = true
    · rw [if_pos ht]
      have hlt : k + 1 ≤ j := by
        rcases Nat.eq_or_lt_of_le hkj with h | h
        · subst h
          rw [hfree] at ht
          simp at ht
        · omega
      exact ih (k + 1) j hlt (by omega) (fun i h1 h2 => hbefore i (by omega) h2) hfree
    · rw [if_neg ht]
      have hjk : j = k := by
        rcases Nat.lt_or_ge k j with h | h
        · exact absurd (hbefore k (Nat.le_refl _) h) ht
        · omega
      subst hjk
      rfl

/-- Some free candidate in range is preceded only by taken ones: the least one. -/
theorem exists_first (taken : String → Bool) (base : String) :
    ∀ (fuel k : Nat), (∃ j, k ≤ j ∧ j < k + fuel ∧ taken (candName base j) = false) →
      ∃ j, k ≤ j ∧ j < k + fuel ∧ taken (candName base j) = false ∧
        ∀ i, k ≤ i → i < j → taken (candName base i) = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro k ⟨j, hkj, hj, _⟩
    exfalso
    omega
  | succ fuel ih =>
    intro k hex
    by_cases ht : taken (candName base k) = true
    · obtain ⟨j, hkj, hj, hfree⟩ := hex
      have hne : k + 1 ≤ j := by
        rcases Nat.eq_or_lt_of_le hkj with h | h
        · subst h
          rw [hfree] at ht
          simp at ht
        · omega
      obtain ⟨j', h1, h2, h3, h4⟩ := ih (k + 1) ⟨j, hne, by omega, hfree⟩
      refine ⟨j', by omega, by omega, h3, fun i hi1 hi2 => ?_⟩
      rcases Nat.eq_or_lt_of_le hi1 with h | h
      · subst h
        exact ht
      · exact h4 i (by omega) hi2
    · have hfree : taken (candName base k) = false := by simpa using ht
      exact ⟨k, Nat.le_refl _, by omega, hfree, fun i hi1 hi2 => absurd hi2 (by omega)⟩

/-- The bounded search returns the least free candidate, when one is in range. -/
theorem firstFree_is_first (taken : String → Bool) (base : String) (fuel : Nat)
    (hex : ∃ j, j < fuel ∧ taken (candName base j) = false) :
    ∃ j, j < fuel ∧ taken (candName base j) = false ∧
      (∀ i, i < j → taken (candName base i) = true) ∧
      firstFree taken base fuel 0 = candName base j := by
  obtain ⟨j, hkj, hj, hfree, hbefore⟩ :=
    exists_first taken base fuel 0 (by obtain ⟨j, hj, hf⟩ := hex; exact ⟨j, Nat.zero_le _, by omega, hf⟩)
  refine ⟨j, by omega, hfree, fun i hi => hbefore i (Nat.zero_le _) hi, ?_⟩
  exact firstFree_spec taken base fuel 0 j (Nat.zero_le _) (by omega) (fun i hi1 hi2 => hbefore i hi1 hi2) hfree

/-- Injectivity of the candidates: different indices give different names. -/
theorem candName_injective (base : String) {a b : Nat} (h : candName base a = candName base b) :
    a = b := by
  rcases Nat.eq_zero_or_pos a with ha | ha <;> rcases Nat.eq_zero_or_pos b with hb | hb
  · omega
  · -- `base = base ++ toString (b + 1)` is impossible: the suffix is not empty
    exfalso
    subst ha
    obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
    rw [candName_zero, candName_succ] at h
    have h' : base ++ "" = base ++ toString (k + 2) := by simpa using h
    have h'' := (String.append_right_inj base).mp h'
    exact Nat.repr_ne_empty (n := k + 2) h''.symm
  · exfalso
    subst hb
    obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
    rw [candName_zero, candName_succ] at h
    have h' : base ++ "" = base ++ toString (k + 2) := by simpa using h.symm
    have h'' := (String.append_right_inj base).mp h'
    exact Nat.repr_ne_empty (n := k + 2) h''.symm
  · obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b - 1, by omega⟩
    rw [candName_succ, candName_succ] at h
    have h3 : (k + 2).repr = (j + 2).repr := (String.append_right_inj base).mp h
    have h2 : k + 2 = j + 2 := Nat.repr_inj.mp h3
    omega

/-- Blocked names are listed in `L`: `L.length` of them block at most that many
candidates, so one of the first `L.length + 1` candidates is free. -/
theorem exists_free_of_blockers (base : String) (taken : String → Bool) (L : List String)
    (hL : ∀ x, taken x = true → x ∈ L) :
    ∃ j, j ≤ L.length ∧ taken (candName base j) = false := by
  refine Classical.byContradiction fun hcon => ?_
  have hall : ∀ j, j ≤ L.length → candName base j ∈ L := by
    intro j hj
    by_cases hc : taken (candName base j) = true
    · exact hL _ hc
    · exact (hcon ⟨j, hj, by simpa using hc⟩).elim
  have hnd : ((List.range (L.length + 1)).map (candName base)).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    exact List.Pairwise.imp (fun hne heq => hne (candName_injective base heq)) List.nodup_range
  have hsub : (List.range (L.length + 1)).map (candName base) ⊆ L := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    exact hall j (by have := List.mem_range.mp hj; omega)
  have hlen := hnd.length_le_of_subset hsub
  rw [List.length_map, List.length_range] at hlen
  omega

/-- A set `S` leaves one of its first `S.size + 1` candidates free. -/
theorem exists_free_candidate (base : String) (S : Std.HashSet String) :
    ∃ j, j ≤ S.size ∧ S.contains (candName base j) = false := by
  obtain ⟨j, hj, hf⟩ := exists_free_of_blockers base (fun n => S.contains n) S.toList
    (fun x hx => Std.HashSet.mem_toList.mpr (Std.HashSet.mem_iff_contains.mpr hx))
  rw [Std.HashSet.length_toList] at hj
  exact ⟨j, hj, hf⟩

/-- `freshName`'s search (`taken = S.contains`, bound `S.size + 1`) returns the
first candidate that is not in `S`: the one the unbounded `while` loop returns. -/
theorem fresh_name_exact (base : String) (S : Std.HashSet String) :
    ∃ j, j ≤ S.size ∧ S.contains (candName base j) = false ∧
      (∀ i, i < j → S.contains (candName base i) = true) ∧
      firstFree (fun n => S.contains n) base (S.size + 1) 0 = candName base j := by
  obtain ⟨j, hj, hfree⟩ := exists_free_candidate base S
  obtain ⟨k, hk1, hkfree, hbefore, heq⟩ :=
    firstFree_is_first (fun n => S.contains n) base (S.size + 1) ⟨j, by omega, hfree⟩
  exact ⟨k, by omega, hkfree, hbefore, heq⟩

/-- `cursorize`'s search for a cursor name: blocked by `used` or `reserved`
(`Leanto/IR.lean`), bound `used.size + reserved.length + 1`. -/
theorem cursor_name_exact (base : String) (used : Std.HashSet String) (reserved : List String) :
    ∃ j, j ≤ used.size + reserved.length ∧
      (used.contains (candName base j) || reserved.contains (candName base j)) = false ∧
      (∀ i, i < j → (used.contains (candName base i) || reserved.contains (candName base i)) = true) ∧
      firstFree (fun n => used.contains n || reserved.contains n) base
        (used.size + reserved.length + 1) 0 = candName base j := by
  obtain ⟨j, hj, hfree⟩ := exists_free_of_blockers base (fun n => used.contains n || reserved.contains n)
    (used.toList ++ reserved) (by
      intro x hx
      rw [Bool.or_eq_true] at hx
      rcases hx with h | h
      · exact List.mem_append_left _ (Std.HashSet.mem_toList.mpr (Std.HashSet.mem_iff_contains.mpr h))
      · exact List.mem_append_right _ (by simpa using h))
  rw [List.length_append, Std.HashSet.length_toList] at hj
  obtain ⟨k, hk1, hkfree, hbefore, heq⟩ :=
    firstFree_is_first (fun n => used.contains n || reserved.contains n) base
      (used.size + reserved.length + 1) ⟨j, by omega, hfree⟩
  exact ⟨k, by omega, hkfree, hbefore, heq⟩

end Correctness.Passes
