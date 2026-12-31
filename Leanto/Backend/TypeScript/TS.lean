/-!
# `Leanto/Backend/TypeScript/rt.ts`: the arithmetic cores equal Lean's primitives

Each runtime function is transcribed line by line (its source quoted verbatim
above its definition, checked by `tests/runtime-quotes/run.sh`):
* `natSub` is `Nat.sub`, `natDiv`/`natMod` are `Nat.div`/`Nat.mod`;
* `intDiv`/`intMod` are `Int.ediv`/`Int.emod` (Lean's `/` and `%` on `Int`);
* `intToNat` is `Int.toNat`.
-/

namespace Correctness.Runtime.TS

/-! ## `Nat` and `Int` on bigints (H1, H2) -/

/- source: Leanto/Backend/TypeScript/rt.ts
export function natSub(a: bigint, b: bigint): bigint { return a > b ? a - b : 0n; }
-/
/-- `natSub`: `Nat` subtraction truncates at zero. -/
def natSub (a b : Int) : Int := if a > b then a - b else 0

theorem natSub_correct (a b : Nat) : natSub a b = ((a - b : Nat) : Int) := by
  unfold natSub
  split <;> omega

/- source: Leanto/Backend/TypeScript/rt.ts
export function natDiv(a: bigint, b: bigint): bigint { return b === 0n ? 0n : a / b; }
-/
/-- `natDiv`: division by zero is zero. -/
def natDiv (a b : Int) : Int := if b = 0 then 0 else a.tdiv b

theorem natDiv_correct (a b : Nat) : natDiv a b = ((a / b : Nat) : Int) := by
  unfold natDiv
  by_cases hb : b = 0
  · subst hb; simp
  · rw [ite_eq_right (by omega), Int.ofNat_tdiv]

/- source: Leanto/Backend/TypeScript/rt.ts
export function natMod(a: bigint, b: bigint): bigint { return b === 0n ? a : a % b; }
-/
/-- `natMod`: modulo zero is the dividend. -/
def natMod (a b : Int) : Int := if b = 0 then a else a.tmod b

theorem natMod_correct (a b : Nat) : natMod a b = ((a % b : Nat) : Int) := by
  unfold natMod
  by_cases hb : b = 0
  · subst hb; simp
  · rw [ite_eq_right (by omega), ← Int.ofNat_tmod]

/- source: Leanto/Backend/TypeScript/rt.ts
export function intDiv(a: bigint, b: bigint): bigint {
  if (b === 0n) return 0n;
  const q = a / b;
  return a % b >= 0n ? q : b > 0n ? q - 1n : q + 1n;
}
-/
/-- `intDiv`: Euclidean division, transcribed with H2. -/
def intDiv (a b : Int) : Int :=
  if b = 0 then 0
  else
    let q := a.tdiv b
    if 0 ≤ a.tmod b then q
    else if 0 < b then q - 1
    else q + 1

/-- `intDiv` equals Lean's `Int.ediv`, the `int_div` primitive. Core's `Int.ediv_eq_tdiv` gives the
correction in closed form, and the runtime's branch condition is the same
proposition. -/
theorem intDiv_correct (a b : Int) : intDiv a b = a / b := by
  by_cases hb : b = 0
  · simp [intDiv, hb]
  · have hcorr0 : (0 ≤ a ∨ b ∣ a) ↔ 0 ≤ a.tmod b := by
      constructor
      · intro h
        rcases h with ha | hd
        · exact Int.tmod_nonneg b ha
        · simp [Int.tmod_eq_zero_of_dvd hd]
      · intro hnn
        by_cases ha : 0 ≤ a
        · exact Or.inl ha
        · right
          apply Classical.byContradiction
          intro hd
          have hsgn := Int.sign_tmod a b
          rw [ite_eq_right hd] at hsgn
          have hneg : a < 0 := by omega
          rw [Int.sign_eq_neg_one_of_neg hneg] at hsgn
          have ht : a.tmod b < 0 := by
            apply Classical.byContradiction
            intro hge
            have hge0 : 0 ≤ a.tmod b := by omega
            by_cases hz : a.tmod b = 0
            · rw [hz] at hsgn; simp at hsgn
            · have hpos : 0 < a.tmod b := by omega
              rw [Int.sign_eq_one_of_pos hpos] at hsgn; simp at hsgn
          omega
    show intDiv a b = a / b
    unfold intDiv
    rw [ite_eq_right hb, Int.ediv_eq_tdiv]
    by_cases hnn : 0 ≤ a.tmod b
    · rw [ite_eq_left hnn]
      have hc : (if 0 ≤ a ∨ b ∣ a then (0 : Int) else Int.sign b) = 0 := by
        rw [ite_eq_left (hcorr0.mpr hnn)]
      rw [show (if 0 ≤ a ∨ b ∣ a then (0 : Int) else Int.sign b) = 0 from hc]
      simp
    · rw [ite_eq_right hnn]
      have ha : ¬ 0 ≤ a := fun ha0 => hnn (Int.tmod_nonneg b ha0)
      have hd : ¬ b ∣ a := fun hdvd => hnn (by simp [Int.tmod_eq_zero_of_dvd hdvd])
      by_cases hb0 : 0 < b
      · rw [ite_eq_left hb0, Int.sign_eq_one_of_pos hb0]
        simp [ha, hd]
      · have hlt : b < 0 := by omega
        rw [ite_eq_right hb0, Int.sign_eq_neg_one_of_neg hlt]
        simp [ha, hd]

/- source: Leanto/Backend/TypeScript/rt.ts
export function intMod(a: bigint, b: bigint): bigint {
  if (b === 0n) return a;
  const r = a % b;
  return r >= 0n ? r : b > 0n ? r + b : r - b;
}
-/
/-- `intMod`: Euclidean modulo from the truncating remainder. -/
def intMod (a b : Int) : Int :=
  if b = 0 then a
  else
    let r := a.tmod b
    if 0 ≤ r then r
    else if 0 < b then r + b
    else r - b

/-- `intMod` equals Lean's `Int.emod`, the `int_mod` primitive (same spike proof). -/
theorem intMod_correct (a b : Int) : intMod a b = a % b := by
  by_cases hb : b = 0
  · simp [intMod, hb]
  · have hcorr0 : (0 ≤ a ∨ b ∣ a) ↔ 0 ≤ a.tmod b := by
      constructor
      · intro h
        rcases h with ha | hd
        · exact Int.tmod_nonneg b ha
        · simp [Int.tmod_eq_zero_of_dvd hd]
      · intro hnn
        by_cases ha : 0 ≤ a
        · exact Or.inl ha
        · right
          apply Classical.byContradiction
          intro hd
          have hsgn := Int.sign_tmod a b
          rw [ite_eq_right hd] at hsgn
          have hneg : a < 0 := by omega
          rw [Int.sign_eq_neg_one_of_neg hneg] at hsgn
          have ht : a.tmod b < 0 := by
            apply Classical.byContradiction
            intro hge
            have hge0 : 0 ≤ a.tmod b := by omega
            by_cases hz : a.tmod b = 0
            · rw [hz] at hsgn; simp at hsgn
            · have hpos : 0 < a.tmod b := by omega
              rw [Int.sign_eq_one_of_pos hpos] at hsgn; simp at hsgn
          omega
    unfold intMod
    dsimp only
    rw [ite_eq_right hb, Int.emod_eq_tmod]
    by_cases hnn : 0 ≤ a.tmod b
    · simp [hnn, hcorr0.mpr hnn]
    · have ha : ¬ 0 ≤ a := fun ha0 => hnn (Int.tmod_nonneg b ha0)
      have hd : ¬ b ∣ a := fun hdvd => hnn (by simp [Int.tmod_eq_zero_of_dvd hdvd])
      by_cases hb0 : 0 < b
      · have hna : (b.natAbs : Int) = b := by
          have h1 : ((b.natAbs : Nat) : Int) = b := by
            rw [Int.natAbs_of_nonneg (by omega : 0 ≤ b)]
          exact h1
        simp [hnn, hb0, ha, hd, hna]
      · have hlt : b < 0 := by omega
        have hna : (b.natAbs : Int) = -b := by
          have h1 : ((b.natAbs : Nat) : Int) = -b := by
            rw [← Int.natAbs_of_nonneg (by omega : 0 ≤ -b)]
            congr 1
            rw [Int.natAbs_neg]
          exact h1
        simp [hnn, hb0, ha, hd, hna]
        omega

/- source: Leanto/Backend/TypeScript/rt.ts
export function intToNat(a: bigint): bigint { return a < 0n ? 0n : a; }
-/
/-- `intToNat`: negative values become 0. -/
def intToNat (a : Int) : Int := if a < 0 then 0 else a

theorem intToNat_correct (a : Int) : intToNat a = ((a.toNat : Nat) : Int) := by
  unfold intToNat
  split <;> omega

end Correctness.Runtime.TS
