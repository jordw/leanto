/-!
# Division that rounds down, and what is built on it

Python's `//` and `%` and Ruby's `/` and `%` round toward minus infinity (`Int.fdiv`, `Int.fmod`). rt.py and rt.rb make Lean's operations of
them in the same way: here that is proved once. That the code of each does this is said in Python.lean and Ruby.lean, over what is trusted of each.
-/
namespace Correctness.Runtime.Floor

def abs (a : Int) : Int := if a < 0 then -a else a
def nat_sub (a b : Int) : Int := if a > b then a - b else 0
def nat_div (a b : Int) : Int := if b = 0 then 0 else Int.fdiv a b
def nat_mod (a b : Int) : Int := if b = 0 then a else Int.fmod a b
def int_div (a b : Int) : Int :=
  if b = 0 then 0 else
    let q := Int.fdiv a b
    if a - b * q ≥ 0 then q else q + 1
def int_mod (a b : Int) : Int := if b = 0 then a else Int.fmod a (abs b)
def char_of_nat (n : Nat) : Nat := if n < 0xD800 ∨ (0xDFFF < n ∧ n ≤ 0x10FFFF) then n else 0

theorem nat_sub_eq (a b : Nat) : nat_sub a b = ((a - b : Nat) : Int) := by
  unfold nat_sub
  split <;> omega

theorem nat_div_eq (a b : Nat) : nat_div a b = ((a / b : Nat) : Int) := by
  unfold nat_div
  by_cases hb : b = 0
  · subst hb; simp
  · have hb' : (b : Int) ≠ 0 := by exact_mod_cast hb
    simp only [hb', ↓reduceIte]
    rw [Int.fdiv_eq_ediv_of_nonneg _ (Int.natCast_nonneg b), Int.natCast_ediv]

theorem nat_mod_eq (a b : Nat) : nat_mod a b = ((a % b : Nat) : Int) := by
  unfold nat_mod
  by_cases hb : b = 0
  · subst hb; simp
  · have hb' : (b : Int) ≠ 0 := by exact_mod_cast hb
    simp only [hb', ↓reduceIte]
    rw [Int.fmod_eq_emod_of_nonneg _ (Int.natCast_nonneg b), Int.natCast_emod]

theorem int_div_eq (a b : Int) : int_div a b = a / b := by
  by_cases hb : b = 0
  · subst hb; simp [int_div]
  · unfold int_div
    simp only [hb, ↓reduceIte]
    have hfm : Int.fmod a b = a - b * Int.fdiv a b := Int.fmod_def a b
    rcases Int.lt_or_gt_of_ne hb with hneg | hpos
    · -- b < 0: the floored remainder r = a - b*q lies in (b, 0]; Euclid wants [0, -b)
      obtain ⟨hr1, hr2, hr3⟩ := (Int.fdiv_fmod_unique' (a := a) (b := b)
        (r := Int.fmod a b) (q := Int.fdiv a b) hneg).mp ⟨rfl, rfl⟩
      by_cases hz : a - b * Int.fdiv a b ≥ 0
      · simp only [hz, ↓reduceIte]
        have hr0 : Int.fmod a b = 0 := by omega
        exact ((Int.ediv_emod_unique' (a := a) (b := b) (r := 0) (q := Int.fdiv a b) hneg).mpr
          ⟨by omega, by omega, by omega⟩).1.symm
      · simp only [hz, ↓reduceIte]
        have e : Int.fmod a b - b + b * (Int.fdiv a b + 1) = a := by
          rw [Int.mul_add, Int.mul_one]; omega
        exact ((Int.ediv_emod_unique' (a := a) (b := b) (r := Int.fmod a b - b)
          (q := Int.fdiv a b + 1) hneg).mpr ⟨e, by omega, by omega⟩).1.symm
    · -- b > 0: the floored remainder is nonnegative, so the branch takes q = a / b
      have hq : Int.fdiv a b = a / b := Int.fdiv_eq_ediv_of_nonneg a (by omega)
      have hm : 0 ≤ Int.fmod a b := Int.fmod_nonneg_of_pos a hpos
      have hc : a - b * Int.fdiv a b ≥ 0 := by omega
      simp only [hc, ↓reduceIte]
      exact hq

theorem int_mod_eq (a b : Int) : int_mod a b = a % b := by
  by_cases hb : b = 0
  · subst hb; simp [int_mod]
  · unfold int_mod
    simp only [hb, ↓reduceIte]
    rcases Int.lt_or_gt_of_ne hb with hneg | hpos
    · have habs : abs b = -b := by simp [abs, hneg]
      rw [habs, Int.fmod_eq_emod_of_nonneg _ (by omega), Int.emod_neg]
    · have hnb : ¬ b < 0 := by omega
      have habs : abs b = b := by simp [abs, hnb]
      rw [habs, Int.fmod_eq_emod_of_nonneg _ (by omega)]

theorem char_of_nat_eq (n : Nat) : char_of_nat n = (Char.ofNat n).toNat := by
  unfold Char.ofNat char_of_nat
  by_cases h : n < 0xD800 ∨ (0xDFFF < n ∧ n ≤ 0x10FFFF)
  · have hv : n.isValidChar := by unfold Nat.isValidChar; omega
    simp only [h, ↓reduceIte, hv, ↓reduceDIte]
    simp [Char.toNat, Char.ofNatAux]
  · have hv : ¬ n.isValidChar := by unfold Nat.isValidChar; omega
    simp only [h, ↓reduceIte, hv, ↓reduceDIte]
    rfl

/-- `2 ^ k - 1` is one: `&` with it gives the remainder. -/
def isMask (m : Int) : Bool := decide (m = 2 ^ (Nat.log2 (m + 1).toNat) - 1)
theorem mask_ok (w : Nat) : isMask ((2 ^ w - 1 : Nat) : Int) = true := by
  have h : 0 < 2 ^ w := Nat.two_pow_pos w
  simp only [isMask, decide_eq_true_eq]
  rw [show (((2 ^ w - 1 : Nat) : Int) + 1).toNat = 2 ^ w by omega, Nat.log2_two_pow]
  have : ((2 ^ w : Nat) : Int) = 2 ^ w := by simp
  omega

end Correctness.Runtime.Floor
