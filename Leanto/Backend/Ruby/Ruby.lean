import Leanto.Bounded

/-!
# Runtime/Ruby: the arithmetic core of `Leanto/Backend/Ruby/rt.rb` equals Lean's

Model-based, as
Runtime/Python.lean: the host's operations are explicit *trusted* definitions
(`HostRb*`, each marked `-- model:` and justified against the Ruby reference);
every runtime function is transcribed line by line over them, its source
quoted verbatim in a source block (tests/fixtures/small/quotes.py fails if the quote
leaves the file); and a theorem says the transcription equals the Lean
Lean operation it stands for.
Nothing is an axiom, `sorry` or `native_decide`.

## H-clauses (the trusted host model)

* **H1** Ruby `Integer` is arbitrary precision, and `+ - *`, `<`, `==`, `min`,
  `max`, `clamp` on Integers are Lean's `Int` operations. Used directly.
* **H2** `a / b` on Integers (`Integer#/`, `Integer#div`) is floor division:
  `HostRbFloorDiv := Int.fdiv`. Ruby reference, "Integer#/": the quotient is
  rounded toward negative infinity (`b = 0` raises; every runtime division is
  guarded by `b.zero?`).
* **H3** `a % b` (`Integer#%`) is floor modulo: `HostRbFloorMod := Int.fmod`.
  Same reference: the result has the sign of `b`.
* **H4** `a & m` for a mask `m = 2^k - 1`: `HostRbBitAnd a m := a % (m + 1)`.
  Ruby reference, "Integer#&": negative integers act as infinite two's
  complement, so the result is `a` reduced into `[0, 2^k)`.
* **H5** `a.abs` (`Integer#abs`) is `a` if `a ≥ 0`, else `-a` (`HostRbAbs`).
* **H6** `n.chr(Encoding::UTF_8)` for a valid code point `n` is the character of
  code point `n`, and `"\0"` is code point 0. Code points are modelled as `Nat`.

Not modelled, so not proved: string and format functions, the checks of
values (the `!` validators such as `n53!`), floats, and the fixed-width
operators emitted inline by the backend (`Leanto/Backend/Ruby/RbPrint.lean`),
except the wrap expression, quoted from that file. Ruby has no
runtime `nat_pow`, so there is nothing to prove for it.
-/

namespace Correctness.Runtime.Ruby

/-- `a / b` on Integers: floor division (H2). -/
-- model: Ruby `Integer#/` floors (Ruby reference, "Integer#/").
def HostRbFloorDiv (a b : Int) : Int := Int.fdiv a b

/-- `a % b` on Integers: floor modulo (H3). -/
-- model: Ruby `Integer#%` takes the sign of the divisor (Ruby reference, "Integer#%").
def HostRbFloorMod (a b : Int) : Int := Int.fmod a b

/-- `a & m` for a mask `m = 2^k - 1` (H4). -/
-- model: two's complement on negative integers (Ruby reference, "Integer#&").
def HostRbBitAnd (a m : Int) : Int := a % (m + 1)

/-- `a.abs` (H5). -/
-- model: Ruby `Integer#abs` (Ruby reference, "Integer#abs").
def HostRbAbs (a : Int) : Int := if a < 0 then -a else a

/-- `n.chr(Encoding::UTF_8)`: the character of code point `n` (H6). -/
-- model: Ruby `Integer#chr` with `Encoding::UTF_8` (Ruby reference, "Integer#chr").
def HostRbChr (n : Nat) : Nat := n

/-- `"\0"`: code point 0 (H6). -/
-- model: Ruby string literal `"\0"` (Ruby reference, "String literals").
def HostRbNulChar : Nat := 0

/- source: Leanto/Backend/Ruby/rt.rb
def nat_sub(a, b) = a > b ? a - b : 0
-/
-- model: generated code also writes this body in place, `a > b ? a - b : 0`, where `a` and
-- `b` are locals or literals (Leanto/Backend/Ruby/RbPrint.lean): reading a local twice
-- gives its value twice, so it is the same `Integer#>` and `Integer#-` on the same values.
def rb_nat_sub (a b : Int) : Int := if a > b then a - b else 0

/- source: Leanto/Backend/Ruby/rt.rb
def nat_div(a, b) = b.zero? ? 0 : a / b
-/
def rb_nat_div (a b : Int) : Int := if b = 0 then 0 else HostRbFloorDiv a b

/- source: Leanto/Backend/Ruby/rt.rb
def nat_mod(a, b) = b.zero? ? a : a % b
-/
def rb_nat_mod (a b : Int) : Int := if b = 0 then a else HostRbFloorMod a b

theorem rb_nat_sub_eq (a b : Nat) : rb_nat_sub a b = ((a - b : Nat) : Int) := by
  unfold rb_nat_sub
  split <;> omega

theorem rb_nat_div_eq (a b : Nat) : rb_nat_div a b = ((a / b : Nat) : Int) := by
  unfold rb_nat_div HostRbFloorDiv
  by_cases hb : b = 0
  · subst hb; simp
  · have hb' : (b : Int) ≠ 0 := by exact_mod_cast hb
    simp only [hb', ↓reduceIte]
    rw [Int.fdiv_eq_ediv_of_nonneg _ (Int.natCast_nonneg b), Int.natCast_ediv]

theorem rb_nat_mod_eq (a b : Nat) : rb_nat_mod a b = ((a % b : Nat) : Int) := by
  unfold rb_nat_mod HostRbFloorMod
  by_cases hb : b = 0
  · subst hb; simp
  · have hb' : (b : Int) ≠ 0 := by exact_mod_cast hb
    simp only [hb', ↓reduceIte]
    rw [Int.fmod_eq_emod_of_nonneg _ (Int.natCast_nonneg b), Int.natCast_emod]

/-! ## Int: `int_div` (Lean's `/` is `Int.ediv`), `int_mod` (`Int.emod`) -/

/- source: Leanto/Backend/Ruby/rt.rb
      def int_div(a, b)
        return 0 if b.zero?

        q = a.div(b) # floors
        a - b * q >= 0 ? q : q + 1 # only when b < 0 is the floored remainder negative
      end
-/
def rb_int_div (a b : Int) : Int :=
  if b = 0 then 0 else
    let q := HostRbFloorDiv a b
    if a - b * q ≥ 0 then q else q + 1

/- source: Leanto/Backend/Ruby/rt.rb
      def int_mod(a, b)
        return a if b.zero?

        a % b.abs
      end
-/
def rb_int_mod (a b : Int) : Int := if b = 0 then a else HostRbFloorMod a (HostRbAbs b)

/-- `int_div` is `Int.ediv`, Lean's `/` on `Int`. -/
theorem rb_int_div_eq (a b : Int) : rb_int_div a b = a / b := by
  by_cases hb : b = 0
  · subst hb; simp [rb_int_div]
  · unfold rb_int_div HostRbFloorDiv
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

/-- `int_mod` is `Int.emod`, Lean's `%` on `Int`. -/
theorem rb_int_mod_eq (a b : Int) : rb_int_mod a b = a % b := by
  by_cases hb : b = 0
  · subst hb; simp [rb_int_mod]
  · unfold rb_int_mod HostRbFloorMod
    simp only [hb, ↓reduceIte]
    rcases Int.lt_or_gt_of_ne hb with hneg | hpos
    · have habs : HostRbAbs b = -b := by simp [HostRbAbs, hneg]
      rw [habs, Int.fmod_eq_emod_of_nonneg _ (by omega), Int.emod_neg]
    · have hnb : ¬ b < 0 := by omega
      have habs : HostRbAbs b = b := by simp [HostRbAbs, hnb]
      rw [habs, Int.fmod_eq_emod_of_nonneg _ (by omega)]

/-! ## Characters: `char_of_nat` (`Char.ofNat`) -/

/- source: Leanto/Backend/Ruby/rt.rb
      def char_of_nat(n) = n < 0xD800 || (n > 0xDFFF && n <= 0x10FFFF) ? n : 0
-/
def rb_char_of_nat (n : Nat) : Nat :=
  if n < 0xD800 ∨ (0xDFFF < n ∧ n ≤ 0x10FFFF) then HostRbChr n else HostRbNulChar

/-- The code point of `char_of_nat n`, against `Char.ofNat n` (Lean core). -/
theorem rb_char_of_nat_eq (n : Nat) : rb_char_of_nat n = (Char.ofNat n).toNat := by
  unfold Char.ofNat rb_char_of_nat HostRbChr HostRbNulChar
  by_cases h : n < 0xD800 ∨ (0xDFFF < n ∧ n ≤ 0x10FFFF)
  · have hv : n.isValidChar := by unfold Nat.isValidChar; omega
    simp only [h, ↓reduceIte, hv, ↓reduceDIte]
    simp [Char.toNat, Char.ofNatAux]
  · have hv : ¬ n.isValidChar := by unfold Nat.isValidChar; omega
    simp only [h, ↓reduceIte, hv, ↓reduceDIte]
    rfl

end Correctness.Runtime.Ruby
