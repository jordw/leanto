import Leanto.Bounded
import Correctness.Runtime.FixedWidth

/-!
# Runtime/Ruby: the arithmetic core of `runtime/rb/lib/leanto/runtime.rb` equals Lean's

Milestone M4 of proposals/proofs-0.8.md, for Ruby. Model-based, as
Runtime/Python.lean: the host's operations are explicit *trusted* definitions
(`HostRb*`, each marked `-- model:` and justified against the Ruby reference);
every runtime function is transcribed line by line over them, its source
quoted verbatim in a source block (tests/correctness/run.sh fails if the quote
leaves the file); and a theorem says the transcription equals the Lean
primitive it stands for (`Leanto/IR/EvalPrim.lean`).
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

Not modelled, so not proved: string and format functions, the JSON and value
codecs (the `!` validators such as `n53!`), floats, and the fixed-width
operators emitted inline by the backend (`Leanto/Backend/Ruby.lean`,
`sintPrim`), except the wrap expression, quoted from that file. Ruby has no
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

/- source: runtime/rb/lib/leanto/runtime.rb
def nat_sub(a, b) = a > b ? a - b : 0
-/
def rb_nat_sub (a b : Int) : Int := if a > b then a - b else 0

/- source: runtime/rb/lib/leanto/runtime.rb
def nat_div(a, b) = b.zero? ? 0 : a / b
-/
def rb_nat_div (a b : Int) : Int := if b = 0 then 0 else HostRbFloorDiv a b

/- source: runtime/rb/lib/leanto/runtime.rb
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

/- source: runtime/rb/lib/leanto/runtime.rb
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

/- source: runtime/rb/lib/leanto/runtime.rb
def int_mod(a, b)
      return a if b.zero?

      a % b.abs
    end
-/
def rb_int_mod (a b : Int) : Int := if b = 0 then a else HostRbFloorMod a (HostRbAbs b)

/-- `int_div` is `Int.ediv`, Lean's `/` on `Int` (`EvalPrim.lean`: `int_div`). -/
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

/-- `int_mod` is `Int.emod`, Lean's `%` on `Int` (`EvalPrim.lean`: `int_mod`). -/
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

/- source: runtime/rb/lib/leanto/runtime.rb
def char_of_nat(n) = n < 0xD800 || (n > 0xDFFF && n <= 0x10FFFF) ? n.chr(Encoding::UTF_8) : "\0"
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

/-! ## Nat53 and Int53: `runtime/rb/lib/leanto/runtime.rb`, Leanto/Bounded.lean -/

/- source: runtime/rb/lib/leanto/runtime.rb
MAX53 = 9_007_199_254_740_991
-/
def rb_MAX53 : Int := 9007199254740991

theorem rb_MAX53_eq : rb_MAX53 = (Leanto.max53 : Int) := rfl

/- source: runtime/rb/lib/leanto/runtime.rb
def n53(n) = n > MAX53 ? MAX53 : n
-/
def rb_n53 (n : Int) : Int := min n rb_MAX53

/- source: runtime/rb/lib/leanto/runtime.rb
def i53(n) = n.clamp(-MAX53, MAX53)
-/
def rb_i53 (n : Int) : Int := max (-rb_MAX53) (min n rb_MAX53)

/- source: runtime/rb/lib/leanto/runtime.rb
def add_n53(a, b) = [a + b, MAX53].min
-/
def rb_add_n53 (a b : Int) : Int := min (a + b) rb_MAX53

/- source: runtime/rb/lib/leanto/runtime.rb
def sub_n53(a, b) = a > b ? a - b : 0
-/
def rb_sub_n53 (a b : Int) : Int := if a > b then a - b else 0

/- source: runtime/rb/lib/leanto/runtime.rb
def mul_n53(a, b) = [a * b, MAX53].min
-/
def rb_mul_n53 (a b : Int) : Int := min (a * b) rb_MAX53

/- source: runtime/rb/lib/leanto/runtime.rb
def div_n53(a, b) = b.zero? ? 0 : a / b
-/
def rb_div_n53 (a b : Int) : Int := if b = 0 then 0 else HostRbFloorDiv a b

/- source: runtime/rb/lib/leanto/runtime.rb
def mod_n53(a, b) = b.zero? ? a : a % b
-/
def rb_mod_n53 (a b : Int) : Int := if b = 0 then a else HostRbFloorMod a b

/- source: runtime/rb/lib/leanto/runtime.rb
def add_i53(a, b) = i53(a + b)
-/
def rb_add_i53 (a b : Int) : Int := rb_i53 (a + b)

/- source: runtime/rb/lib/leanto/runtime.rb
def sub_i53(a, b) = i53(a - b)
-/
def rb_sub_i53 (a b : Int) : Int := rb_i53 (a - b)

/- source: runtime/rb/lib/leanto/runtime.rb
def mul_i53(a, b) = i53(a * b)
-/
def rb_mul_i53 (a b : Int) : Int := rb_i53 (a * b)

/- source: runtime/rb/lib/leanto/runtime.rb
def div_i53(a, b) = i53(int_div(a, b))
-/
def rb_div_i53 (a b : Int) : Int := rb_i53 (rb_int_div a b)

/- source: runtime/rb/lib/leanto/runtime.rb
def mod_i53(a, b) = int_mod(a, b)
-/
def rb_mod_i53 (a b : Int) : Int := rb_int_mod a b

/-- `i53` is `Int53.ofInt`: the value clamped to `±max53`. -/
theorem rb_i53_eq (n : Int) : rb_i53 n = (Leanto.Int53.ofInt n).val := by
  unfold Leanto.Int53.ofInt rb_i53
  rw [rb_MAX53_eq]
  split
  · rename_i h1
    show max (-(Leanto.max53 : Int)) (min n (Leanto.max53 : Int)) = (Leanto.max53 : Int)
    omega
  · rename_i h1
    split
    · rename_i h2
      show max (-(Leanto.max53 : Int)) (min n (Leanto.max53 : Int)) = -(Leanto.max53 : Int)
      omega
    · rename_i h2
      show max (-(Leanto.max53 : Int)) (min n (Leanto.max53 : Int)) = n
      omega

theorem rb_n53_eq (n : Nat) : rb_n53 n = ((Leanto.Nat53.ofNat n).val : Int) := by
  show min (n : Int) rb_MAX53 = ((min n Leanto.max53 : Nat) : Int)
  rw [rb_MAX53_eq]
  omega

theorem rb_add_n53_eq (a b : Leanto.Nat53) :
    rb_add_n53 a.val b.val = ((Leanto.Nat53.add a b).val : Int) := by
  show min ((a.val : Int) + b.val) rb_MAX53 = ((min (a.val + b.val) Leanto.max53 : Nat) : Int)
  rw [rb_MAX53_eq]
  omega

theorem rb_sub_n53_eq (a b : Leanto.Nat53) :
    rb_sub_n53 a.val b.val = ((Leanto.Nat53.sub a b).val : Int) := by
  show (if (a.val : Int) > b.val then (a.val : Int) - b.val else 0) = ((a.val - b.val : Nat) : Int)
  split <;> omega

theorem rb_mul_n53_eq (a b : Leanto.Nat53) :
    rb_mul_n53 a.val b.val = ((Leanto.Nat53.mul a b).val : Int) := by
  show min ((a.val : Int) * b.val) rb_MAX53 = ((min (a.val * b.val) Leanto.max53 : Nat) : Int)
  rw [rb_MAX53_eq]
  omega

theorem rb_div_n53_eq (a b : Leanto.Nat53) :
    rb_div_n53 a.val b.val = ((Leanto.Nat53.div a b).val : Int) :=
  rb_nat_div_eq a.val b.val

theorem rb_mod_n53_eq (a b : Leanto.Nat53) :
    rb_mod_n53 a.val b.val = ((Leanto.Nat53.mod a b).val : Int) :=
  rb_nat_mod_eq a.val b.val

theorem rb_add_i53_eq (a b : Leanto.Int53) :
    rb_add_i53 a.val b.val = (Leanto.Int53.add a b).val := by
  rw [rb_add_i53, rb_i53_eq]
  rfl

theorem rb_sub_i53_eq (a b : Leanto.Int53) :
    rb_sub_i53 a.val b.val = (Leanto.Int53.sub a b).val := by
  rw [rb_sub_i53, rb_i53_eq]
  rfl

theorem rb_mul_i53_eq (a b : Leanto.Int53) :
    rb_mul_i53 a.val b.val = (Leanto.Int53.mul a b).val := by
  rw [rb_mul_i53, rb_i53_eq]
  rfl

theorem rb_div_i53_eq (a b : Leanto.Int53) :
    rb_div_i53 a.val b.val = (Leanto.Int53.div a b).val := by
  rw [rb_div_i53, rb_int_div_eq, rb_i53_eq]
  rfl

/-- `Int53.mod` is `ofInt (a % b)`. The remainder of in-range operands is in
`[0, |b|)`, inside the bound, so `ofInt` does nothing to it: the range
hypotheses are the `Int53` fields (`le : val.natAbs ≤ max53`). -/
theorem rb_mod_i53_eq (a b : Leanto.Int53) :
    rb_mod_i53 a.val b.val = (Leanto.Int53.mod a b).val := by
  rw [rb_mod_i53, rb_int_mod_eq]
  show a.val % b.val = (Leanto.Int53.ofInt (a.val % b.val)).val
  have hbound : (a.val % b.val).natAbs ≤ Leanto.max53 := by
    by_cases h0 : b.val = 0
    · rw [h0, Int.emod_zero]; exact a.le
    · have h1 := Int.emod_lt a.val h0
      have h2 := Int.emod_nonneg a.val h0
      have hbl := b.le
      omega
  unfold Leanto.Int53.ofInt
  split
  · rename_i h1
    omega
  · rename_i h1
    split
    · rename_i h2
      omega
    · rfl

/-! ## Fixed width: `sint_div`, `sint_mod`, `sint_shift`, `sint_pow` (Int8 ... Int64)

The runtime's `sint_div` returns the untruncated quotient (`-128 / -1` is
`128`); the backend wraps it to the width (`Leanto/Backend/Ruby.lean`,
`sintPrim`, quoted below as `backendWrapRb`). `sint_mod`, `sint_shift` and
`sint_pow` are exact helpers: `sint_pow` wraps each multiply itself. -/

/- source: runtime/rb/lib/leanto/runtime.rb
def sint_div(a, b)
      return 0 if b.zero?

      q = a.abs / b.abs
      (a.negative? == b.negative?) ? q : -q
    end
-/
def rb_sint_div (a b : Int) : Int :=
  if b = 0 then 0 else
    let q := HostRbFloorDiv (HostRbAbs a) (HostRbAbs b)
    if (decide (a < 0)) != (decide (b < 0)) then -q else q

/- source: runtime/rb/lib/leanto/runtime.rb
def sint_mod(a, b)
      b.zero? ? a : a - sint_div(a, b) * b
    end
-/
def rb_sint_mod (a b : Int) : Int :=
  if b = 0 then a else a - rb_sint_div a b * b

/- source: runtime/rb/lib/leanto/runtime.rb
def sint_shift(a, bits) = (a % bits + bits) % bits
-/
def rb_sint_shift (a bits : Int) : Int :=
  HostRbFloorMod (HostRbFloorMod a bits + bits) bits

/- source: Leanto/Backend/Ruby.lean
  let wrap (e : String) : String := s!"((({e}) + {half}) & {m}) - {half}"
-/
def backendWrapRb (bits : Nat) (e : Int) : Int :=
  HostRbBitAnd (e + 2 ^ (bits - 1)) (2 ^ bits - 1) - 2 ^ (bits - 1)

/- source: runtime/rb/lib/leanto/runtime.rb
def sint_pow(bits, a, n)
      mask = (1 << bits) - 1
      half = 1 << (bits - 1)
      acc = 1
      base = a
      while n.positive?
        acc = ((acc * base + half) & mask) - half if (n & 1) == 1
        base = ((base * base + half) & mask) - half
        n >>= 1
      end
      acc
    end
-/
/-- `sint_pow`'s `while` loop: `n` is the loop's `n` (`n >>= 1` is `n / 2`),
`acc` and `base` its locals; the `while n` test is the `if h`. -/
def rb_sint_pow_loop (bits : Nat) (n : Nat) (acc base : Int) : Int :=
  if h : n = 0 then acc else
    let half : Int := 2 ^ (bits - 1)
    let mask : Int := 2 ^ bits - 1
    let acc' := if HostRbBitAnd (n : Int) 1 ≠ 0 then HostRbBitAnd (acc * base + half) mask - half else acc
    let base' := HostRbBitAnd (base * base + half) mask - half
    rb_sint_pow_loop bits (n / 2) acc' base'
termination_by n
decreasing_by omega

/-- `sint_pow bits a n` is the loop from `acc = 1`, `base = a`. -/
def rb_sint_pow (bits : Nat) (a : Int) (n : Nat) : Int := rb_sint_pow_loop bits n 1 a

/-! ### Proofs for the fixed-width helpers -/

/-- `sint_div` is truncating division `Int.tdiv` (unwrapped). Lean's `Int8.div`
is `BitVec.sdiv`, whose `toInt` is `tdiv` reduced `bmod 2^w`. -/
theorem rb_sint_div_eq_tdiv (a b : Int) : rb_sint_div a b = a.tdiv b := by
  by_cases hb : b = 0
  · subst hb; simp [rb_sint_div]
  · unfold rb_sint_div HostRbFloorDiv
    simp only [hb, ↓reduceIte]
    by_cases ha : a < 0
    · by_cases hbn : b < 0
      · -- a < 0, b < 0: (-a) / (-b) = tdiv a b
        have h1 : HostRbAbs a = -a := by simp [HostRbAbs, ha]
        have h2 : HostRbAbs b = -b := by simp [HostRbAbs, hbn]
        have e1 : Int.fdiv (HostRbAbs a) (HostRbAbs b) = (-a) / (-b) := by
          rw [h1, h2]; exact Int.fdiv_eq_ediv_of_nonneg _ (by omega)
        have e2 : a.tdiv b = (-a) / (-b) := by
          rw [← Int.neg_tdiv_neg, Int.tdiv_eq_ediv_of_nonneg (by omega)]
        have hs : (decide (a < 0) != decide (b < 0)) = false := by simp [ha, hbn]
        rw [e1, e2, hs]
        simp
      · -- a < 0, b > 0: -((-a) / b) = tdiv a b
        have h1 : HostRbAbs a = -a := by simp [HostRbAbs, ha]
        have h2 : HostRbAbs b = b := by simp [HostRbAbs, hbn]
        have e1 : Int.fdiv (HostRbAbs a) (HostRbAbs b) = (-a) / b := by
          rw [h1, h2]; exact Int.fdiv_eq_ediv_of_nonneg _ (by omega)
        have e2 : a.tdiv b = -((-a) / b) := by
          rw [← Int.tdiv_eq_ediv_of_nonneg (show (0:Int) ≤ -a by omega), Int.neg_tdiv,
            Int.neg_neg]
        have hs : (decide (a < 0) != decide (b < 0)) = true := by simp [ha, hbn]
        rw [e1, e2, hs]
        simp
    · by_cases hbn : b < 0
      · -- a ≥ 0, b < 0: -(a / (-b)) = tdiv a b
        have h1 : HostRbAbs a = a := by simp [HostRbAbs, ha]
        have h2 : HostRbAbs b = -b := by simp [HostRbAbs, hbn]
        have e1 : Int.fdiv (HostRbAbs a) (HostRbAbs b) = a / (-b) := by
          rw [h1, h2]; exact Int.fdiv_eq_ediv_of_nonneg _ (by omega)
        have e2 : a.tdiv b = -(a / (-b)) := by
          rw [← Int.tdiv_eq_ediv_of_nonneg (show (0:Int) ≤ a by omega), ← Int.tdiv_neg,
            Int.neg_neg]
        have hs : (decide (a < 0) != decide (b < 0)) = true := by simp [ha, hbn]
        rw [e1, e2, hs]
        simp
      · -- a ≥ 0, b > 0: a / b = tdiv a b
        have h1 : HostRbAbs a = a := by simp [HostRbAbs, ha]
        have h2 : HostRbAbs b = b := by simp [HostRbAbs, hbn]
        have e1 : Int.fdiv (HostRbAbs a) (HostRbAbs b) = a / b := by
          rw [h1, h2]; exact Int.fdiv_eq_ediv_of_nonneg _ (by omega)
        have e2 : a.tdiv b = a / b := Int.tdiv_eq_ediv_of_nonneg (by omega)
        have hs : (decide (a < 0) != decide (b < 0)) = false := by simp [ha, hbn]
        rw [e1, e2, hs]
        simp

/-- `sint_mod` is `Int.tmod` (`BitVec.srem`'s `toInt`). -/
theorem rb_sint_mod_eq_tmod (a b : Int) : rb_sint_mod a b = a.tmod b := by
  by_cases hb : b = 0
  · subst hb; simp [rb_sint_mod]
  · unfold rb_sint_mod
    simp only [hb, ↓reduceIte]
    rw [rb_sint_div_eq_tdiv, Int.tmod_def, Int.mul_comm (a.tdiv b) b]

/-- Two integers in `[-H, H)` that agree modulo `M = 2H` are equal. -/
theorem eq_of_range_cong {H M a b : Int} (hM : M = 2 * H)
    (ha1 : -H ≤ a) (ha2 : a < H) (hb1 : -H ≤ b) (hb2 : b < H) (hab : a % M = b % M) : a = b := by
  have hdvd : M ∣ (a - b) :=
    Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hab, Int.sub_self, Int.zero_emod])
  have h0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd (by omega)
  omega

/-- `backendWrapRb (k+1) z` in closed form: `(z + 2^k) % 2^(k+1) - 2^k`. -/
theorem wrap_val (k : Nat) (z : Int) :
    backendWrapRb (k + 1) z = (z + 2 ^ k) % (2:Int) ^ (k + 1) - 2 ^ k := by
  unfold backendWrapRb HostRbBitAnd
  simp only [Nat.add_sub_cancel]
  rw [show (2:Int) ^ (k + 1) - 1 + 1 = 2 ^ (k + 1) by omega]

/-- The backend wrap always lands in the signed range `[-2^(bits-1), 2^(bits-1))`. -/
theorem wrap_range (bits : Nat) (hb : 1 ≤ bits) (z : Int) :
    -(2 ^ (bits - 1) : Int) ≤ backendWrapRb bits z ∧ backendWrapRb bits z < 2 ^ (bits - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, bits = k + 1 := ⟨bits - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [wrap_val]
  have hk : (0:Int) < 2 ^ k := by exact_mod_cast Nat.two_pow_pos k
  have hpow : (2:Int) ^ (k + 1) = 2 ^ k * 2 := Int.pow_succ 2 k
  have h0 := Int.emod_nonneg (z + 2 ^ k) (show (2:Int) ^ (k + 1) ≠ 0 by omega)
  have h1 := Int.emod_lt_of_pos (z + 2 ^ k) (show (0:Int) < 2 ^ (k + 1) by omega)
  constructor <;> omega

/-- The backend wrap is congruent to its argument modulo `2^bits`. -/
theorem wrap_cong (bits : Nat) (hb : 1 ≤ bits) (z : Int) :
    backendWrapRb bits z % (2:Int) ^ bits = z % (2:Int) ^ bits := by
  obtain ⟨k, rfl⟩ : ∃ k, bits = k + 1 := ⟨bits - 1, by omega⟩
  rw [wrap_val, Int.emod_def (z + 2 ^ k) ((2:Int) ^ (k + 1))]
  have e : z + 2 ^ k - (2:Int) ^ (k + 1) * ((z + 2 ^ k) / (2:Int) ^ (k + 1)) - 2 ^ k
      = z + (2:Int) ^ (k + 1) * (-((z + 2 ^ k) / (2:Int) ^ (k + 1))) := by
    rw [Int.mul_neg]; omega
  rw [e, Int.add_mul_emod_self_left]

theorem two_le_pow_succ (k : Nat) : (2:Int) ≤ 2 ^ (k + 1) := by
  rw [Int.pow_succ]
  have : (0:Int) < 2 ^ k := by exact_mod_cast Nat.two_pow_pos k
  omega

/-- `n & 1 ≠ 0` (Ruby, `HostRbBitAnd` with mask 1) is `n` odd. -/
theorem hpar (n : Nat) : HostRbBitAnd (n : Int) 1 ≠ 0 ↔ n % 2 = 1 := by
  unfold HostRbBitAnd
  show (n : Int) % 2 ≠ 0 ↔ n % 2 = 1
  constructor <;> intro h <;> omega

/-- Congruence of products modulo `M`. -/
theorem emod_mul_congr {M a b c d : Int} (h1 : a % M = c % M) (h2 : b % M = d % M) :
    (a * b) % M = (c * d) % M := by
  rw [Int.mul_emod a b M, h1, h2, Int.mul_emod c d M]

/-- Congruence of powers modulo `M`. -/
theorem emod_pow_congr {M x y : Int} (h : x % M = y % M) (m : Nat) :
    x ^ m % M = y ^ m % M := by
  induction m with
  | zero => rw [Int.pow_zero, Int.pow_zero]
  | succ m ih => rw [Int.pow_succ, Int.pow_succ]; exact emod_mul_congr ih h

/-- `sint_pow`'s loop keeps its accumulator and base in `[-H, H)`. -/
theorem loop_range (bits : Nat) (hb : 1 ≤ bits) : ∀ (n : Nat) (acc base : Int),
    -(2 ^ (bits - 1) : Int) ≤ acc → acc < 2 ^ (bits - 1) →
    -(2 ^ (bits - 1) : Int) ≤ rb_sint_pow_loop bits n acc base ∧
      rb_sint_pow_loop bits n acc base < 2 ^ (bits - 1) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro acc base h1 h2
    rw [rb_sint_pow_loop]
    by_cases hn : n = 0
    · subst hn
      simp only [↓reduceDIte]
      exact ⟨h1, h2⟩
    · simp only [hn, ↓reduceDIte]
      refine ih (n / 2) (by omega) _ _ ?_ ?_
      · split
        · exact (wrap_range bits hb _).1
        · exact h1
      · split
        · exact (wrap_range bits hb _).2
        · exact h2

/-- `sint_pow`'s loop is `acc * base^n` modulo `2^bits`. -/
theorem loop_emod (bits : Nat) (hb : 1 ≤ bits) : ∀ (n : Nat) (acc base : Int),
    rb_sint_pow_loop bits n acc base % (2:Int) ^ bits = (acc * base ^ n) % (2:Int) ^ bits := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro acc base
    rw [rb_sint_pow_loop]
    by_cases hn : n = 0
    · subst hn
      simp only [↓reduceDIte, Int.pow_zero, Int.mul_one]
    · simp only [hn, ↓reduceDIte]
      rw [ih (n / 2) (by omega)]
      refine (emod_mul_congr (c := acc * base ^ (n % 2)) (d := (base * base) ^ (n / 2)) ?_
        (emod_pow_congr (y := base * base) ?_ (n / 2))).trans ?_
      · split
        · rename_i hc
          rw [(hpar n).mp hc, Int.pow_one]
          exact wrap_cong bits hb (acc * base)
        · rename_i hc
          have hev : n % 2 = 0 := by
            have : ¬ n % 2 = 1 := fun h2 => hc ((hpar n).mpr h2)
            omega
          rw [hev, Int.pow_zero, Int.mul_one]
      · exact wrap_cong bits hb (base * base)
      · have hsq : base ^ 2 = base * base := by rw [Int.pow_succ, Int.pow_one]
        rw [← hsq, ← Int.pow_mul, Int.mul_assoc, ← Int.pow_add,
          show n % 2 + 2 * (n / 2) = n by omega]

/-- From `acc = 1`, `sint_pow` is in range and is `a^n` modulo `2^bits`. -/
theorem rb_sint_pow_range_cong (bits : Nat) (hb : 2 ≤ bits) (a : Int) (n : Nat) :
    -(2 ^ (bits - 1) : Int) ≤ rb_sint_pow bits a n ∧ rb_sint_pow bits a n < 2 ^ (bits - 1) ∧
      rb_sint_pow bits a n % (2:Int) ^ bits = (a ^ n) % (2:Int) ^ bits := by
  have h2 : (2:Int) ≤ 2 ^ (bits - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, bits = k + 2 := ⟨bits - 2, by omega⟩
    have e : k + 2 - 1 = k + 1 := by omega
    rw [e]
    exact two_le_pow_succ k
  have hone1 : -(2 ^ (bits - 1) : Int) ≤ 1 := by omega
  have hone2 : (1:Int) < 2 ^ (bits - 1) := by omega
  have hl := loop_range bits (by omega) n 1 a hone1 hone2
  have hc := loop_emod bits (by omega) n 1 a
  rw [Int.one_mul] at hc
  exact ⟨hl.1, hl.2, hc⟩

/-- `(2:Int)^w` as a cast of the `Nat` power, which `Int.bmod` and `Int.bmod_emod` use. -/
theorem pow_cast_nat (w : Nat) : (2:Int) ^ w = ((2 ^ w : Nat) : Int) := by simp

/-- `bmod` reduces modulo `2^w` (`Int.bmod` takes a `Nat` modulus). -/
theorem bmod_emod_pow (z : Int) (w : Nat) :
    z.bmod (2 ^ w) % (2:Int) ^ w = z % (2:Int) ^ w := by
  rw [pow_cast_nat w, Int.bmod_emod]

/-- `BitVec` power, as `IntN.pow` is: `x ^ (n+1) = x^n * x`. -/
def bvpow {w : Nat} (x : BitVec w) : Nat → BitVec w
  | 0 => 1
  | n + 1 => bvpow x n * x

/-- Modulo `2^w`, `bvpow` is `x.toInt ^ n`. -/
theorem bvpow_cong {w : Nat} (hone : (1 : BitVec w).toInt = 1) (x : BitVec w) (n : Nat) :
    (bvpow x n).toInt % (2:Int) ^ w = (x.toInt ^ n) % (2:Int) ^ w := by
  induction n with
  | zero =>
    show (1 : BitVec w).toInt % (2:Int) ^ w = (x.toInt ^ 0) % (2:Int) ^ w
    rw [hone, Int.pow_zero]
  | succ n ih =>
    show (bvpow x n * x).toInt % (2:Int) ^ w = (x.toInt ^ (n + 1)) % (2:Int) ^ w
    rw [BitVec.toInt_mul, bmod_emod_pow, Int.pow_succ]
    exact emod_mul_congr ih rfl

/-- The shift amount `sint_shift` against `smod` by the width `k` (Lean's `IntN.shiftLeft`
takes `b.toBitVec.smod width`). -/
theorem sint_shift_gen {w k : Nat} (y : BitVec w) (hk : (BitVec.ofNat w k).toInt = (k : Int))
    (hk0 : 0 < k) :
    rb_sint_shift y.toInt k = (y.smod (BitVec.ofNat w k)).toInt := by
  have hkI : (0:Int) ≤ (k : Int) := by omega
  have hs : (y.smod (BitVec.ofNat w k)).toInt = y.toInt % (k : Int) := by
    rw [BitVec.toInt_smod, hk, Int.fmod_eq_emod_of_nonneg _ hkI]
  rw [hs]
  unfold rb_sint_shift HostRbFloorMod
  rw [Int.fmod_eq_emod_of_nonneg _ hkI, Int.fmod_eq_emod_of_nonneg _ hkI]
  rw [show y.toInt % (k : Int) + (k : Int) = y.toInt % (k : Int) + (k : Int) * 1 by
    rw [Int.mul_one], Int.add_mul_emod_self_left, Int.emod_emod]

/-! ### Per-width facts: `Int8`, `Int16`, `Int32`, `Int64` (Lean's `IntN` primitives) -/

/-- `Int8.pow` modulo `2^8` is `x.toInt ^ n` (`IntN.pow` is `bvpow`). -/
theorem int8_pow_toBitVec (x : Int8) (n : Nat) :
    (Int8.pow x n).toBitVec = bvpow x.toBitVec n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (Int8.pow x n).toBitVec * x.toBitVec = bvpow x.toBitVec (n + 1)
    rw [ih]
    rfl

theorem int8_pow_cong (x : Int8) (n : Nat) :
    (Int8.pow x n).toInt % (2:Int) ^ 8 = (x.toInt ^ n) % (2:Int) ^ 8 := by
  have h := bvpow_cong (w := 8) (by decide) x.toBitVec n
  rw [← int8_pow_toBitVec] at h
  exact h

/-- `sint_pow` at width 8 is `Int8.pow`. -/
theorem rb_sint_pow_eq_int8 (x : Int8) (n : Nat) :
    rb_sint_pow 8 x.toInt n = (Int8.pow x n).toInt := by
  obtain ⟨h1, h2, h3⟩ := rb_sint_pow_range_cong 8 (by decide) x.toInt n
  have l1 := BitVec.le_toInt (Int8.pow x n).toBitVec
  have l2 := BitVec.toInt_lt (x := (Int8.pow x n).toBitVec)
  exact eq_of_range_cong (H := (2:Int) ^ (8 - 1)) (M := (2:Int) ^ 8) (by decide)
    h1 h2 l1 l2 (h3.trans (int8_pow_cong x n).symm)

/-- `sint_div`, wrapped as the backend emits it, is `Int8.div`. -/
theorem rb_sint_div_wrap_int8 (x y : Int8) :
    backendWrapRb 8 (rb_sint_div x.toInt y.toInt) = (Int8.div x y).toInt := by
  rw [rb_sint_div_eq_tdiv]
  have hsd : (Int8.div x y).toInt = (x.toInt.tdiv y.toInt).bmod (2 ^ 8) :=
    BitVec.toInt_sdiv _ _
  have hcong : (Int8.div x y).toInt % (2:Int) ^ 8 = x.toInt.tdiv y.toInt % (2:Int) ^ 8 := by
    rw [hsd]
    exact bmod_emod_pow _ _
  have wr := wrap_range 8 (by decide) (x.toInt.tdiv y.toInt)
  have l1 := BitVec.le_toInt (Int8.div x y).toBitVec
  have l2 := BitVec.toInt_lt (x := (Int8.div x y).toBitVec)
  exact eq_of_range_cong (H := (2:Int) ^ (8 - 1)) (M := (2:Int) ^ 8) (by decide)
    wr.1 wr.2 l1 l2 ((wrap_cong 8 (by decide) _).trans hcong.symm)

/-- `sint_mod` is `Int8.mod` (`BitVec.srem`). -/
theorem rb_sint_mod_eq_int8 (x y : Int8) :
    rb_sint_mod x.toInt y.toInt = (Int8.mod x y).toInt := by
  rw [rb_sint_mod_eq_tmod]
  exact (BitVec.toInt_srem _ _).symm

/-- The shift amount of `sint_shift` at width 8 is `Int8`'s `smod 8`. -/
theorem rb_sint_shift_eq_int8 (y : Int8) :
    rb_sint_shift y.toInt 8 = (y.toBitVec.smod (BitVec.ofNat 8 8)).toInt :=
  sint_shift_gen y.toBitVec (by decide) (by decide)

/-- `Int16.pow` modulo `2^16` is `x.toInt ^ n` (`IntN.pow` is `bvpow`). -/
theorem int16_pow_toBitVec (x : Int16) (n : Nat) :
    (Int16.pow x n).toBitVec = bvpow x.toBitVec n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (Int16.pow x n).toBitVec * x.toBitVec = bvpow x.toBitVec (n + 1)
    rw [ih]
    rfl

theorem int16_pow_cong (x : Int16) (n : Nat) :
    (Int16.pow x n).toInt % (2:Int) ^ 16 = (x.toInt ^ n) % (2:Int) ^ 16 := by
  have h := bvpow_cong (w := 16) (by decide) x.toBitVec n
  rw [← int16_pow_toBitVec] at h
  exact h

/-- `sint_pow` at width 16 is `Int16.pow`. -/
theorem rb_sint_pow_eq_int16 (x : Int16) (n : Nat) :
    rb_sint_pow 16 x.toInt n = (Int16.pow x n).toInt := by
  obtain ⟨h1, h2, h3⟩ := rb_sint_pow_range_cong 16 (by decide) x.toInt n
  have l1 := BitVec.le_toInt (Int16.pow x n).toBitVec
  have l2 := BitVec.toInt_lt (x := (Int16.pow x n).toBitVec)
  exact eq_of_range_cong (H := (2:Int) ^ (16 - 1)) (M := (2:Int) ^ 16) (by decide)
    h1 h2 l1 l2 (h3.trans (int16_pow_cong x n).symm)

/-- `sint_div`, wrapped as the backend emits it, is `Int16.div`. -/
theorem rb_sint_div_wrap_int16 (x y : Int16) :
    backendWrapRb 16 (rb_sint_div x.toInt y.toInt) = (Int16.div x y).toInt := by
  rw [rb_sint_div_eq_tdiv]
  have hsd : (Int16.div x y).toInt = (x.toInt.tdiv y.toInt).bmod (2 ^ 16) :=
    BitVec.toInt_sdiv _ _
  have hcong : (Int16.div x y).toInt % (2:Int) ^ 16 = x.toInt.tdiv y.toInt % (2:Int) ^ 16 := by
    rw [hsd]
    exact bmod_emod_pow _ _
  have wr := wrap_range 16 (by decide) (x.toInt.tdiv y.toInt)
  have l1 := BitVec.le_toInt (Int16.div x y).toBitVec
  have l2 := BitVec.toInt_lt (x := (Int16.div x y).toBitVec)
  exact eq_of_range_cong (H := (2:Int) ^ (16 - 1)) (M := (2:Int) ^ 16) (by decide)
    wr.1 wr.2 l1 l2 ((wrap_cong 16 (by decide) _).trans hcong.symm)

/-- `sint_mod` is `Int16.mod` (`BitVec.srem`). -/
theorem rb_sint_mod_eq_int16 (x y : Int16) :
    rb_sint_mod x.toInt y.toInt = (Int16.mod x y).toInt := by
  rw [rb_sint_mod_eq_tmod]
  exact (BitVec.toInt_srem _ _).symm

/-- The shift amount of `sint_shift` at width 16 is `Int16`'s `smod 16`. -/
theorem rb_sint_shift_eq_int16 (y : Int16) :
    rb_sint_shift y.toInt 16 = (y.toBitVec.smod (BitVec.ofNat 16 16)).toInt :=
  sint_shift_gen y.toBitVec (by decide) (by decide)

/-- `Int32.pow` modulo `2^32` is `x.toInt ^ n` (`IntN.pow` is `bvpow`). -/
theorem int32_pow_toBitVec (x : Int32) (n : Nat) :
    (Int32.pow x n).toBitVec = bvpow x.toBitVec n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (Int32.pow x n).toBitVec * x.toBitVec = bvpow x.toBitVec (n + 1)
    rw [ih]
    rfl

theorem int32_pow_cong (x : Int32) (n : Nat) :
    (Int32.pow x n).toInt % (2:Int) ^ 32 = (x.toInt ^ n) % (2:Int) ^ 32 := by
  have h := bvpow_cong (w := 32) (by decide) x.toBitVec n
  rw [← int32_pow_toBitVec] at h
  exact h

/-- `sint_pow` at width 32 is `Int32.pow`. -/
theorem rb_sint_pow_eq_int32 (x : Int32) (n : Nat) :
    rb_sint_pow 32 x.toInt n = (Int32.pow x n).toInt := by
  obtain ⟨h1, h2, h3⟩ := rb_sint_pow_range_cong 32 (by decide) x.toInt n
  have l1 := BitVec.le_toInt (Int32.pow x n).toBitVec
  have l2 := BitVec.toInt_lt (x := (Int32.pow x n).toBitVec)
  exact eq_of_range_cong (H := (2:Int) ^ (32 - 1)) (M := (2:Int) ^ 32) (by decide)
    h1 h2 l1 l2 (h3.trans (int32_pow_cong x n).symm)

/-- `sint_div`, wrapped as the backend emits it, is `Int32.div`. -/
theorem rb_sint_div_wrap_int32 (x y : Int32) :
    backendWrapRb 32 (rb_sint_div x.toInt y.toInt) = (Int32.div x y).toInt := by
  rw [rb_sint_div_eq_tdiv]
  have hsd : (Int32.div x y).toInt = (x.toInt.tdiv y.toInt).bmod (2 ^ 32) :=
    BitVec.toInt_sdiv _ _
  have hcong : (Int32.div x y).toInt % (2:Int) ^ 32 = x.toInt.tdiv y.toInt % (2:Int) ^ 32 := by
    rw [hsd]
    exact bmod_emod_pow _ _
  have wr := wrap_range 32 (by decide) (x.toInt.tdiv y.toInt)
  have l1 := BitVec.le_toInt (Int32.div x y).toBitVec
  have l2 := BitVec.toInt_lt (x := (Int32.div x y).toBitVec)
  exact eq_of_range_cong (H := (2:Int) ^ (32 - 1)) (M := (2:Int) ^ 32) (by decide)
    wr.1 wr.2 l1 l2 ((wrap_cong 32 (by decide) _).trans hcong.symm)

/-- `sint_mod` is `Int32.mod` (`BitVec.srem`). -/
theorem rb_sint_mod_eq_int32 (x y : Int32) :
    rb_sint_mod x.toInt y.toInt = (Int32.mod x y).toInt := by
  rw [rb_sint_mod_eq_tmod]
  exact (BitVec.toInt_srem _ _).symm

/-- The shift amount of `sint_shift` at width 32 is `Int32`'s `smod 32`. -/
theorem rb_sint_shift_eq_int32 (y : Int32) :
    rb_sint_shift y.toInt 32 = (y.toBitVec.smod (BitVec.ofNat 32 32)).toInt :=
  sint_shift_gen y.toBitVec (by decide) (by decide)

/-- `Int64.pow` modulo `2^64` is `x.toInt ^ n` (`IntN.pow` is `bvpow`). -/
theorem int64_pow_toBitVec (x : Int64) (n : Nat) :
    (Int64.pow x n).toBitVec = bvpow x.toBitVec n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (Int64.pow x n).toBitVec * x.toBitVec = bvpow x.toBitVec (n + 1)
    rw [ih]
    rfl

theorem int64_pow_cong (x : Int64) (n : Nat) :
    (Int64.pow x n).toInt % (2:Int) ^ 64 = (x.toInt ^ n) % (2:Int) ^ 64 := by
  have h := bvpow_cong (w := 64) (by decide) x.toBitVec n
  rw [← int64_pow_toBitVec] at h
  exact h

/-- `sint_pow` at width 64 is `Int64.pow`. -/
theorem rb_sint_pow_eq_int64 (x : Int64) (n : Nat) :
    rb_sint_pow 64 x.toInt n = (Int64.pow x n).toInt := by
  obtain ⟨h1, h2, h3⟩ := rb_sint_pow_range_cong 64 (by decide) x.toInt n
  have l1 := BitVec.le_toInt (Int64.pow x n).toBitVec
  have l2 := BitVec.toInt_lt (x := (Int64.pow x n).toBitVec)
  exact eq_of_range_cong (H := (2:Int) ^ (64 - 1)) (M := (2:Int) ^ 64) (by decide)
    h1 h2 l1 l2 (h3.trans (int64_pow_cong x n).symm)

/-- `sint_div`, wrapped as the backend emits it, is `Int64.div`. -/
theorem rb_sint_div_wrap_int64 (x y : Int64) :
    backendWrapRb 64 (rb_sint_div x.toInt y.toInt) = (Int64.div x y).toInt := by
  rw [rb_sint_div_eq_tdiv]
  have hsd : (Int64.div x y).toInt = (x.toInt.tdiv y.toInt).bmod (2 ^ 64) :=
    BitVec.toInt_sdiv _ _
  have hcong : (Int64.div x y).toInt % (2:Int) ^ 64 = x.toInt.tdiv y.toInt % (2:Int) ^ 64 := by
    rw [hsd]
    exact bmod_emod_pow _ _
  have wr := wrap_range 64 (by decide) (x.toInt.tdiv y.toInt)
  have l1 := BitVec.le_toInt (Int64.div x y).toBitVec
  have l2 := BitVec.toInt_lt (x := (Int64.div x y).toBitVec)
  exact eq_of_range_cong (H := (2:Int) ^ (64 - 1)) (M := (2:Int) ^ 64) (by decide)
    wr.1 wr.2 l1 l2 ((wrap_cong 64 (by decide) _).trans hcong.symm)

/-- `sint_mod` is `Int64.mod` (`BitVec.srem`). -/
theorem rb_sint_mod_eq_int64 (x y : Int64) :
    rb_sint_mod x.toInt y.toInt = (Int64.mod x y).toInt := by
  rw [rb_sint_mod_eq_tmod]
  exact (BitVec.toInt_srem _ _).symm

/-- The shift amount of `sint_shift` at width 64 is `Int64`'s `smod 64`. -/
theorem rb_sint_shift_eq_int64 (y : Int64) :
    rb_sint_shift y.toInt 64 = (y.toBitVec.smod (BitVec.ofNat 64 64)).toInt :=
  sint_shift_gen y.toBitVec (by decide) (by decide)

/-! ## `int_to_nat` (Ruby only) -/

/- source: runtime/rb/lib/leanto/runtime.rb
def int_to_nat(a) = a.negative? ? 0 : a
-/
def rb_int_to_nat (a : Int) : Int := if a < 0 then 0 else a

/-- `int_to_nat` is `Int.toNat` (`EvalPrim.lean`: `int_to_nat`), as an `Int`. -/
theorem rb_int_to_nat_eq (a : Int) : rb_int_to_nat a = (a.toNat : Int) := by
  by_cases h : a < 0
  · simp [rb_int_to_nat, h, Int.toNat_of_nonpos (show a ≤ 0 by omega)]
  · simp only [rb_int_to_nat, h, ↓reduceIte, Int.toNat_of_nonneg (show 0 ≤ a by omega)]

/-! ## Inline operators: the printers in `Leanto/Backend/Ruby.lean`

`uintPrim` prints each unsigned operation as Ruby integer arithmetic masked to its width
(`& (2^w - 1)`); `sintPrim` sign-wraps each signed result (`backendWrapRb`, the printer's
`((e + H) & M) - H`). Each printed form is modelled over the host operations (H2, H4,
H8-H11) and proved equal to the `UIntN` / `IntN` operation that `Leanto/IR/EvalPrim.lean`
evaluates it with, at widths 8, 16, 32 and 64. The width-generic facts are in
`Correctness/Runtime/FixedWidth.lean`.

Scope: the operator semantics are modelled. The operand precedences and parentheses the
printer inserts are not modelled: the printed text is taken to parse as the arithmetic it
stands for. Not covered here: the `sint<s>_to_sint<t>` wrap (`to_sint<t>`), `of_bool`, the
`sint` `of_nat` / `of_uint` printers (they print the same wrap as `of_int`, which is proved, but
are not stated separately), the `uint` `to_nat` printer (the identity), floats, repr, and the
JSON codecs.

-/



/- source: Leanto/Backend/Ruby.lean
  let wrap (e : String) : String := s!"({e}) & {mask bits}"
-/

/- source: Leanto/Backend/Ruby.lean
  match name, as with
  | "add", _ => return some (wrap (← bin "+" 14), 12)
  | "sub", _ => return some (wrap (← bin "-" 14), 12)
  | "mul", _ => return some (wrap (← bin "*" 15), 12)
  | "div", [a, b] => return some (s!"{← rt (IR.Prim.name .nat_div)}({← args [a, b]})", 19)
  | "mod", [a, b] => return some (s!"{← rt (IR.Prim.name .nat_mod)}({← args [a, b]})", 19)
  | "and", _ => return some (← bit "&", 12)
  | "or", _ => return some (← bit "|", 11)
  | "xor", _ => return some (← bit "^", 11)
  -- Lean shifts by the amount modulo the width
  | "shl", [a, b] => return some (wrap s!"{← bitOperand a} << {← shiftBy b bits}", 12)
  | "shr", [a, b] => return some (s!"{← bitOperand a} >> {← shiftBy b bits}", 13)
  | "not", [a] => return some (s!"~{← expr a 17} & {mask bits}", 12)
  | "eq", _ => return some (← bin "==" 10, 9)
  | "lt", _ => return some (← bin "<" 11, 10)
  | "le", _ => return some (← bin "<=" 11, 10)
  | "to_nat", [a] => return some (← exprP a)
  | "of_nat", [a] => return some (s!"{← bitOperand a} & {mask bits}", 12)
  | _, _ => return none
-/

/- source: Leanto/Backend/Ruby.lean
  let wrap (e : String) : String := s!"((({e}) + {half}) & {m}) - {half}"
-/

/- source: Leanto/Backend/Ruby.lean
  match name, as with
  | "add", _ => return some (wrap (← bin "+" 14), 12)
  | "sub", _ => return some (wrap (← bin "-" 14), 12)
  | "mul", _ => return some (wrap (← bin "*" 15), 12)
  | "div", [a, b] => return some (wrap s!"{← rt "sint_div"}({← args [a, b]})", 19)
  | "mod", [a, b] => return some (wrap s!"{← rt "sint_mod"}({← args [a, b]})", 19)
  | "and", _ => return some (wrap (← bin "&" 12), 8)
  | "or", _ => return some (wrap (← bin "|" 11), 7)
  | "xor", _ => return some (wrap (← bin "^" 11), 7)
  | "shl", [a, b] => return some (wrap s!"{← expr a 16} << {← shiftBy b}", 12)
  | "shr", [a, b] => return some (wrap s!"{← expr a 16} >> {← shiftBy b}", 13)
  | "not", [a] => return some (wrap s!"~{← expr a 17}", 12)
  | "neg", [a] => do
    let s ← expr a 16
    return some (wrap s!"-{if s.startsWith "-" then s!"({s})" else s}", 12)
  | "abs", [a] => return some (wrap s!"{← expr a 19}.abs", 12)
  | "pow", [a, b] => return some (wrap s!"{← rt "sint_pow"}({bits}, {← args [a, b]})", 19)
  | "eq", _ => return some (← bin "==" 10, 9)
  | "lt", _ => return some (← bin "<" 11, 10)
  | "le", _ => return some (← bin "<=" 11, 10)
  | "to_nat", [a] => return some (s!"[0, {← expr a 1}].max", 19)
  | "to_int", [a] => return some (← exprP a)
  | "to_uint", [a] => return some (s!"({← expr a 1}) & {m}", 12)
  | "of_nat", [a] | "of_uint", [a] => return some (wrap (← expr a 1), 12)
  | "of_int", [a] => return some (wrap (← expr a 1), 12)
  | "of_bool", [a] => return some (s!"{← expr a 1} ? 1 : 0", 3)
  | name', [a] =>
    if name'.startsWith "to_sint" then
      -- `sint<s>_to_sint<t>`: truncate to the target width `t` (in the name)
      let toBits := (name'.drop 7).toNat!
      let th2 := 2 ^ (toBits - 1)
      let tm := mask toBits
      return some (s!"(({← expr a 1} + {th2}) & {tm}) - {th2}", 12)
    else return none
  | _, _ => return none
-/

/-- H8: `&`, `|`, `^` on nonnegative `int`s are the bitwise operations on their binary digits. -/
-- model: Ruby reference, "Binary bitwise operations" (nonnegative operands).
def HostRbAndNat (a b : Nat) : Nat := a &&& b
def HostRbOrNat (a b : Nat) : Nat := a ||| b
def HostRbXorNat (a b : Nat) : Nat := a ^^^ b

/-- H9: `&`, `|`, `^` on signed `int`s are infinite two's complement. On `w`-bit operands the
result is the `w`-bit two's-complement result. Trusted: Lean 4.36 has no `Int` bitwise
operation to derive it from; the Lean side is the `BitVec` operation itself. -/
-- model: Ruby reference, "Binary bitwise operations" (infinite two's complement, in range).
def HostRbSigned {w : Nat} (f : BitVec w → BitVec w → BitVec w) (a b : Int) : Int :=
  (f (BitVec.ofInt w a) (BitVec.ofInt w b)).toInt

/-- H10: `a << k` for a nonnegative count `k` is `a * 2^k`. -/
-- model: Ruby reference, "Shifting operations".
def HostRbShl (a : Int) (k : Nat) : Int := a * 2 ^ k

/-- H2 applied to `>>`: `a >> k` is floor division by `2^k`. -/
-- model: Ruby reference, "Shifting operations": `a >> k` is `a // 2**k`.
def HostRbShr (a : Int) (k : Nat) : Int := HostRbFloorDiv a (2 ^ k)

/-- H11: `~a` is `-a - 1` (two's complement). -/
-- model: Ruby reference, "Unary arithmetic and bitwise operations".
def HostRbNot (a : Int) : Int := -a - 1

/-- The masked `&` with `2^w - 1` is the residue mod `2^w` (H4). -/
theorem rb_mask (w : Nat) (a : Int) : HostRbBitAnd a (2 ^ w - 1) = a % (2:Int) ^ w := by
  unfold HostRbBitAnd
  rw [show (2:Int) ^ w - 1 + 1 = 2 ^ w by omega]

/-- The printed `uint` shift amount: `b % w`, read as a `Nat` (`b` is nonnegative). -/
def rb_uint_amt (w : Nat) (b : Int) : Nat := (HostRbFloorMod b (w : Int)).toNat

theorem rb_uint_amt_eq (w y : Nat) : rb_uint_amt w (y : Int) = y % w := by
  unfold rb_uint_amt HostRbFloorMod
  rw [Int.fmod_eq_emod_of_nonneg _ (Int.natCast_nonneg _), ← Int.natCast_emod, Int.toNat_natCast]

/-- The printed `sint` shift amount for a literal `k` is `k % w`, the same value `rb_sint_shift`
gives (so one model covers both printed branches). -/
theorem rb_sint_amt_lit (k : Int) (w : Nat) :
    rb_sint_shift k w = k % (w : Int) := by
  unfold rb_sint_shift HostRbFloorMod
  rw [Int.fmod_eq_emod_of_nonneg _ (Int.natCast_nonneg _),
    Int.fmod_eq_emod_of_nonneg _ (Int.natCast_nonneg _)]
  rw [show k % (w : Int) + (w : Int) = k % (w : Int) + (w : Int) * 1 by rw [Int.mul_one],
    Int.add_mul_emod_self_left, Int.emod_emod]

/-! ### Unsigned operators: printed `Int` forms, each equal to the `BitVec` value -/

def rb_u_add (w : Nat) (a b : Int) : Int := HostRbBitAnd (a + b) (2 ^ w - 1)
def rb_u_sub (w : Nat) (a b : Int) : Int := HostRbBitAnd (a - b) (2 ^ w - 1)
def rb_u_mul (w : Nat) (a b : Int) : Int := HostRbBitAnd (a * b) (2 ^ w - 1)
def rb_u_div (a b : Int) : Int := rb_nat_div a b
def rb_u_mod (a b : Int) : Int := rb_nat_mod a b
def rb_u_and (a b : Int) : Int := ((HostRbAndNat a.toNat b.toNat : Nat) : Int)
def rb_u_or (a b : Int) : Int := ((HostRbOrNat a.toNat b.toNat : Nat) : Int)
def rb_u_xor (a b : Int) : Int := ((HostRbXorNat a.toNat b.toNat : Nat) : Int)
def rb_u_shl (w : Nat) (a b : Int) : Int := HostRbBitAnd (HostRbShl a (rb_uint_amt w b)) (2 ^ w - 1)
def rb_u_shr (w : Nat) (a b : Int) : Int := HostRbShr a (rb_uint_amt w b)
def rb_u_not (w : Nat) (a : Int) : Int := HostRbBitAnd (HostRbNot a) (2 ^ w - 1)
def rb_u_of_nat (w : Nat) (a : Int) : Int := HostRbBitAnd a (2 ^ w - 1)

theorem rb_u_add_eq (w : Nat) (x y : BitVec w) :
    rb_u_add w (x.toNat : Int) (y.toNat : Int) = ((x + y).toNat : Int) := by
  unfold rb_u_add; rw [rb_mask]; exact (FixedWidth.uint_add w x y).symm

theorem rb_u_sub_eq (w : Nat) (x y : BitVec w) :
    rb_u_sub w (x.toNat : Int) (y.toNat : Int) = ((x - y).toNat : Int) := by
  unfold rb_u_sub; rw [rb_mask]; exact (FixedWidth.uint_sub w x y).symm

theorem rb_u_mul_eq (w : Nat) (x y : BitVec w) :
    rb_u_mul w (x.toNat : Int) (y.toNat : Int) = ((x * y).toNat : Int) := by
  unfold rb_u_mul; rw [rb_mask]; exact (FixedWidth.uint_mul w x y).symm

theorem rb_u_div_eq (w : Nat) (x y : BitVec w) :
    rb_u_div (x.toNat : Int) (y.toNat : Int) = ((x.udiv y).toNat : Int) := by
  unfold rb_u_div; rw [rb_nat_div_eq]; exact congrArg (fun n : Nat => (n : Int)) BitVec.toNat_udiv.symm

theorem rb_u_mod_eq (w : Nat) (x y : BitVec w) :
    rb_u_mod (x.toNat : Int) (y.toNat : Int) = ((x.umod y).toNat : Int) := by
  unfold rb_u_mod; rw [rb_nat_mod_eq]; exact congrArg (fun n : Nat => (n : Int)) BitVec.toNat_umod.symm

theorem rb_u_and_eq (w : Nat) (x y : BitVec w) :
    rb_u_and (x.toNat : Int) (y.toNat : Int) = ((x &&& y).toNat : Int) := by
  unfold rb_u_and HostRbAndNat
  rw [Int.toNat_natCast, Int.toNat_natCast, ← BitVec.toNat_and]

theorem rb_u_or_eq (w : Nat) (x y : BitVec w) :
    rb_u_or (x.toNat : Int) (y.toNat : Int) = ((x ||| y).toNat : Int) := by
  unfold rb_u_or HostRbOrNat
  rw [Int.toNat_natCast, Int.toNat_natCast, ← BitVec.toNat_or]

theorem rb_u_xor_eq (w : Nat) (x y : BitVec w) :
    rb_u_xor (x.toNat : Int) (y.toNat : Int) = ((x ^^^ y).toNat : Int) := by
  unfold rb_u_xor HostRbXorNat
  rw [Int.toNat_natCast, Int.toNat_natCast, ← BitVec.toNat_xor]

theorem rb_u_shl_eq (w : Nat) (x s : BitVec w) (y : Nat) (hs : s.toNat = y % w) :
    rb_u_shl w (x.toNat : Int) (y : Int) = ((x <<< s).toNat : Int) := by
  unfold rb_u_shl HostRbShl
  rw [rb_uint_amt_eq, rb_mask, FixedWidth.uint_shl w x s (y % w) hs]

theorem rb_u_shr_eq (w : Nat) (x s : BitVec w) (y : Nat) (hs : s.toNat = y % w) :
    rb_u_shr w (x.toNat : Int) (y : Int) = ((x >>> s).toNat : Int) := by
  unfold rb_u_shr HostRbShr HostRbFloorDiv
  rw [rb_uint_amt_eq, FixedWidth.uint_shr w x s (y % w) hs]

theorem rb_u_not_eq (w : Nat) (x : BitVec w) :
    rb_u_not w (x.toNat : Int) = ((~~~x).toNat : Int) := by
  unfold rb_u_not HostRbNot; rw [rb_mask]; exact (FixedWidth.uint_not w x).symm

theorem rb_u_of_nat_eq (w n : Nat) :
    rb_u_of_nat w (n : Int) = (((BitVec.ofNat w n).toNat : Nat) : Int) := by
  unfold rb_u_of_nat
  rw [rb_mask, BitVec.toNat_ofNat, FixedWidth.pow_cast_nat w, Int.natCast_emod]

theorem rb_u_lt_iff (w : Nat) (x y : BitVec w) :
    (x.toNat : Int) < (y.toNat : Int) ↔ x < y := by
  rw [BitVec.lt_def]; omega

theorem rb_u_le_iff (w : Nat) (x y : BitVec w) :
    (x.toNat : Int) ≤ (y.toNat : Int) ↔ x ≤ y := by
  rw [BitVec.le_def]; omega

theorem rb_u_eq_iff (w : Nat) (x y : BitVec w) :
    (x.toNat : Int) = (y.toNat : Int) ↔ x = y := by
  rw [← BitVec.toNat_inj]; omega

/-! ### Signed operators: printed sign wrap over `Int`, each equal to the `BitVec` value -/

def rb_s_add (w : Nat) (a b : Int) : Int := backendWrapRb w (a + b)
def rb_s_sub (w : Nat) (a b : Int) : Int := backendWrapRb w (a - b)
def rb_s_mul (w : Nat) (a b : Int) : Int := backendWrapRb w (a * b)
def rb_s_div (w : Nat) (a b : Int) : Int := backendWrapRb w (rb_sint_div a b)
def rb_s_mod (w : Nat) (a b : Int) : Int := backendWrapRb w (rb_sint_mod a b)
def rb_s_and (w : Nat) (a b : Int) : Int := backendWrapRb w (HostRbSigned (w := w) (· &&& ·) a b)
def rb_s_or (w : Nat) (a b : Int) : Int := backendWrapRb w (HostRbSigned (w := w) (· ||| ·) a b)
def rb_s_xor (w : Nat) (a b : Int) : Int := backendWrapRb w (HostRbSigned (w := w) (· ^^^ ·) a b)
def rb_s_shl (w : Nat) (a b : Int) : Int := backendWrapRb w (HostRbShl a (rb_sint_shift b w).toNat)
def rb_s_shr (w : Nat) (a b : Int) : Int := backendWrapRb w (HostRbShr a (rb_sint_shift b w).toNat)
def rb_s_not (w : Nat) (a : Int) : Int := backendWrapRb w (HostRbNot a)
def rb_s_neg (w : Nat) (a : Int) : Int := backendWrapRb w (-a)
def rb_s_abs (w : Nat) (a : Int) : Int := backendWrapRb w (HostRbAbs a)
def rb_s_pow (w : Nat) (a : Int) (n : Nat) : Int := backendWrapRb w (rb_sint_pow w a n)
def rb_s_to_nat (a : Int) : Int := max a 0
def rb_s_of_int (w : Nat) (a : Int) : Int := backendWrapRb w a

theorem rb_wrap_eq (w : Nat) (e : Int) : backendWrapRb w e = FixedWidth.sintWrap w e := by
  unfold backendWrapRb HostRbBitAnd FixedWidth.sintWrap
  rw [show (2:Int) ^ w - 1 + 1 = 2 ^ w by omega]

theorem rb_wrap_toInt (w : Nat) (hw : 1 ≤ w) (v : BitVec w) : backendWrapRb w v.toInt = v.toInt := by
  rw [rb_wrap_eq]
  exact FixedWidth.sintWrap_id w hw _ (BitVec.le_toInt v) (BitVec.toInt_lt (x := v))

theorem rb_s_add_eq (w : Nat) (hw : 1 ≤ w) (x y : BitVec w) :
    rb_s_add w x.toInt y.toInt = (x + y).toInt := by
  unfold rb_s_add; rw [rb_wrap_eq]; exact FixedWidth.sint_add w hw x y

theorem rb_s_sub_eq (w : Nat) (hw : 1 ≤ w) (x y : BitVec w) :
    rb_s_sub w x.toInt y.toInt = (x - y).toInt := by
  unfold rb_s_sub; rw [rb_wrap_eq]; exact FixedWidth.sint_sub w hw x y

theorem rb_s_mul_eq (w : Nat) (hw : 1 ≤ w) (x y : BitVec w) :
    rb_s_mul w x.toInt y.toInt = (x * y).toInt := by
  unfold rb_s_mul; rw [rb_wrap_eq]; exact FixedWidth.sint_mul w hw x y

theorem rb_s_neg_eq (w : Nat) (hw : 1 ≤ w) (x : BitVec w) :
    rb_s_neg w x.toInt = (-x).toInt := by
  unfold rb_s_neg; rw [rb_wrap_eq]; exact FixedWidth.sint_neg w hw x

theorem rb_s_not_eq (w : Nat) (hw : 1 ≤ w) (x : BitVec w) :
    rb_s_not w x.toInt = (~~~x).toInt := by
  unfold rb_s_not HostRbNot; rw [rb_wrap_eq]; exact FixedWidth.sint_not w hw x

theorem rb_s_abs_eq (w : Nat) (hw : 1 ≤ w) (x : BitVec w) :
    rb_s_abs w x.toInt = x.abs.toInt := by
  unfold rb_s_abs HostRbAbs; rw [rb_wrap_eq]; exact FixedWidth.sint_abs w hw x

theorem rb_s_and_eq (w : Nat) (hw : 1 ≤ w) (x y : BitVec w) :
    rb_s_and w x.toInt y.toInt = (x &&& y).toInt := by
  unfold rb_s_and HostRbSigned; rw [rb_wrap_eq]; exact FixedWidth.sint_bitop w hw (· &&& ·) x y

theorem rb_s_or_eq (w : Nat) (hw : 1 ≤ w) (x y : BitVec w) :
    rb_s_or w x.toInt y.toInt = (x ||| y).toInt := by
  unfold rb_s_or HostRbSigned; rw [rb_wrap_eq]; exact FixedWidth.sint_bitop w hw (· ||| ·) x y

theorem rb_s_xor_eq (w : Nat) (hw : 1 ≤ w) (x y : BitVec w) :
    rb_s_xor w x.toInt y.toInt = (x ^^^ y).toInt := by
  unfold rb_s_xor HostRbSigned; rw [rb_wrap_eq]; exact FixedWidth.sint_bitop w hw (· ^^^ ·) x y

theorem rb_s_shl_eq (w : Nat) (hw : 1 ≤ w) (hk : (BitVec.ofNat w w).toInt = (w : Int))
    (hk0 : 0 < w) (hkr : (w : Int) < 2 ^ (w - 1)) (x y : BitVec w) :
    rb_s_shl w x.toInt y.toInt = (x <<< (y.smod (BitVec.ofNat w w))).toInt := by
  unfold rb_s_shl HostRbShl
  rw [rb_wrap_eq, sint_shift_gen (w := w) (k := w) y hk hk0,
    FixedWidth.smod_toNat_eq_toInt w w hw hk hk0 hkr y]
  exact FixedWidth.sint_shl w hw x _ _ rfl

theorem rb_s_shr_eq (w : Nat) (hw : 1 ≤ w) (hk : (BitVec.ofNat w w).toInt = (w : Int))
    (hk0 : 0 < w) (hkr : (w : Int) < 2 ^ (w - 1)) (x y : BitVec w) :
    rb_s_shr w x.toInt y.toInt = (x.sshiftRight' (y.smod (BitVec.ofNat w w))).toInt := by
  unfold rb_s_shr HostRbShr HostRbFloorDiv
  rw [rb_wrap_eq, sint_shift_gen (w := w) (k := w) y hk hk0,
    FixedWidth.smod_toNat_eq_toInt w w hw hk hk0 hkr y]
  exact FixedWidth.sint_shr w hw x _ _ rfl

theorem rb_s_to_nat_eq (a : Int) : rb_s_to_nat a = ((a.toNat : Nat) : Int) := by
  unfold rb_s_to_nat
  by_cases h : a < 0
  · rw [Int.toNat_of_nonpos (Int.le_of_lt h)]
    omega
  · rw [Int.toNat_of_nonneg (by omega)]
    omega

theorem rb_s_of_int_eq (w : Nat) (hw : 1 ≤ w) (a : Int) :
    rb_s_of_int w a = (BitVec.ofInt w a).toInt := by
  unfold rb_s_of_int; rw [rb_wrap_eq]; exact FixedWidth.sintWrap_eq_ofInt w hw a

theorem rb_s_eq_iff (w : Nat) (x y : BitVec w) :
    x.toInt = y.toInt ↔ x = y := BitVec.toInt_inj

theorem rb_s_lt_iff (w : Nat) (x y : BitVec w) :
    x.toInt < y.toInt ↔ x.slt y := BitVec.slt_iff_toInt_lt.symm

theorem rb_s_le_iff (w : Nat) (x y : BitVec w) :
    x.toInt ≤ y.toInt ↔ x.sle y := by
  rw [BitVec.sle_iff_toInt_le]

/-! ### Width 8: `UInt8` and `Int8` (Lean's primitives, as `EvalPrim` evaluates them) -/

theorem rb_uint8_add (x y : UInt8) :
    rb_u_add 8 (x.toNat : Int) (y.toNat : Int) = (UInt8.add x y).toNat :=
  rb_u_add_eq 8 x.toBitVec y.toBitVec
theorem rb_uint8_sub (x y : UInt8) :
    rb_u_sub 8 (x.toNat : Int) (y.toNat : Int) = (UInt8.sub x y).toNat :=
  rb_u_sub_eq 8 x.toBitVec y.toBitVec
theorem rb_uint8_mul (x y : UInt8) :
    rb_u_mul 8 (x.toNat : Int) (y.toNat : Int) = (UInt8.mul x y).toNat :=
  rb_u_mul_eq 8 x.toBitVec y.toBitVec
theorem rb_uint8_div (x y : UInt8) :
    rb_u_div (x.toNat : Int) (y.toNat : Int) = (UInt8.div x y).toNat :=
  rb_u_div_eq 8 x.toBitVec y.toBitVec
theorem rb_uint8_mod (x y : UInt8) :
    rb_u_mod (x.toNat : Int) (y.toNat : Int) = (UInt8.mod x y).toNat :=
  rb_u_mod_eq 8 x.toBitVec y.toBitVec
theorem rb_uint8_and (x y : UInt8) :
    rb_u_and (x.toNat : Int) (y.toNat : Int) = (UInt8.land x y).toNat :=
  rb_u_and_eq 8 x.toBitVec y.toBitVec
theorem rb_uint8_or (x y : UInt8) :
    rb_u_or (x.toNat : Int) (y.toNat : Int) = (UInt8.lor x y).toNat :=
  rb_u_or_eq 8 x.toBitVec y.toBitVec
theorem rb_uint8_xor (x y : UInt8) :
    rb_u_xor (x.toNat : Int) (y.toNat : Int) = (UInt8.xor x y).toNat :=
  rb_u_xor_eq 8 x.toBitVec y.toBitVec
theorem rb_uint8_shl (x y : UInt8) :
    rb_u_shl 8 (x.toNat : Int) (y.toNat : Int) = (UInt8.shiftLeft x y).toNat :=
  rb_u_shl_eq 8 x.toBitVec _ y.toNat (by
    rw [show (y.mod 8).toBitVec.toNat = (y.mod 8).toNat from rfl]
    exact UInt8.toNat_mod y 8)
theorem rb_uint8_shr (x y : UInt8) :
    rb_u_shr 8 (x.toNat : Int) (y.toNat : Int) = (UInt8.shiftRight x y).toNat :=
  rb_u_shr_eq 8 x.toBitVec _ y.toNat (by
    rw [show (y.mod 8).toBitVec.toNat = (y.mod 8).toNat from rfl]
    exact UInt8.toNat_mod y 8)
theorem rb_uint8_not (x : UInt8) :
    rb_u_not 8 (x.toNat : Int) = (UInt8.complement x).toNat :=
  rb_u_not_eq 8 x.toBitVec
theorem rb_uint8_of_nat (n : Nat) :
    rb_u_of_nat 8 (n : Int) = (UInt8.ofNat n).toNat :=
  rb_u_of_nat_eq 8 n
theorem rb_uint8_eq (x y : UInt8) :
    (x.toNat : Int) = (y.toNat : Int) ↔ x = y := by
  constructor
  · intro h
    exact UInt8.toNat_inj.mp (by exact_mod_cast h)
  · intro h; rw [h]
theorem rb_uint8_lt (x y : UInt8) :
    (x.toNat : Int) < (y.toNat : Int) ↔ x < y := rb_u_lt_iff 8 x.toBitVec y.toBitVec
theorem rb_uint8_le (x y : UInt8) :
    (x.toNat : Int) ≤ (y.toNat : Int) ↔ x ≤ y := rb_u_le_iff 8 x.toBitVec y.toBitVec

theorem rb_sint8_add (x y : Int8) :
    rb_s_add 8 x.toInt y.toInt = (Int8.add x y).toInt :=
  rb_s_add_eq 8 (by decide) x.toBitVec y.toBitVec
theorem rb_sint8_sub (x y : Int8) :
    rb_s_sub 8 x.toInt y.toInt = (Int8.sub x y).toInt :=
  rb_s_sub_eq 8 (by decide) x.toBitVec y.toBitVec
theorem rb_sint8_mul (x y : Int8) :
    rb_s_mul 8 x.toInt y.toInt = (Int8.mul x y).toInt :=
  rb_s_mul_eq 8 (by decide) x.toBitVec y.toBitVec
theorem rb_sint8_div (x y : Int8) :
    rb_s_div 8 x.toInt y.toInt = (Int8.div x y).toInt := by
  unfold rb_s_div; rw [rb_sint_div_wrap_int8]
theorem rb_sint8_mod (x y : Int8) :
    rb_s_mod 8 x.toInt y.toInt = (Int8.mod x y).toInt := by
  unfold rb_s_mod; rw [rb_sint_mod_eq_int8]
  exact rb_wrap_toInt 8 (by decide) (Int8.mod x y).toBitVec
theorem rb_sint8_pow (x : Int8) (n : Nat) :
    rb_s_pow 8 x.toInt n = (Int8.pow x n).toInt := by
  unfold rb_s_pow; rw [rb_sint_pow_eq_int8]
  exact rb_wrap_toInt 8 (by decide) (Int8.pow x n).toBitVec
theorem rb_sint8_neg (x : Int8) :
    rb_s_neg 8 x.toInt = (Int8.neg x).toInt :=
  rb_s_neg_eq 8 (by decide) x.toBitVec
theorem rb_sint8_abs (x : Int8) :
    rb_s_abs 8 x.toInt = (Int8.abs x).toInt :=
  rb_s_abs_eq 8 (by decide) x.toBitVec
theorem rb_sint8_not (x : Int8) :
    rb_s_not 8 x.toInt = (Int8.complement x).toInt :=
  rb_s_not_eq 8 (by decide) x.toBitVec
theorem rb_sint8_and (x y : Int8) :
    rb_s_and 8 x.toInt y.toInt = (Int8.land x y).toInt :=
  rb_s_and_eq 8 (by decide) x.toBitVec y.toBitVec
theorem rb_sint8_or (x y : Int8) :
    rb_s_or 8 x.toInt y.toInt = (Int8.lor x y).toInt :=
  rb_s_or_eq 8 (by decide) x.toBitVec y.toBitVec
theorem rb_sint8_xor (x y : Int8) :
    rb_s_xor 8 x.toInt y.toInt = (Int8.xor x y).toInt :=
  rb_s_xor_eq 8 (by decide) x.toBitVec y.toBitVec
theorem rb_sint8_shl (x y : Int8) :
    rb_s_shl 8 x.toInt y.toInt = (Int8.shiftLeft x y).toInt :=
  rb_s_shl_eq 8 (by decide) (by decide) (by decide) (by decide) x.toBitVec y.toBitVec
theorem rb_sint8_shr (x y : Int8) :
    rb_s_shr 8 x.toInt y.toInt = (Int8.shiftRight x y).toInt :=
  rb_s_shr_eq 8 (by decide) (by decide) (by decide) (by decide) x.toBitVec y.toBitVec
theorem rb_sint8_to_nat (x : Int8) :
    rb_s_to_nat x.toInt = ((Int8.toNatClampNeg x : Nat) : Int) := by
  rw [rb_s_to_nat_eq]; rfl
theorem rb_sint8_of_int (a : Int) :
    rb_s_of_int 8 a = (Int8.ofInt a).toInt := by
  rw [rb_s_of_int_eq 8 (by decide)]; rfl
theorem rb_sint8_eq (x y : Int8) :
    x.toInt = y.toInt ↔ x = y := by
  constructor
  · intro h
    exact Int8.toInt_inj.mp h
  · intro h; rw [h]
theorem rb_sint8_lt (x y : Int8) :
    x.toInt < y.toInt ↔ x < y := rb_s_lt_iff 8 x.toBitVec y.toBitVec
theorem rb_sint8_le (x y : Int8) :
    x.toInt ≤ y.toInt ↔ x ≤ y := rb_s_le_iff 8 x.toBitVec y.toBitVec

/-! ### Width 16: `UInt16` and `Int16` (Lean's primitives, as `EvalPrim` evaluates them) -/

theorem rb_uint16_add (x y : UInt16) :
    rb_u_add 16 (x.toNat : Int) (y.toNat : Int) = (UInt16.add x y).toNat :=
  rb_u_add_eq 16 x.toBitVec y.toBitVec
theorem rb_uint16_sub (x y : UInt16) :
    rb_u_sub 16 (x.toNat : Int) (y.toNat : Int) = (UInt16.sub x y).toNat :=
  rb_u_sub_eq 16 x.toBitVec y.toBitVec
theorem rb_uint16_mul (x y : UInt16) :
    rb_u_mul 16 (x.toNat : Int) (y.toNat : Int) = (UInt16.mul x y).toNat :=
  rb_u_mul_eq 16 x.toBitVec y.toBitVec
theorem rb_uint16_div (x y : UInt16) :
    rb_u_div (x.toNat : Int) (y.toNat : Int) = (UInt16.div x y).toNat :=
  rb_u_div_eq 16 x.toBitVec y.toBitVec
theorem rb_uint16_mod (x y : UInt16) :
    rb_u_mod (x.toNat : Int) (y.toNat : Int) = (UInt16.mod x y).toNat :=
  rb_u_mod_eq 16 x.toBitVec y.toBitVec
theorem rb_uint16_and (x y : UInt16) :
    rb_u_and (x.toNat : Int) (y.toNat : Int) = (UInt16.land x y).toNat :=
  rb_u_and_eq 16 x.toBitVec y.toBitVec
theorem rb_uint16_or (x y : UInt16) :
    rb_u_or (x.toNat : Int) (y.toNat : Int) = (UInt16.lor x y).toNat :=
  rb_u_or_eq 16 x.toBitVec y.toBitVec
theorem rb_uint16_xor (x y : UInt16) :
    rb_u_xor (x.toNat : Int) (y.toNat : Int) = (UInt16.xor x y).toNat :=
  rb_u_xor_eq 16 x.toBitVec y.toBitVec
theorem rb_uint16_shl (x y : UInt16) :
    rb_u_shl 16 (x.toNat : Int) (y.toNat : Int) = (UInt16.shiftLeft x y).toNat :=
  rb_u_shl_eq 16 x.toBitVec _ y.toNat (by
    rw [show (y.mod 16).toBitVec.toNat = (y.mod 16).toNat from rfl]
    exact UInt16.toNat_mod y 16)
theorem rb_uint16_shr (x y : UInt16) :
    rb_u_shr 16 (x.toNat : Int) (y.toNat : Int) = (UInt16.shiftRight x y).toNat :=
  rb_u_shr_eq 16 x.toBitVec _ y.toNat (by
    rw [show (y.mod 16).toBitVec.toNat = (y.mod 16).toNat from rfl]
    exact UInt16.toNat_mod y 16)
theorem rb_uint16_not (x : UInt16) :
    rb_u_not 16 (x.toNat : Int) = (UInt16.complement x).toNat :=
  rb_u_not_eq 16 x.toBitVec
theorem rb_uint16_of_nat (n : Nat) :
    rb_u_of_nat 16 (n : Int) = (UInt16.ofNat n).toNat :=
  rb_u_of_nat_eq 16 n
theorem rb_uint16_eq (x y : UInt16) :
    (x.toNat : Int) = (y.toNat : Int) ↔ x = y := by
  constructor
  · intro h
    exact UInt16.toNat_inj.mp (by exact_mod_cast h)
  · intro h; rw [h]
theorem rb_uint16_lt (x y : UInt16) :
    (x.toNat : Int) < (y.toNat : Int) ↔ x < y := rb_u_lt_iff 16 x.toBitVec y.toBitVec
theorem rb_uint16_le (x y : UInt16) :
    (x.toNat : Int) ≤ (y.toNat : Int) ↔ x ≤ y := rb_u_le_iff 16 x.toBitVec y.toBitVec

theorem rb_sint16_add (x y : Int16) :
    rb_s_add 16 x.toInt y.toInt = (Int16.add x y).toInt :=
  rb_s_add_eq 16 (by decide) x.toBitVec y.toBitVec
theorem rb_sint16_sub (x y : Int16) :
    rb_s_sub 16 x.toInt y.toInt = (Int16.sub x y).toInt :=
  rb_s_sub_eq 16 (by decide) x.toBitVec y.toBitVec
theorem rb_sint16_mul (x y : Int16) :
    rb_s_mul 16 x.toInt y.toInt = (Int16.mul x y).toInt :=
  rb_s_mul_eq 16 (by decide) x.toBitVec y.toBitVec
theorem rb_sint16_div (x y : Int16) :
    rb_s_div 16 x.toInt y.toInt = (Int16.div x y).toInt := by
  unfold rb_s_div; rw [rb_sint_div_wrap_int16]
theorem rb_sint16_mod (x y : Int16) :
    rb_s_mod 16 x.toInt y.toInt = (Int16.mod x y).toInt := by
  unfold rb_s_mod; rw [rb_sint_mod_eq_int16]
  exact rb_wrap_toInt 16 (by decide) (Int16.mod x y).toBitVec
theorem rb_sint16_pow (x : Int16) (n : Nat) :
    rb_s_pow 16 x.toInt n = (Int16.pow x n).toInt := by
  unfold rb_s_pow; rw [rb_sint_pow_eq_int16]
  exact rb_wrap_toInt 16 (by decide) (Int16.pow x n).toBitVec
theorem rb_sint16_neg (x : Int16) :
    rb_s_neg 16 x.toInt = (Int16.neg x).toInt :=
  rb_s_neg_eq 16 (by decide) x.toBitVec
theorem rb_sint16_abs (x : Int16) :
    rb_s_abs 16 x.toInt = (Int16.abs x).toInt :=
  rb_s_abs_eq 16 (by decide) x.toBitVec
theorem rb_sint16_not (x : Int16) :
    rb_s_not 16 x.toInt = (Int16.complement x).toInt :=
  rb_s_not_eq 16 (by decide) x.toBitVec
theorem rb_sint16_and (x y : Int16) :
    rb_s_and 16 x.toInt y.toInt = (Int16.land x y).toInt :=
  rb_s_and_eq 16 (by decide) x.toBitVec y.toBitVec
theorem rb_sint16_or (x y : Int16) :
    rb_s_or 16 x.toInt y.toInt = (Int16.lor x y).toInt :=
  rb_s_or_eq 16 (by decide) x.toBitVec y.toBitVec
theorem rb_sint16_xor (x y : Int16) :
    rb_s_xor 16 x.toInt y.toInt = (Int16.xor x y).toInt :=
  rb_s_xor_eq 16 (by decide) x.toBitVec y.toBitVec
theorem rb_sint16_shl (x y : Int16) :
    rb_s_shl 16 x.toInt y.toInt = (Int16.shiftLeft x y).toInt :=
  rb_s_shl_eq 16 (by decide) (by decide) (by decide) (by decide) x.toBitVec y.toBitVec
theorem rb_sint16_shr (x y : Int16) :
    rb_s_shr 16 x.toInt y.toInt = (Int16.shiftRight x y).toInt :=
  rb_s_shr_eq 16 (by decide) (by decide) (by decide) (by decide) x.toBitVec y.toBitVec
theorem rb_sint16_to_nat (x : Int16) :
    rb_s_to_nat x.toInt = ((Int16.toNatClampNeg x : Nat) : Int) := by
  rw [rb_s_to_nat_eq]; rfl
theorem rb_sint16_of_int (a : Int) :
    rb_s_of_int 16 a = (Int16.ofInt a).toInt := by
  rw [rb_s_of_int_eq 16 (by decide)]; rfl
theorem rb_sint16_eq (x y : Int16) :
    x.toInt = y.toInt ↔ x = y := by
  constructor
  · intro h
    exact Int16.toInt_inj.mp h
  · intro h; rw [h]
theorem rb_sint16_lt (x y : Int16) :
    x.toInt < y.toInt ↔ x < y := rb_s_lt_iff 16 x.toBitVec y.toBitVec
theorem rb_sint16_le (x y : Int16) :
    x.toInt ≤ y.toInt ↔ x ≤ y := rb_s_le_iff 16 x.toBitVec y.toBitVec

/-! ### Width 32: `UInt32` and `Int32` (Lean's primitives, as `EvalPrim` evaluates them) -/

theorem rb_uint32_add (x y : UInt32) :
    rb_u_add 32 (x.toNat : Int) (y.toNat : Int) = (UInt32.add x y).toNat :=
  rb_u_add_eq 32 x.toBitVec y.toBitVec
theorem rb_uint32_sub (x y : UInt32) :
    rb_u_sub 32 (x.toNat : Int) (y.toNat : Int) = (UInt32.sub x y).toNat :=
  rb_u_sub_eq 32 x.toBitVec y.toBitVec
theorem rb_uint32_mul (x y : UInt32) :
    rb_u_mul 32 (x.toNat : Int) (y.toNat : Int) = (UInt32.mul x y).toNat :=
  rb_u_mul_eq 32 x.toBitVec y.toBitVec
theorem rb_uint32_div (x y : UInt32) :
    rb_u_div (x.toNat : Int) (y.toNat : Int) = (UInt32.div x y).toNat :=
  rb_u_div_eq 32 x.toBitVec y.toBitVec
theorem rb_uint32_mod (x y : UInt32) :
    rb_u_mod (x.toNat : Int) (y.toNat : Int) = (UInt32.mod x y).toNat :=
  rb_u_mod_eq 32 x.toBitVec y.toBitVec
theorem rb_uint32_and (x y : UInt32) :
    rb_u_and (x.toNat : Int) (y.toNat : Int) = (UInt32.land x y).toNat :=
  rb_u_and_eq 32 x.toBitVec y.toBitVec
theorem rb_uint32_or (x y : UInt32) :
    rb_u_or (x.toNat : Int) (y.toNat : Int) = (UInt32.lor x y).toNat :=
  rb_u_or_eq 32 x.toBitVec y.toBitVec
theorem rb_uint32_xor (x y : UInt32) :
    rb_u_xor (x.toNat : Int) (y.toNat : Int) = (UInt32.xor x y).toNat :=
  rb_u_xor_eq 32 x.toBitVec y.toBitVec
theorem rb_uint32_shl (x y : UInt32) :
    rb_u_shl 32 (x.toNat : Int) (y.toNat : Int) = (UInt32.shiftLeft x y).toNat :=
  rb_u_shl_eq 32 x.toBitVec _ y.toNat (by
    rw [show (y.mod 32).toBitVec.toNat = (y.mod 32).toNat from rfl]
    exact UInt32.toNat_mod y 32)
theorem rb_uint32_shr (x y : UInt32) :
    rb_u_shr 32 (x.toNat : Int) (y.toNat : Int) = (UInt32.shiftRight x y).toNat :=
  rb_u_shr_eq 32 x.toBitVec _ y.toNat (by
    rw [show (y.mod 32).toBitVec.toNat = (y.mod 32).toNat from rfl]
    exact UInt32.toNat_mod y 32)
theorem rb_uint32_not (x : UInt32) :
    rb_u_not 32 (x.toNat : Int) = (UInt32.complement x).toNat :=
  rb_u_not_eq 32 x.toBitVec
theorem rb_uint32_of_nat (n : Nat) :
    rb_u_of_nat 32 (n : Int) = (UInt32.ofNat n).toNat :=
  rb_u_of_nat_eq 32 n
theorem rb_uint32_eq (x y : UInt32) :
    (x.toNat : Int) = (y.toNat : Int) ↔ x = y := by
  constructor
  · intro h
    exact UInt32.toNat_inj.mp (by exact_mod_cast h)
  · intro h; rw [h]
theorem rb_uint32_lt (x y : UInt32) :
    (x.toNat : Int) < (y.toNat : Int) ↔ x < y := rb_u_lt_iff 32 x.toBitVec y.toBitVec
theorem rb_uint32_le (x y : UInt32) :
    (x.toNat : Int) ≤ (y.toNat : Int) ↔ x ≤ y := rb_u_le_iff 32 x.toBitVec y.toBitVec

theorem rb_sint32_add (x y : Int32) :
    rb_s_add 32 x.toInt y.toInt = (Int32.add x y).toInt :=
  rb_s_add_eq 32 (by decide) x.toBitVec y.toBitVec
theorem rb_sint32_sub (x y : Int32) :
    rb_s_sub 32 x.toInt y.toInt = (Int32.sub x y).toInt :=
  rb_s_sub_eq 32 (by decide) x.toBitVec y.toBitVec
theorem rb_sint32_mul (x y : Int32) :
    rb_s_mul 32 x.toInt y.toInt = (Int32.mul x y).toInt :=
  rb_s_mul_eq 32 (by decide) x.toBitVec y.toBitVec
theorem rb_sint32_div (x y : Int32) :
    rb_s_div 32 x.toInt y.toInt = (Int32.div x y).toInt := by
  unfold rb_s_div; rw [rb_sint_div_wrap_int32]
theorem rb_sint32_mod (x y : Int32) :
    rb_s_mod 32 x.toInt y.toInt = (Int32.mod x y).toInt := by
  unfold rb_s_mod; rw [rb_sint_mod_eq_int32]
  exact rb_wrap_toInt 32 (by decide) (Int32.mod x y).toBitVec
theorem rb_sint32_pow (x : Int32) (n : Nat) :
    rb_s_pow 32 x.toInt n = (Int32.pow x n).toInt := by
  unfold rb_s_pow; rw [rb_sint_pow_eq_int32]
  exact rb_wrap_toInt 32 (by decide) (Int32.pow x n).toBitVec
theorem rb_sint32_neg (x : Int32) :
    rb_s_neg 32 x.toInt = (Int32.neg x).toInt :=
  rb_s_neg_eq 32 (by decide) x.toBitVec
theorem rb_sint32_abs (x : Int32) :
    rb_s_abs 32 x.toInt = (Int32.abs x).toInt :=
  rb_s_abs_eq 32 (by decide) x.toBitVec
theorem rb_sint32_not (x : Int32) :
    rb_s_not 32 x.toInt = (Int32.complement x).toInt :=
  rb_s_not_eq 32 (by decide) x.toBitVec
theorem rb_sint32_and (x y : Int32) :
    rb_s_and 32 x.toInt y.toInt = (Int32.land x y).toInt :=
  rb_s_and_eq 32 (by decide) x.toBitVec y.toBitVec
theorem rb_sint32_or (x y : Int32) :
    rb_s_or 32 x.toInt y.toInt = (Int32.lor x y).toInt :=
  rb_s_or_eq 32 (by decide) x.toBitVec y.toBitVec
theorem rb_sint32_xor (x y : Int32) :
    rb_s_xor 32 x.toInt y.toInt = (Int32.xor x y).toInt :=
  rb_s_xor_eq 32 (by decide) x.toBitVec y.toBitVec
theorem rb_sint32_shl (x y : Int32) :
    rb_s_shl 32 x.toInt y.toInt = (Int32.shiftLeft x y).toInt :=
  rb_s_shl_eq 32 (by decide) (by decide) (by decide) (by decide) x.toBitVec y.toBitVec
theorem rb_sint32_shr (x y : Int32) :
    rb_s_shr 32 x.toInt y.toInt = (Int32.shiftRight x y).toInt :=
  rb_s_shr_eq 32 (by decide) (by decide) (by decide) (by decide) x.toBitVec y.toBitVec
theorem rb_sint32_to_nat (x : Int32) :
    rb_s_to_nat x.toInt = ((Int32.toNatClampNeg x : Nat) : Int) := by
  rw [rb_s_to_nat_eq]; rfl
theorem rb_sint32_of_int (a : Int) :
    rb_s_of_int 32 a = (Int32.ofInt a).toInt := by
  rw [rb_s_of_int_eq 32 (by decide)]; rfl
theorem rb_sint32_eq (x y : Int32) :
    x.toInt = y.toInt ↔ x = y := by
  constructor
  · intro h
    exact Int32.toInt_inj.mp h
  · intro h; rw [h]
theorem rb_sint32_lt (x y : Int32) :
    x.toInt < y.toInt ↔ x < y := rb_s_lt_iff 32 x.toBitVec y.toBitVec
theorem rb_sint32_le (x y : Int32) :
    x.toInt ≤ y.toInt ↔ x ≤ y := rb_s_le_iff 32 x.toBitVec y.toBitVec

/-! ### Width 64: `UInt64` and `Int64` (Lean's primitives, as `EvalPrim` evaluates them) -/

theorem rb_uint64_add (x y : UInt64) :
    rb_u_add 64 (x.toNat : Int) (y.toNat : Int) = (UInt64.add x y).toNat :=
  rb_u_add_eq 64 x.toBitVec y.toBitVec
theorem rb_uint64_sub (x y : UInt64) :
    rb_u_sub 64 (x.toNat : Int) (y.toNat : Int) = (UInt64.sub x y).toNat :=
  rb_u_sub_eq 64 x.toBitVec y.toBitVec
theorem rb_uint64_mul (x y : UInt64) :
    rb_u_mul 64 (x.toNat : Int) (y.toNat : Int) = (UInt64.mul x y).toNat :=
  rb_u_mul_eq 64 x.toBitVec y.toBitVec
theorem rb_uint64_div (x y : UInt64) :
    rb_u_div (x.toNat : Int) (y.toNat : Int) = (UInt64.div x y).toNat :=
  rb_u_div_eq 64 x.toBitVec y.toBitVec
theorem rb_uint64_mod (x y : UInt64) :
    rb_u_mod (x.toNat : Int) (y.toNat : Int) = (UInt64.mod x y).toNat :=
  rb_u_mod_eq 64 x.toBitVec y.toBitVec
theorem rb_uint64_and (x y : UInt64) :
    rb_u_and (x.toNat : Int) (y.toNat : Int) = (UInt64.land x y).toNat :=
  rb_u_and_eq 64 x.toBitVec y.toBitVec
theorem rb_uint64_or (x y : UInt64) :
    rb_u_or (x.toNat : Int) (y.toNat : Int) = (UInt64.lor x y).toNat :=
  rb_u_or_eq 64 x.toBitVec y.toBitVec
theorem rb_uint64_xor (x y : UInt64) :
    rb_u_xor (x.toNat : Int) (y.toNat : Int) = (UInt64.xor x y).toNat :=
  rb_u_xor_eq 64 x.toBitVec y.toBitVec
theorem rb_uint64_shl (x y : UInt64) :
    rb_u_shl 64 (x.toNat : Int) (y.toNat : Int) = (UInt64.shiftLeft x y).toNat :=
  rb_u_shl_eq 64 x.toBitVec _ y.toNat (by
    rw [show (y.mod 64).toBitVec.toNat = (y.mod 64).toNat from rfl]
    exact UInt64.toNat_mod y 64)
theorem rb_uint64_shr (x y : UInt64) :
    rb_u_shr 64 (x.toNat : Int) (y.toNat : Int) = (UInt64.shiftRight x y).toNat :=
  rb_u_shr_eq 64 x.toBitVec _ y.toNat (by
    rw [show (y.mod 64).toBitVec.toNat = (y.mod 64).toNat from rfl]
    exact UInt64.toNat_mod y 64)
theorem rb_uint64_not (x : UInt64) :
    rb_u_not 64 (x.toNat : Int) = (UInt64.complement x).toNat :=
  rb_u_not_eq 64 x.toBitVec
theorem rb_uint64_of_nat (n : Nat) :
    rb_u_of_nat 64 (n : Int) = (UInt64.ofNat n).toNat :=
  rb_u_of_nat_eq 64 n
theorem rb_uint64_eq (x y : UInt64) :
    (x.toNat : Int) = (y.toNat : Int) ↔ x = y := by
  constructor
  · intro h
    exact UInt64.toNat_inj.mp (by exact_mod_cast h)
  · intro h; rw [h]
theorem rb_uint64_lt (x y : UInt64) :
    (x.toNat : Int) < (y.toNat : Int) ↔ x < y := rb_u_lt_iff 64 x.toBitVec y.toBitVec
theorem rb_uint64_le (x y : UInt64) :
    (x.toNat : Int) ≤ (y.toNat : Int) ↔ x ≤ y := rb_u_le_iff 64 x.toBitVec y.toBitVec

theorem rb_sint64_add (x y : Int64) :
    rb_s_add 64 x.toInt y.toInt = (Int64.add x y).toInt :=
  rb_s_add_eq 64 (by decide) x.toBitVec y.toBitVec
theorem rb_sint64_sub (x y : Int64) :
    rb_s_sub 64 x.toInt y.toInt = (Int64.sub x y).toInt :=
  rb_s_sub_eq 64 (by decide) x.toBitVec y.toBitVec
theorem rb_sint64_mul (x y : Int64) :
    rb_s_mul 64 x.toInt y.toInt = (Int64.mul x y).toInt :=
  rb_s_mul_eq 64 (by decide) x.toBitVec y.toBitVec
theorem rb_sint64_div (x y : Int64) :
    rb_s_div 64 x.toInt y.toInt = (Int64.div x y).toInt := by
  unfold rb_s_div; rw [rb_sint_div_wrap_int64]
theorem rb_sint64_mod (x y : Int64) :
    rb_s_mod 64 x.toInt y.toInt = (Int64.mod x y).toInt := by
  unfold rb_s_mod; rw [rb_sint_mod_eq_int64]
  exact rb_wrap_toInt 64 (by decide) (Int64.mod x y).toBitVec
theorem rb_sint64_pow (x : Int64) (n : Nat) :
    rb_s_pow 64 x.toInt n = (Int64.pow x n).toInt := by
  unfold rb_s_pow; rw [rb_sint_pow_eq_int64]
  exact rb_wrap_toInt 64 (by decide) (Int64.pow x n).toBitVec
theorem rb_sint64_neg (x : Int64) :
    rb_s_neg 64 x.toInt = (Int64.neg x).toInt :=
  rb_s_neg_eq 64 (by decide) x.toBitVec
theorem rb_sint64_abs (x : Int64) :
    rb_s_abs 64 x.toInt = (Int64.abs x).toInt :=
  rb_s_abs_eq 64 (by decide) x.toBitVec
theorem rb_sint64_not (x : Int64) :
    rb_s_not 64 x.toInt = (Int64.complement x).toInt :=
  rb_s_not_eq 64 (by decide) x.toBitVec
theorem rb_sint64_and (x y : Int64) :
    rb_s_and 64 x.toInt y.toInt = (Int64.land x y).toInt :=
  rb_s_and_eq 64 (by decide) x.toBitVec y.toBitVec
theorem rb_sint64_or (x y : Int64) :
    rb_s_or 64 x.toInt y.toInt = (Int64.lor x y).toInt :=
  rb_s_or_eq 64 (by decide) x.toBitVec y.toBitVec
theorem rb_sint64_xor (x y : Int64) :
    rb_s_xor 64 x.toInt y.toInt = (Int64.xor x y).toInt :=
  rb_s_xor_eq 64 (by decide) x.toBitVec y.toBitVec
theorem rb_sint64_shl (x y : Int64) :
    rb_s_shl 64 x.toInt y.toInt = (Int64.shiftLeft x y).toInt :=
  rb_s_shl_eq 64 (by decide) (by decide) (by decide) (by decide) x.toBitVec y.toBitVec
theorem rb_sint64_shr (x y : Int64) :
    rb_s_shr 64 x.toInt y.toInt = (Int64.shiftRight x y).toInt :=
  rb_s_shr_eq 64 (by decide) (by decide) (by decide) (by decide) x.toBitVec y.toBitVec
theorem rb_sint64_to_nat (x : Int64) :
    rb_s_to_nat x.toInt = ((Int64.toNatClampNeg x : Nat) : Int) := by
  rw [rb_s_to_nat_eq]; rfl
theorem rb_sint64_of_int (a : Int) :
    rb_s_of_int 64 a = (Int64.ofInt a).toInt := by
  rw [rb_s_of_int_eq 64 (by decide)]; rfl
theorem rb_sint64_eq (x y : Int64) :
    x.toInt = y.toInt ↔ x = y := by
  constructor
  · intro h
    exact Int64.toInt_inj.mp h
  · intro h; rw [h]
theorem rb_sint64_lt (x y : Int64) :
    x.toInt < y.toInt ↔ x < y := rb_s_lt_iff 64 x.toBitVec y.toBitVec
theorem rb_sint64_le (x y : Int64) :
    x.toInt ≤ y.toInt ↔ x ≤ y := rb_s_le_iff 64 x.toBitVec y.toBitVec

end Correctness.Runtime.Ruby
