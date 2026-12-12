import Leanto.Bounded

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

end Correctness.Runtime.Ruby
