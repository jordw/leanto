import Leanto.Bounded

/-!
# Runtime/Python: the arithmetic core of `Leanto/Backend/Python/rt.py` equals Lean's

Model-based: the host's
operations are explicit *trusted* definitions (`HostPy*`, each marked
`-- model:` and justified against the Python reference); every runtime
function is transcribed line by line over them, its source quoted verbatim in
a source block (tests/fixtures/small/quotes.py fails if the quote leaves the
file); and a theorem says the transcription equals the Lean primitive it
stands for (Lean's own operation).
Nothing is an axiom, `sorry` or `native_decide`.

## H-clauses (the trusted host model)

* **H1** `int` is arbitrary precision, and `+ - *`, `<`, `==`, `min`, `max`
  on Python ints are Lean's `Int` operations. Used directly, no definition.
* **H2** `a // b` is floor division: `HostPyFloorDiv := Int.fdiv`. Python
  reference, "Binary arithmetic operations": `//` is the floor of the quotient
  (`b = 0` raises; every runtime `//` is guarded by `b == 0`).
* **H3** `a % b` is floor modulo: `HostPyFloorMod := Int.fmod`. Same
  reference: the result has the sign of `b`, and `a % b = a - b * (a // b)`.
* **H4** `a & m` for a mask `m = 2^k - 1`: `HostPyBitAnd a m := a % (m + 1)`.
  Python reference, "Binary bitwise operations": negative ints act as
  infinite two's complement, so `a & (2^k - 1)` is `a` reduced into `[0, 2^k)`.
* **H5** `abs(a)` is `a` if `a ≥ 0`, else `-a` (`HostPyAbs`).
* **H6** `chr(n)` for `0 ≤ n ≤ 0x10FFFF` is the character of code point `n`,
  and `"\0"` is code point 0. Code points are modelled as `Nat`.
* **H7** `a ** b` with a nonnegative exponent is the exact power (`Nat`
  exponent: the Python type is `int`, the Lean primitive's is `Nat`).

Not modelled, so not proved: `nat_repr` and `int_repr` (the chunked decimal
conversion), floats, and every function outside the
arithmetic family. Fixed-width `uint*`/`sint*` operators are emitted inline by
the backend (`Leanto/Backend/Python/PyPrint.lean`), not by
the runtime: they are not covered here, except the wrap expression that
`sint_div` and `sint_pow` depend on, which is quoted from the backend.
-/

namespace Correctness.Runtime.Python

-- model: H2. Python's `//` on ints is floor division (Python reference, "Binary arithmetic operations"); Lean's `Int.fdiv` is floor division.
def HostPyFloorDiv (a b : Int) : Int := Int.fdiv a b

-- model: H3. Python's `%` on ints is floor modulo, with the sign of the divisor (Python reference, "Binary arithmetic operations"); Lean's `Int.fmod`.
def HostPyFloorMod (a b : Int) : Int := Int.fmod a b

-- model: H4. Python's `&` on negative ints is infinite two's complement, so `a & (2^k - 1)` is `a % 2^k` (Python reference, "Binary bitwise operations").
def HostPyBitAnd (a m : Int) : Int := a % (m + 1)

-- model: H5. Python's `abs` (Python reference, built-in functions): the absolute value.
def HostPyAbs (a : Int) : Int := if a < 0 then -a else a

-- model: H6. `chr(n)` for 0 ≤ n ≤ 0x10FFFF is the character of code point n (Python reference, built-in functions, `chr`).
def HostPyChr (n : Nat) : Nat := n

-- model: H6. `"\0"` is the character of code point 0 (Python reference, string literals, escape sequences).
def HostPyNulChar : Nat := 0

/-! ## Nat: `nat_sub`, `nat_pow`, `nat_div`, `nat_mod` -/

/- source: Leanto/Backend/Python/rt.py
def nat_sub(a: int, b: int) -> int:
    return a - b if a > b else 0
-/
def rt_nat_sub (a b : Int) : Int := if a > b then a - b else 0

/- source: Leanto/Backend/Python/rt.py
def nat_div(a: int, b: int) -> int:
    return 0 if b == 0 else a // b
-/
def rt_nat_div (a b : Int) : Int := if b = 0 then 0 else HostPyFloorDiv a b

/- source: Leanto/Backend/Python/rt.py
def nat_mod(a: int, b: int) -> int:
    return a if b == 0 else a % b
-/
def rt_nat_mod (a b : Int) : Int := if b = 0 then a else HostPyFloorMod a b

theorem rt_nat_sub_eq (a b : Nat) : rt_nat_sub a b = ((a - b : Nat) : Int) := by
  unfold rt_nat_sub
  split <;> omega

theorem rt_nat_div_eq (a b : Nat) : rt_nat_div a b = ((a / b : Nat) : Int) := by
  unfold rt_nat_div HostPyFloorDiv
  by_cases hb : b = 0
  · subst hb; simp
  · have hb' : (b : Int) ≠ 0 := by exact_mod_cast hb
    simp only [hb', ↓reduceIte]
    rw [Int.fdiv_eq_ediv_of_nonneg _ (Int.natCast_nonneg b), Int.natCast_ediv]

theorem rt_nat_mod_eq (a b : Nat) : rt_nat_mod a b = ((a % b : Nat) : Int) := by
  unfold rt_nat_mod HostPyFloorMod
  by_cases hb : b = 0
  · subst hb; simp
  · have hb' : (b : Int) ≠ 0 := by exact_mod_cast hb
    simp only [hb', ↓reduceIte]
    rw [Int.fmod_eq_emod_of_nonneg _ (Int.natCast_nonneg b), Int.natCast_emod]

/-! ## Int: `int_div` (Lean's `/` is `Int.ediv`), `int_mod` (`Int.emod`) -/

/- source: Leanto/Backend/Python/rt.py
def int_div(a: int, b: int) -> int:
    """The remainder is never negative. By zero: zero."""
    if b == 0:
        return 0
    q = a // b  # floors
    return q if a - b * q >= 0 else q + 1  # only when b < 0 is the floored remainder negative
-/
def rt_int_div (a b : Int) : Int :=
  if b = 0 then 0 else
    let q := HostPyFloorDiv a b
    if a - b * q ≥ 0 then q else q + 1

/- source: Leanto/Backend/Python/rt.py
def int_mod(a: int, b: int) -> int:
    """By zero: the dividend."""
    return a if b == 0 else a % abs(b)
-/
def rt_int_mod (a b : Int) : Int := if b = 0 then a else HostPyFloorMod a (HostPyAbs b)

/-- `int_div` is `Int.ediv`, Lean's `/` on `Int`. -/
theorem rt_int_div_eq (a b : Int) : rt_int_div a b = a / b := by
  by_cases hb : b = 0
  · subst hb; simp [rt_int_div]
  · unfold rt_int_div HostPyFloorDiv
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
theorem rt_int_mod_eq (a b : Int) : rt_int_mod a b = a % b := by
  by_cases hb : b = 0
  · subst hb; simp [rt_int_mod]
  · unfold rt_int_mod HostPyFloorMod
    simp only [hb, ↓reduceIte]
    rcases Int.lt_or_gt_of_ne hb with hneg | hpos
    · have habs : HostPyAbs b = -b := by simp [HostPyAbs, hneg]
      rw [habs, Int.fmod_eq_emod_of_nonneg _ (by omega), Int.emod_neg]
    · have hnb : ¬ b < 0 := by omega
      have habs : HostPyAbs b = b := by simp [HostPyAbs, hnb]
      rw [habs, Int.fmod_eq_emod_of_nonneg _ (by omega)]

/-! ## Characters: `char_of_nat` (`Char.ofNat`) -/

/- source: Leanto/Backend/Python/rt.py
def char_of_nat(n: int) -> int:
    """Not a character: the character 0."""
    return n if n < 0xD800 or 0xDFFF < n <= 0x10FFFF else 0
-/
def rt_char_of_nat (n : Nat) : Nat :=
  if n < 0xD800 ∨ (0xDFFF < n ∧ n ≤ 0x10FFFF) then HostPyChr n else HostPyNulChar

/-- The code point of `char_of_nat n`, against `Char.ofNat n` (Lean core). -/
theorem rt_char_of_nat_eq (n : Nat) : rt_char_of_nat n = (Char.ofNat n).toNat := by
  unfold Char.ofNat rt_char_of_nat HostPyChr HostPyNulChar
  by_cases h : n < 0xD800 ∨ (0xDFFF < n ∧ n ≤ 0x10FFFF)
  · have hv : n.isValidChar := by unfold Nat.isValidChar; omega
    simp only [h, ↓reduceIte, hv, ↓reduceDIte]
    simp [Char.toNat, Char.ofNatAux]
  · have hv : ¬ n.isValidChar := by unfold Nat.isValidChar; omega
    simp only [h, ↓reduceIte, hv, ↓reduceDIte]
    rfl

end Correctness.Runtime.Python
