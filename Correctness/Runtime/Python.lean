import Leanto.Bounded

/-!
# Runtime/Python: the arithmetic core of `runtime/py/leanto_rt` equals Lean's

Milestone M4 of proposals/proofs-0.8.md, for Python. Model-based: the host's
operations are explicit *trusted* definitions (`HostPy*`, each marked
`-- model:` and justified against the Python reference); every runtime
function is transcribed line by line over them, its source quoted verbatim in
a source block (tests/correctness/run.sh fails if the quote leaves the
file); and a theorem says the transcription equals the Lean primitive it
stands for (`Leanto/IR/EvalPrim.lean`, the evaluator's meaning of each prim).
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
conversion), floats, the JSON codecs, and every function outside the
arithmetic family. Fixed-width `uint*`/`sint*` operators are emitted inline by
the backend (`Leanto/Backend/Python.lean`, `uintPrim` and `sintPrim`), not by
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

/- source: runtime/py/leanto_rt/__init__.py
def nat_sub(a: int, b: int) -> int:
    """`Nat` subtraction truncates at zero: `3 - 5 = 0`."""
    return a - b if a > b else 0
-/
def rt_nat_sub (a b : Int) : Int := if a > b then a - b else 0

/- source: runtime/py/leanto_rt/__init__.py
def nat_pow(a: int, b: int) -> int:
    """`a ^ b` (`int ** int` is `Any` to mypy unless `b` is a literal)."""
    r: int = a**b
    return r
-/
def rt_nat_pow (a : Int) (b : Nat) : Int :=
  let r : Int := a ^ b
  r

/- source: runtime/py/leanto_rt/__init__.py
def nat_div(a: int, b: int) -> int:
    """`Nat` division by zero is zero (Python raises)."""
    return 0 if b == 0 else a // b
-/
def rt_nat_div (a b : Int) : Int := if b = 0 then 0 else HostPyFloorDiv a b

/- source: runtime/py/leanto_rt/__init__.py
def nat_mod(a: int, b: int) -> int:
    """`Nat` modulo zero is the dividend (Python raises)."""
    return a if b == 0 else a % b
-/
def rt_nat_mod (a b : Int) : Int := if b = 0 then a else HostPyFloorMod a b

theorem rt_nat_sub_eq (a b : Nat) : rt_nat_sub a b = ((a - b : Nat) : Int) := by
  unfold rt_nat_sub
  split <;> omega

theorem rt_nat_pow_eq (a b : Nat) : rt_nat_pow a b = ((a ^ b : Nat) : Int) := by
  unfold rt_nat_pow
  simp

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

/- source: runtime/py/leanto_rt/__init__.py
def int_div(a: int, b: int) -> int:
    """`Int` division is Euclidean (`Int.ediv`): the remainder is never
    negative. Python's `//` floors instead. Division by zero is zero."""
    if b == 0:
        return 0
    q = a // b  # floors
    # only when b < 0 is the floored remainder negative
    return q if a - b * q >= 0 else q + 1
-/
def rt_int_div (a b : Int) : Int :=
  if b = 0 then 0 else
    let q := HostPyFloorDiv a b
    if a - b * q ≥ 0 then q else q + 1

/- source: runtime/py/leanto_rt/__init__.py
def int_mod(a: int, b: int) -> int:
    """`Int` modulo (`Int.emod`): in `[0, |b|)`; modulo zero is the dividend."""
    return a if b == 0 else a % abs(b)
-/
def rt_int_mod (a b : Int) : Int := if b = 0 then a else HostPyFloorMod a (HostPyAbs b)

/-- `int_div` is `Int.ediv`, Lean's `/` on `Int` (`EvalPrim.lean`: `int_div`). -/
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

/-- `int_mod` is `Int.emod`, Lean's `%` on `Int` (`EvalPrim.lean`: `int_mod`). -/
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

/- source: runtime/py/leanto_rt/__init__.py
def char_of_nat(n: int) -> str:
    """A `Char` is a `str` of one code point. `Char.ofNat`: `"\\0"` unless `n`
    is a Unicode scalar value (not a surrogate, at most U+10FFFF)."""
    return chr(n) if n < 0xD800 or 0xDFFF < n <= 0x10FFFF else "\0"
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

/-! ## Nat53 and Int53: `runtime/py/leanto_rt/__init__.py`, Leanto/Bounded.lean -/

/- source: runtime/py/leanto_rt/__init__.py
MAX53 = 9007199254740991
-/
def rt_MAX53 : Int := 9007199254740991

theorem rt_MAX53_eq : rt_MAX53 = (Leanto.max53 : Int) := rfl

/- source: runtime/py/leanto_rt/__init__.py
def n53(n: int) -> int:
    return min(n, MAX53)
-/
def rt_n53 (n : Int) : Int := min n rt_MAX53

/- source: runtime/py/leanto_rt/__init__.py
def i53(n: int) -> int:
    return max(-MAX53, min(n, MAX53))
-/
def rt_i53 (n : Int) : Int := max (-rt_MAX53) (min n rt_MAX53)

/- source: runtime/py/leanto_rt/__init__.py
def add_n53(a: int, b: int) -> int:
    return min(a + b, MAX53)
-/
def rt_add_n53 (a b : Int) : Int := min (a + b) rt_MAX53

/- source: runtime/py/leanto_rt/__init__.py
def sub_n53(a: int, b: int) -> int:
    return a - b if a > b else 0
-/
def rt_sub_n53 (a b : Int) : Int := if a > b then a - b else 0

/- source: runtime/py/leanto_rt/__init__.py
def mul_n53(a: int, b: int) -> int:
    return min(a * b, MAX53)
-/
def rt_mul_n53 (a b : Int) : Int := min (a * b) rt_MAX53

/- source: runtime/py/leanto_rt/__init__.py
def div_n53(a: int, b: int) -> int:
    return 0 if b == 0 else a // b
-/
def rt_div_n53 (a b : Int) : Int := if b = 0 then 0 else HostPyFloorDiv a b

/- source: runtime/py/leanto_rt/__init__.py
def mod_n53(a: int, b: int) -> int:
    return a if b == 0 else a % b
-/
def rt_mod_n53 (a b : Int) : Int := if b = 0 then a else HostPyFloorMod a b

/- source: runtime/py/leanto_rt/__init__.py
def add_i53(a: int, b: int) -> int:
    return i53(a + b)
-/
def rt_add_i53 (a b : Int) : Int := rt_i53 (a + b)

/- source: runtime/py/leanto_rt/__init__.py
def sub_i53(a: int, b: int) -> int:
    return i53(a - b)
-/
def rt_sub_i53 (a b : Int) : Int := rt_i53 (a - b)

/- source: runtime/py/leanto_rt/__init__.py
def mul_i53(a: int, b: int) -> int:
    return i53(a * b)
-/
def rt_mul_i53 (a b : Int) : Int := rt_i53 (a * b)

/- source: runtime/py/leanto_rt/__init__.py
def div_i53(a: int, b: int) -> int:
    return i53(int_div(a, b))
-/
def rt_div_i53 (a b : Int) : Int := rt_i53 (rt_int_div a b)

/- source: runtime/py/leanto_rt/__init__.py
def mod_i53(a: int, b: int) -> int:
    return int_mod(a, b)
-/
def rt_mod_i53 (a b : Int) : Int := rt_int_mod a b

/-- `i53` is `Int53.ofInt`: the value clamped to `±max53`. -/
theorem rt_i53_eq (n : Int) : rt_i53 n = (Leanto.Int53.ofInt n).val := by
  unfold Leanto.Int53.ofInt rt_i53
  rw [rt_MAX53_eq]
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

theorem rt_n53_eq (n : Nat) : rt_n53 n = ((Leanto.Nat53.ofNat n).val : Int) := by
  show min (n : Int) rt_MAX53 = ((min n Leanto.max53 : Nat) : Int)
  rw [rt_MAX53_eq]
  omega

theorem rt_add_n53_eq (a b : Leanto.Nat53) :
    rt_add_n53 a.val b.val = ((Leanto.Nat53.add a b).val : Int) := by
  show min ((a.val : Int) + b.val) rt_MAX53 = ((min (a.val + b.val) Leanto.max53 : Nat) : Int)
  rw [rt_MAX53_eq]
  omega

theorem rt_sub_n53_eq (a b : Leanto.Nat53) :
    rt_sub_n53 a.val b.val = ((Leanto.Nat53.sub a b).val : Int) := by
  show (if (a.val : Int) > b.val then (a.val : Int) - b.val else 0) = ((a.val - b.val : Nat) : Int)
  split <;> omega

theorem rt_mul_n53_eq (a b : Leanto.Nat53) :
    rt_mul_n53 a.val b.val = ((Leanto.Nat53.mul a b).val : Int) := by
  show min ((a.val : Int) * b.val) rt_MAX53 = ((min (a.val * b.val) Leanto.max53 : Nat) : Int)
  rw [rt_MAX53_eq]
  omega

theorem rt_div_n53_eq (a b : Leanto.Nat53) :
    rt_div_n53 a.val b.val = ((Leanto.Nat53.div a b).val : Int) :=
  rt_nat_div_eq a.val b.val

theorem rt_mod_n53_eq (a b : Leanto.Nat53) :
    rt_mod_n53 a.val b.val = ((Leanto.Nat53.mod a b).val : Int) :=
  rt_nat_mod_eq a.val b.val

theorem rt_add_i53_eq (a b : Leanto.Int53) :
    rt_add_i53 a.val b.val = (Leanto.Int53.add a b).val := by
  rw [rt_add_i53, rt_i53_eq]
  rfl

theorem rt_sub_i53_eq (a b : Leanto.Int53) :
    rt_sub_i53 a.val b.val = (Leanto.Int53.sub a b).val := by
  rw [rt_sub_i53, rt_i53_eq]
  rfl

theorem rt_mul_i53_eq (a b : Leanto.Int53) :
    rt_mul_i53 a.val b.val = (Leanto.Int53.mul a b).val := by
  rw [rt_mul_i53, rt_i53_eq]
  rfl

theorem rt_div_i53_eq (a b : Leanto.Int53) :
    rt_div_i53 a.val b.val = (Leanto.Int53.div a b).val := by
  rw [rt_div_i53, rt_int_div_eq, rt_i53_eq]
  rfl

/-- `Int53.mod` is `ofInt (a % b)`. The remainder of in-range operands is in
`[0, |b|)`, inside the bound, so `ofInt` does nothing to it: the range
hypotheses are the `Int53` fields (`le : val.natAbs ≤ max53`). -/
theorem rt_mod_i53_eq (a b : Leanto.Int53) :
    rt_mod_i53 a.val b.val = (Leanto.Int53.mod a b).val := by
  rw [rt_mod_i53, rt_int_mod_eq]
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
`128`); the backend wraps it to the width (`Leanto/Backend/Python.lean`,
`sintPrim`, quoted below as `backendWrapPy`). `sint_mod`, `sint_shift` and
`sint_pow` are exact helpers: `sint_pow` wraps each multiply itself. -/

/- source: runtime/py/leanto_rt/__init__.py
def sint_div(a: int, b: int) -> int:
    """`IntN.div`: truncating (Python `//` floors); by zero is 0."""
    if b == 0:
        return 0
    q = abs(a) // abs(b)
    return -q if (a < 0) != (b < 0) else q
-/
def rt_sint_div (a b : Int) : Int :=
  if b = 0 then 0 else
    let q := HostPyFloorDiv (HostPyAbs a) (HostPyAbs b)
    if (decide (a < 0)) != (decide (b < 0)) then -q else q

/- source: runtime/py/leanto_rt/__init__.py
def sint_mod(a: int, b: int) -> int:
    """`IntN.mod` (`BitVec.srem`, sign of the dividend); by zero is the dividend."""
    if b == 0:
        return a
    return a - sint_div(a, b) * b
-/
def rt_sint_mod (a b : Int) : Int :=
  if b = 0 then a else a - rt_sint_div a b * b

/- source: runtime/py/leanto_rt/__init__.py
def sint_shift(a: int, bits: int) -> int:
    """`IntN` shift amount: `(amount smod bits)` made non-negative."""
    return (a % bits + bits) % bits
-/
def rt_sint_shift (a bits : Int) : Int :=
  HostPyFloorMod (HostPyFloorMod a bits + bits) bits

/- source: Leanto/Backend/Python.lean
  let wrap (e : String) : String := s!"((({e}) + {half}) & {m}) - {half}"
-/
def backendWrapPy (bits : Nat) (e : Int) : Int :=
  HostPyBitAnd (e + 2 ^ (bits - 1)) (2 ^ bits - 1) - 2 ^ (bits - 1)

/- source: runtime/py/leanto_rt/__init__.py
def sint_pow(bits: int, a: int, n: int) -> int:
    """`IntN.pow`, wrapping each multiply (the exponent is a `Nat`)."""
    acc = 1
    base = a
    half = 1 << (bits - 1)
    mask = (1 << bits) - 1
    while n:
        if n & 1:
            acc = ((acc * base + half) & mask) - half
        base = ((base * base + half) & mask) - half
        n >>= 1
    return acc
-/
/-- `sint_pow`'s `while` loop: `n` is the loop's `n` (`n >>= 1` is `n / 2`),
`acc` and `base` its locals; the `while n` test is the `if h`. -/
def rt_sint_pow_loop (bits : Nat) (n : Nat) (acc base : Int) : Int :=
  if h : n = 0 then acc else
    let half : Int := 2 ^ (bits - 1)
    let mask : Int := 2 ^ bits - 1
    let acc' := if HostPyBitAnd (n : Int) 1 ≠ 0 then HostPyBitAnd (acc * base + half) mask - half else acc
    let base' := HostPyBitAnd (base * base + half) mask - half
    rt_sint_pow_loop bits (n / 2) acc' base'
termination_by n
decreasing_by omega

/-- `sint_pow bits a n` is the loop from `acc = 1`, `base = a`. -/
def rt_sint_pow (bits : Nat) (a : Int) (n : Nat) : Int := rt_sint_pow_loop bits n 1 a

/-! ### Proofs for the fixed-width helpers -/

/-- `sint_div` is truncating division `Int.tdiv` (unwrapped). Lean's `Int8.div`
is `BitVec.sdiv`, whose `toInt` is `tdiv` reduced `bmod 2^w`. -/
theorem rt_sint_div_eq_tdiv (a b : Int) : rt_sint_div a b = a.tdiv b := by
  by_cases hb : b = 0
  · subst hb; simp [rt_sint_div]
  · unfold rt_sint_div HostPyFloorDiv
    simp only [hb, ↓reduceIte]
    by_cases ha : a < 0
    · by_cases hbn : b < 0
      · -- a < 0, b < 0: (-a) / (-b) = tdiv a b
        have h1 : HostPyAbs a = -a := by simp [HostPyAbs, ha]
        have h2 : HostPyAbs b = -b := by simp [HostPyAbs, hbn]
        have e1 : Int.fdiv (HostPyAbs a) (HostPyAbs b) = (-a) / (-b) := by
          rw [h1, h2]; exact Int.fdiv_eq_ediv_of_nonneg _ (by omega)
        have e2 : a.tdiv b = (-a) / (-b) := by
          rw [← Int.neg_tdiv_neg, Int.tdiv_eq_ediv_of_nonneg (by omega)]
        have hs : (decide (a < 0) != decide (b < 0)) = false := by simp [ha, hbn]
        rw [e1, e2, hs]
        simp
      · -- a < 0, b > 0: -((-a) / b) = tdiv a b
        have h1 : HostPyAbs a = -a := by simp [HostPyAbs, ha]
        have h2 : HostPyAbs b = b := by simp [HostPyAbs, hbn]
        have e1 : Int.fdiv (HostPyAbs a) (HostPyAbs b) = (-a) / b := by
          rw [h1, h2]; exact Int.fdiv_eq_ediv_of_nonneg _ (by omega)
        have e2 : a.tdiv b = -((-a) / b) := by
          rw [← Int.tdiv_eq_ediv_of_nonneg (show (0:Int) ≤ -a by omega), Int.neg_tdiv,
            Int.neg_neg]
        have hs : (decide (a < 0) != decide (b < 0)) = true := by simp [ha, hbn]
        rw [e1, e2, hs]
        simp
    · by_cases hbn : b < 0
      · -- a ≥ 0, b < 0: -(a / (-b)) = tdiv a b
        have h1 : HostPyAbs a = a := by simp [HostPyAbs, ha]
        have h2 : HostPyAbs b = -b := by simp [HostPyAbs, hbn]
        have e1 : Int.fdiv (HostPyAbs a) (HostPyAbs b) = a / (-b) := by
          rw [h1, h2]; exact Int.fdiv_eq_ediv_of_nonneg _ (by omega)
        have e2 : a.tdiv b = -(a / (-b)) := by
          rw [← Int.tdiv_eq_ediv_of_nonneg (show (0:Int) ≤ a by omega), ← Int.tdiv_neg,
            Int.neg_neg]
        have hs : (decide (a < 0) != decide (b < 0)) = true := by simp [ha, hbn]
        rw [e1, e2, hs]
        simp
      · -- a ≥ 0, b > 0: a / b = tdiv a b
        have h1 : HostPyAbs a = a := by simp [HostPyAbs, ha]
        have h2 : HostPyAbs b = b := by simp [HostPyAbs, hbn]
        have e1 : Int.fdiv (HostPyAbs a) (HostPyAbs b) = a / b := by
          rw [h1, h2]; exact Int.fdiv_eq_ediv_of_nonneg _ (by omega)
        have e2 : a.tdiv b = a / b := Int.tdiv_eq_ediv_of_nonneg (by omega)
        have hs : (decide (a < 0) != decide (b < 0)) = false := by simp [ha, hbn]
        rw [e1, e2, hs]
        simp

/-- `sint_mod` is `Int.tmod` (`BitVec.srem`'s `toInt`). -/
theorem rt_sint_mod_eq_tmod (a b : Int) : rt_sint_mod a b = a.tmod b := by
  by_cases hb : b = 0
  · subst hb; simp [rt_sint_mod]
  · unfold rt_sint_mod
    simp only [hb, ↓reduceIte]
    rw [rt_sint_div_eq_tdiv, Int.tmod_def, Int.mul_comm (a.tdiv b) b]

/-- Two integers in `[-H, H)` that agree modulo `M = 2H` are equal. -/
theorem eq_of_range_cong {H M a b : Int} (hM : M = 2 * H)
    (ha1 : -H ≤ a) (ha2 : a < H) (hb1 : -H ≤ b) (hb2 : b < H) (hab : a % M = b % M) : a = b := by
  have hdvd : M ∣ (a - b) :=
    Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hab, Int.sub_self, Int.zero_emod])
  have h0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd (by omega)
  omega

/-- `backendWrapPy (k+1) z` in closed form: `(z + 2^k) % 2^(k+1) - 2^k`. -/
theorem wrap_val (k : Nat) (z : Int) :
    backendWrapPy (k + 1) z = (z + 2 ^ k) % (2:Int) ^ (k + 1) - 2 ^ k := by
  unfold backendWrapPy HostPyBitAnd
  simp only [Nat.add_sub_cancel]
  rw [show (2:Int) ^ (k + 1) - 1 + 1 = 2 ^ (k + 1) by omega]

/-- The backend wrap always lands in the signed range `[-2^(bits-1), 2^(bits-1))`. -/
theorem wrap_range (bits : Nat) (hb : 1 ≤ bits) (z : Int) :
    -(2 ^ (bits - 1) : Int) ≤ backendWrapPy bits z ∧ backendWrapPy bits z < 2 ^ (bits - 1) := by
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
    backendWrapPy bits z % (2:Int) ^ bits = z % (2:Int) ^ bits := by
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

/-- `n & 1 ≠ 0` (Python, `HostPyBitAnd` with mask 1) is `n` odd. -/
theorem hpar (n : Nat) : HostPyBitAnd (n : Int) 1 ≠ 0 ↔ n % 2 = 1 := by
  unfold HostPyBitAnd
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
    -(2 ^ (bits - 1) : Int) ≤ rt_sint_pow_loop bits n acc base ∧
      rt_sint_pow_loop bits n acc base < 2 ^ (bits - 1) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro acc base h1 h2
    rw [rt_sint_pow_loop]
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
    rt_sint_pow_loop bits n acc base % (2:Int) ^ bits = (acc * base ^ n) % (2:Int) ^ bits := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro acc base
    rw [rt_sint_pow_loop]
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
theorem rt_sint_pow_range_cong (bits : Nat) (hb : 2 ≤ bits) (a : Int) (n : Nat) :
    -(2 ^ (bits - 1) : Int) ≤ rt_sint_pow bits a n ∧ rt_sint_pow bits a n < 2 ^ (bits - 1) ∧
      rt_sint_pow bits a n % (2:Int) ^ bits = (a ^ n) % (2:Int) ^ bits := by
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
    rt_sint_shift y.toInt k = (y.smod (BitVec.ofNat w k)).toInt := by
  have hkI : (0:Int) ≤ (k : Int) := by omega
  have hs : (y.smod (BitVec.ofNat w k)).toInt = y.toInt % (k : Int) := by
    rw [BitVec.toInt_smod, hk, Int.fmod_eq_emod_of_nonneg _ hkI]
  rw [hs]
  unfold rt_sint_shift HostPyFloorMod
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
theorem rt_sint_pow_eq_int8 (x : Int8) (n : Nat) :
    rt_sint_pow 8 x.toInt n = (Int8.pow x n).toInt := by
  obtain ⟨h1, h2, h3⟩ := rt_sint_pow_range_cong 8 (by decide) x.toInt n
  have l1 := BitVec.le_toInt (Int8.pow x n).toBitVec
  have l2 := BitVec.toInt_lt (x := (Int8.pow x n).toBitVec)
  exact eq_of_range_cong (H := (2:Int) ^ (8 - 1)) (M := (2:Int) ^ 8) (by decide)
    h1 h2 l1 l2 (h3.trans (int8_pow_cong x n).symm)

/-- `sint_div`, wrapped as the backend emits it, is `Int8.div`. -/
theorem rt_sint_div_wrap_int8 (x y : Int8) :
    backendWrapPy 8 (rt_sint_div x.toInt y.toInt) = (Int8.div x y).toInt := by
  rw [rt_sint_div_eq_tdiv]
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
theorem rt_sint_mod_eq_int8 (x y : Int8) :
    rt_sint_mod x.toInt y.toInt = (Int8.mod x y).toInt := by
  rw [rt_sint_mod_eq_tmod]
  exact (BitVec.toInt_srem _ _).symm

/-- The shift amount of `sint_shift` at width 8 is `Int8`'s `smod 8`. -/
theorem rt_sint_shift_eq_int8 (y : Int8) :
    rt_sint_shift y.toInt 8 = (y.toBitVec.smod (BitVec.ofNat 8 8)).toInt :=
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
theorem rt_sint_pow_eq_int16 (x : Int16) (n : Nat) :
    rt_sint_pow 16 x.toInt n = (Int16.pow x n).toInt := by
  obtain ⟨h1, h2, h3⟩ := rt_sint_pow_range_cong 16 (by decide) x.toInt n
  have l1 := BitVec.le_toInt (Int16.pow x n).toBitVec
  have l2 := BitVec.toInt_lt (x := (Int16.pow x n).toBitVec)
  exact eq_of_range_cong (H := (2:Int) ^ (16 - 1)) (M := (2:Int) ^ 16) (by decide)
    h1 h2 l1 l2 (h3.trans (int16_pow_cong x n).symm)

/-- `sint_div`, wrapped as the backend emits it, is `Int16.div`. -/
theorem rt_sint_div_wrap_int16 (x y : Int16) :
    backendWrapPy 16 (rt_sint_div x.toInt y.toInt) = (Int16.div x y).toInt := by
  rw [rt_sint_div_eq_tdiv]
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
theorem rt_sint_mod_eq_int16 (x y : Int16) :
    rt_sint_mod x.toInt y.toInt = (Int16.mod x y).toInt := by
  rw [rt_sint_mod_eq_tmod]
  exact (BitVec.toInt_srem _ _).symm

/-- The shift amount of `sint_shift` at width 16 is `Int16`'s `smod 16`. -/
theorem rt_sint_shift_eq_int16 (y : Int16) :
    rt_sint_shift y.toInt 16 = (y.toBitVec.smod (BitVec.ofNat 16 16)).toInt :=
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
theorem rt_sint_pow_eq_int32 (x : Int32) (n : Nat) :
    rt_sint_pow 32 x.toInt n = (Int32.pow x n).toInt := by
  obtain ⟨h1, h2, h3⟩ := rt_sint_pow_range_cong 32 (by decide) x.toInt n
  have l1 := BitVec.le_toInt (Int32.pow x n).toBitVec
  have l2 := BitVec.toInt_lt (x := (Int32.pow x n).toBitVec)
  exact eq_of_range_cong (H := (2:Int) ^ (32 - 1)) (M := (2:Int) ^ 32) (by decide)
    h1 h2 l1 l2 (h3.trans (int32_pow_cong x n).symm)

/-- `sint_div`, wrapped as the backend emits it, is `Int32.div`. -/
theorem rt_sint_div_wrap_int32 (x y : Int32) :
    backendWrapPy 32 (rt_sint_div x.toInt y.toInt) = (Int32.div x y).toInt := by
  rw [rt_sint_div_eq_tdiv]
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
theorem rt_sint_mod_eq_int32 (x y : Int32) :
    rt_sint_mod x.toInt y.toInt = (Int32.mod x y).toInt := by
  rw [rt_sint_mod_eq_tmod]
  exact (BitVec.toInt_srem _ _).symm

/-- The shift amount of `sint_shift` at width 32 is `Int32`'s `smod 32`. -/
theorem rt_sint_shift_eq_int32 (y : Int32) :
    rt_sint_shift y.toInt 32 = (y.toBitVec.smod (BitVec.ofNat 32 32)).toInt :=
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
theorem rt_sint_pow_eq_int64 (x : Int64) (n : Nat) :
    rt_sint_pow 64 x.toInt n = (Int64.pow x n).toInt := by
  obtain ⟨h1, h2, h3⟩ := rt_sint_pow_range_cong 64 (by decide) x.toInt n
  have l1 := BitVec.le_toInt (Int64.pow x n).toBitVec
  have l2 := BitVec.toInt_lt (x := (Int64.pow x n).toBitVec)
  exact eq_of_range_cong (H := (2:Int) ^ (64 - 1)) (M := (2:Int) ^ 64) (by decide)
    h1 h2 l1 l2 (h3.trans (int64_pow_cong x n).symm)

/-- `sint_div`, wrapped as the backend emits it, is `Int64.div`. -/
theorem rt_sint_div_wrap_int64 (x y : Int64) :
    backendWrapPy 64 (rt_sint_div x.toInt y.toInt) = (Int64.div x y).toInt := by
  rw [rt_sint_div_eq_tdiv]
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
theorem rt_sint_mod_eq_int64 (x y : Int64) :
    rt_sint_mod x.toInt y.toInt = (Int64.mod x y).toInt := by
  rw [rt_sint_mod_eq_tmod]
  exact (BitVec.toInt_srem _ _).symm

/-- The shift amount of `sint_shift` at width 64 is `Int64`'s `smod 64`. -/
theorem rt_sint_shift_eq_int64 (y : Int64) :
    rt_sint_shift y.toInt 64 = (y.toBitVec.smod (BitVec.ofNat 64 64)).toInt :=
  sint_shift_gen y.toBitVec (by decide) (by decide)

end Correctness.Runtime.Python
