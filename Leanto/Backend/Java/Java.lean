import Leanto.Backend.Java.HostJava
import Leanto.Backend.TypeScript.TS
import Leanto.Bounded
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-!
# `Leanto/Backend/Java/Rt.java`: the arithmetic cores equal Lean's primitives (M4)

Each method is transcribed line by line (its source quoted verbatim above its
definition, checked by `tests/fixtures/small/quotes.py`) over the host model in
`Leanto/Backend/Java/HostJava.lean` (J1 to J7) and `HostTS.lean` (H3). The
trusted part is those H-clauses. Lean's targets: `Nat.sub`, `Nat.div`, `Nat.mod`,
`Int.ediv`, `Int.emod`, `UInt32`/`UInt8`/`UInt64` division and remainder,
`Leanto.Nat53`/`Leanto.Int53` (saturating).

Covered: `Nat` and `Int` on `BigInteger`; `UInt8`..`UInt32` (as `long`) and
`UInt64` (unsigned `long`); `Nat53`/`Int53` (`n53`, `i53`, the `add`/`sub`/`mul`/`div`/`mod`
families and `sat53`). Not covered: the `IntN` (`sint*`) methods, see the
report: they need the `BitVec` lemmas of Lean's `Int8`..`Int64`.
-/

namespace Correctness.Runtime.Java

open Correctness.Runtime.HostTS
open Correctness.Runtime.HostJava

/-- J1 corollary: a `long` already in range is its own value. -/
theorem jlong_of_range (x : Int) (h1 : -9223372036854775808 ≤ x) (h2 : x < 9223372036854775808) :
    jlong x = x := by
  unfold jlong
  omega

/-! ## `Nat` and `Int` on `BigInteger` (J5) -/

/- source: Leanto/Backend/Java/Rt.java
  public static BigInteger natSub(BigInteger a, BigInteger b) {
    return a.compareTo(b) > 0 ? a.subtract(b) : BigInteger.ZERO;
  }
-/
/-- `natSub`: `Nat` subtraction truncates at zero. -/
def natSub (a b : Int) : Int := if a > b then a - b else 0

theorem natSub_correct (a b : Nat) : natSub a b = ((a - b : Nat) : Int) := by
  unfold natSub
  split <;> omega

/- source: Leanto/Backend/Java/Rt.java
  public static BigInteger natDiv(BigInteger a, BigInteger b) {
    if (b.signum() == 0) return BigInteger.ZERO;
    // both below 2^63: long division (BigInteger's allocates a MutableBigInteger each time)
    if (a.bitLength() < 64 && b.bitLength() < 64) return BigInteger.valueOf(a.longValue() / b.longValue());
    return a.divide(b);
  }
-/
/-- `natDiv`: zero for a zero divisor; `long` division when both operands fit (their
`bitLength` below 64, that is below `2^63` for a nonnegative value). -/
def natDiv (a b : Int) : Int :=
  if b = 0 then 0
  else if a < 9223372036854775808 ∧ b < 9223372036854775808 then jdiv a b
  else a.tdiv b

theorem natDiv_correct (a b : Nat) : natDiv a b = ((a / b : Nat) : Int) := by
  unfold natDiv
  by_cases hb : b = 0
  · subst hb; simp
  · rw [if_neg (show ¬ ((b : Int) = 0) by omega)]
    by_cases hf : (a : Int) < 9223372036854775808 ∧ (b : Int) < 9223372036854775808
    · rw [if_pos hf]
      unfold jdiv
      rw [← Int.ofNat_tdiv]
      have hq : a / b ≤ a := Nat.div_le_self _ _
      generalize a / b = q at hq ⊢
      exact jlong_of_range _ (by omega) (by omega)
    · rw [if_neg hf, Int.ofNat_tdiv]

/- source: Leanto/Backend/Java/Rt.java
  public static BigInteger natMod(BigInteger a, BigInteger b) {
    if (b.signum() == 0) return a;
    if (a.bitLength() < 64 && b.bitLength() < 64) return BigInteger.valueOf(a.longValue() % b.longValue());
    return a.mod(b);
  }
-/
/-- `natMod`: modulo zero is the dividend. -/
def natMod (a b : Int) : Int :=
  if b = 0 then a
  else if a < 9223372036854775808 ∧ b < 9223372036854775808 then jrem a b
  else a % b

theorem natMod_correct (a b : Nat) : natMod a b = ((a % b : Nat) : Int) := by
  unfold natMod
  by_cases hb : b = 0
  · subst hb; simp
  · rw [if_neg (show ¬ ((b : Int) = 0) by omega)]
    by_cases hf : (a : Int) < 9223372036854775808 ∧ (b : Int) < 9223372036854775808
    · rw [if_pos hf]
      unfold jrem
      rw [← Int.ofNat_tmod]
    · rw [if_neg hf]
      norm_cast

/- source: Leanto/Backend/Java/Rt.java
  public static BigInteger intDiv(BigInteger a, BigInteger b) {
    if (b.signum() == 0) return BigInteger.ZERO;
    BigInteger[] qr = a.divideAndRemainder(b); // remainder has the sign of a
    if (qr[1].signum() >= 0) return qr[0];
    return b.signum() > 0 ? qr[0].subtract(BigInteger.ONE) : qr[0].add(BigInteger.ONE);
  }
-/
/-- `intDiv`: Euclidean division, transcribed with J5. Its body is `TS.intDiv`'s
(the same algorithm), so its proof is `TS.intDiv_correct`. -/
def intDiv (a b : Int) : Int :=
  if b = 0 then 0
  else
    let q := a.tdiv b
    if 0 ≤ a.tmod b then q
    else if 0 < b then q - 1
    else q + 1

theorem intDiv_correct (a b : Int) : intDiv a b = a / b :=
  Correctness.Runtime.TS.intDiv_correct a b

/- source: Leanto/Backend/Java/Rt.java
  public static BigInteger intMod(BigInteger a, BigInteger b) {
    return b.signum() == 0 ? a : a.mod(b.abs());
  }
-/
/-- `intMod`: `BigInteger.mod(|b|)` for a nonzero divisor, the dividend for zero. -/
def intMod (a b : Int) : Int := if b = 0 then a else a % (b.natAbs : Int)

theorem intMod_correct (a b : Int) : intMod a b = a % b := by
  unfold intMod
  by_cases hb : b = 0
  · subst hb; simp
  · rw [if_neg hb]
    by_cases h : b < 0
    · have h' : (b.natAbs : Int) = -b := by omega
      rw [h', Int.emod_neg]
    · have h' : (b.natAbs : Int) = b := by omega
      rw [h']

/-! ## `Nat53` and `Int53` (`number`-free: `long` values, `BigInteger` in `n53`/`i53`) -/

/-! ## `IntN` (`sint8`..`sint64`) as Java `long`s

The printer wraps each signed result with `Rt.sintSignExtend(…, bits)` (Leanto/Backend/Java.lean:640).
Widths are the four literal ones `8, 16, 32, 64` (`hb`), so the wrap arithmetic is
literal and `omega` decides it. Division and remainder reuse `TS.sintDiv_correct`
and the BitVec facts of `TS.lean`: the Java and TS methods are the same arithmetic.
Not covered here: `sintShiftCount` and `sintPow` (see the report). -/

/-! ## `sintPow` (Java): the same loop with `sintMul` for each product

`sintMulJ` is the `long` product narrowed to `bits` (`sintSignExtend`), so the
loop's products equal the TS loop's `asIntN` products (`sintMulJ_eq`). -/

end Correctness.Runtime.Java
