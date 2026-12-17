import Leanto.Runtime.HostJava
import Leanto.Runtime.TS
import Leanto.Bounded
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-!
# `runtime/java/leanto/rt/Rt.java`: the arithmetic cores equal Lean's primitives (M4)

Each method is transcribed line by line (its source quoted verbatim above its
definition, checked by `tests/correctness/run.sh`) over the host model in
`Leanto/Runtime/HostJava.lean` (J1 to J7) and `HostTS.lean` (H3). The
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

/-- The unsigned value of a `long` holding `x`, for `0 ≤ x < 2^64`. -/
theorem unsignedOf_jlong (x : Int) (h0 : 0 ≤ x) (h1 : x < 18446744073709551616) :
    unsignedOf (jlong x) = x := by
  unfold unsignedOf jlong
  omega

/-! ## `Nat` and `Int` on `BigInteger` (J5) -/

/- source: runtime/java/leanto/rt/Rt.java
  public static BigInteger natSub(BigInteger a, BigInteger b) {
    return a.compareTo(b) > 0 ? a.subtract(b) : BigInteger.ZERO;
  }
-/
/-- `natSub`: `Nat` subtraction truncates at zero. -/
def natSub (a b : Int) : Int := if a > b then a - b else 0

theorem natSub_correct (a b : Nat) : natSub a b = ((a - b : Nat) : Int) := by
  unfold natSub
  split <;> omega

/- source: runtime/java/leanto/rt/Rt.java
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

/- source: runtime/java/leanto/rt/Rt.java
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

/- source: runtime/java/leanto/rt/Rt.java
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

/- source: runtime/java/leanto/rt/Rt.java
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

/-! ## `UInt8`..`UInt32` (as `long`, nonnegative) and `UInt64` (unsigned `long`) -/

/- source: runtime/java/leanto/rt/Rt.java
  public static long uintDiv(long a, long b) {
    return b == 0 ? 0 : a / b;
  }
-/
/-- `uintDiv`: `UInt8`..`UInt32` division; by zero is zero. -/
def uintDiv (a b : Int) : Int := if b == 0 then 0 else a.tdiv b

theorem uintDiv_correct8 (a b : UInt8) : uintDiv (a.toNat : Int) (b.toNat : Int) = ((a / b).toNat : Int) := by
  unfold uintDiv
  rw [UInt8.toNat_div]
  by_cases hb : b.toNat = 0
  · rw [if_pos (by simp [hb]), hb, Nat.div_zero]
    simp
  · rw [if_neg (by simp only [beq_iff_eq]; omega), ← Int.ofNat_tdiv]

theorem uintDiv_correct32 (a b : UInt32) : uintDiv (a.toNat : Int) (b.toNat : Int) = ((a / b).toNat : Int) := by
  unfold uintDiv
  rw [UInt32.toNat_div]
  by_cases hb : b.toNat = 0
  · rw [if_pos (by simp [hb]), hb, Nat.div_zero]
    simp
  · rw [if_neg (by simp only [beq_iff_eq]; omega), ← Int.ofNat_tdiv]

/- source: runtime/java/leanto/rt/Rt.java
  public static long uintMod(long a, long b) {
    return b == 0 ? a : a % b;
  }
-/
/-- `uintMod`: modulo zero is the dividend. -/
def uintMod (a b : Int) : Int := if b == 0 then a else a.tmod b

theorem uintMod_correct32 (a b : UInt32) : uintMod (a.toNat : Int) (b.toNat : Int) = ((a % b).toNat : Int) := by
  unfold uintMod
  rw [UInt32.toNat_mod]
  by_cases hb : b.toNat = 0
  · rw [if_pos (by simp [hb]), hb, Nat.mod_zero]
  · rw [if_neg (by simp only [beq_iff_eq]; omega), ← Int.ofNat_tmod]

/-- `jlong x = 0` exactly when `x = 0`, for an unsigned `x < 2^64` (the zero test of `Long.MIN`-free bit patterns). -/
theorem jlong_zero_iff (x : Int) (h0 : 0 ≤ x) (h1 : x < 18446744073709551616) :
    jlong x = 0 ↔ x = 0 := by
  unfold jlong
  constructor
  · intro h; omega
  · intro h; omega

/- source: runtime/java/leanto/rt/Rt.java
  public static long uint64Div(long a, long b) {
    return b == 0 ? 0 : Long.divideUnsigned(a, b);
  }
-/
/-- `uint64Div`: unsigned division on the bit pattern; by zero is zero. -/
def uint64Div (a b : Int) : Int :=
  if b = 0 then 0 else jlong (unsignedOf a / unsignedOf b)

theorem uint64Div_correct (a b : UInt64) :
    uint64Div (jlong a.toNat) (jlong b.toNat) = jlong ((a / b).toNat : Int) := by
  have hA := a.toNat_lt
  have hB := b.toNat_lt
  have hA' : (a.toNat : Int) < 18446744073709551616 := by omega
  have hB' : (b.toNat : Int) < 18446744073709551616 := by omega
  have hA0 : (0 : Int) ≤ a.toNat := by omega
  have hB0 : (0 : Int) ≤ b.toNat := by omega
  unfold uint64Div
  rw [unsignedOf_jlong (a.toNat : Int) hA0 hA', unsignedOf_jlong (b.toNat : Int) hB0 hB', UInt64.toNat_div]
  by_cases hb : b.toNat = 0
  · rw [if_pos ((jlong_zero_iff _ hB0 hB').mpr (by exact_mod_cast hb)), hb, Nat.div_zero]
    exact ((jlong_zero_iff 0 (Int.le_refl _) (by decide)).mpr rfl).symm
  · have hnz : ¬ (jlong (b.toNat : Int) = 0) := fun h => hb (by exact_mod_cast (jlong_zero_iff _ hB0 hB').mp h)
    rw [if_neg hnz, ← Int.tdiv_eq_ediv_of_nonneg hA0, ← Int.ofNat_tdiv]

/- source: runtime/java/leanto/rt/Rt.java
  public static long uint64Mod(long a, long b) {
    return b == 0 ? a : Long.remainderUnsigned(a, b);
  }
-/
/-- `uint64Mod`: unsigned remainder on the bit pattern; modulo zero is the dividend. -/
def uint64Mod (a b : Int) : Int :=
  if b = 0 then a else jlong (unsignedOf a % unsignedOf b)

theorem uint64Mod_correct (a b : UInt64) :
    uint64Mod (jlong a.toNat) (jlong b.toNat) = jlong ((a % b).toNat : Int) := by
  have hA := a.toNat_lt
  have hB := b.toNat_lt
  have hA' : (a.toNat : Int) < 18446744073709551616 := by omega
  have hB' : (b.toNat : Int) < 18446744073709551616 := by omega
  have hA0 : (0 : Int) ≤ a.toNat := by omega
  have hB0 : (0 : Int) ≤ b.toNat := by omega
  unfold uint64Mod
  rw [unsignedOf_jlong (a.toNat : Int) hA0 hA', unsignedOf_jlong (b.toNat : Int) hB0 hB', UInt64.toNat_mod]
  by_cases hb : b.toNat = 0
  · rw [if_pos ((jlong_zero_iff _ hB0 hB').mpr (by exact_mod_cast hb)), hb, Nat.mod_zero]
  · have hnz : ¬ (jlong (b.toNat : Int) = 0) := fun h => hb (by exact_mod_cast (jlong_zero_iff _ hB0 hB').mp h)
    rw [if_neg hnz, ← Int.natCast_emod]

/- source: runtime/java/leanto/rt/Rt.java
  public static BigInteger uint64ToNat(long a) {
    BigInteger n = BigInteger.valueOf(a);
    return a >= 0 ? n : n.add(BigInteger.ONE.shiftLeft(64));
  }
-/
/-- `uint64ToNat`: the unsigned value of the bit pattern. -/
def uint64ToNat (a : Int) : Int := if a < 0 then a + 18446744073709551616 else a

theorem uint64ToNat_correct (a : UInt64) : uint64ToNat (jlong a.toNat) = (a.toNat : Int) := by
  have hA := a.toNat_lt
  unfold uint64ToNat jlong
  split <;> omega

/-! ## `Nat53` and `Int53` (`number`-free: `long` values, `BigInteger` in `n53`/`i53`) -/

/-- `Nat.min` under a cast, against `Int`'s `min` (omega does not read `Nat.min`). -/
theorem natMin_cast (x : Nat) :
    ((Nat.min x 9007199254740991 : Nat) : Int) = min (x : Int) 9007199254740991 := by
  simp only [Nat.min_def, Int.min_def]
  repeat' split
  all_goals omega

/- source: runtime/java/leanto/rt/Rt.java
  private static long sat53(long x) {
    return Math.max(-MAX53, Math.min(x, MAX53));
  }
-/
/-- `sat53`: clamped to `±MAX53`. -/
def sat53 (x : Int) : Int := max (-max53) (min x max53)

theorem sat53_eq_clamp (x : Int) : sat53 x = Leanto.Int53.clamp x := by
  unfold sat53 Leanto.Int53.clamp max53 Leanto.max53
  rfl

/- source: runtime/java/leanto/rt/Rt.java
  public static long n53(BigInteger n) {
    return n.compareTo(BIG_MAX53) > 0 ? MAX53 : n.longValueExact();
  }
-/
/-- `n53`: `Nat53.ofNat` (`BigInteger` in Java). -/
def n53 (n : Int) : Int := if n > max53 then max53 else n

theorem n53_correct (n : Nat) : n53 n = ((Leanto.Nat53.ofNat n).val : Int) := by
  rw [Leanto.Nat53.val_ofNat]
  unfold n53 max53 Leanto.max53
  simp only [Nat.min_def]
  repeat' split
  all_goals omega

/- source: runtime/java/leanto/rt/Rt.java
  public static long i53(BigInteger n) {
    return n.compareTo(BIG_MAX53) > 0 ? MAX53 : n.compareTo(BIG_MAX53.negate()) < 0 ? -MAX53 : n.longValueExact();
  }
-/
/-- `i53`: `Int53.ofInt`, clamped to `±MAX53`. -/
def i53 (n : Int) : Int := if n > max53 then max53 else if n < -max53 then -max53 else n

theorem i53_correct (n : Int) : i53 n = (Leanto.Int53.ofInt n).val := by
  rw [Leanto.Int53.val_ofInt, ← sat53_eq_clamp]
  unfold i53 sat53 max53
  repeat' split
  all_goals omega

/- source: runtime/java/leanto/rt/Rt.java
  public static long addN53(long a, long b) {
    return Math.min(a + b, MAX53);
  }
-/
/-- `addN53`: `Math.min(a + b, MAX53)`; `a + b` is a `long` sum, which wraps only past `2^63`. -/
def addN53 (a b : Int) : Int := min (jlong (a + b)) max53

theorem addN53_correct (a b : Leanto.Nat53) : addN53 a.val b.val = ((a + b).val : Int) := by
  have ha := a.le
  have hb := b.le
  unfold Leanto.max53 at ha hb
  unfold addN53 max53
  rw [jlong_of_range _ (by omega) (by omega), Leanto.Nat53.val_add]
  unfold Leanto.max53
  simp only [Int.min_def, Nat.min_def]
  repeat' split
  all_goals omega

/- source: runtime/java/leanto/rt/Rt.java
  public static long subN53(long a, long b) {
    return a > b ? a - b : 0;
  }
-/
/-- `subN53`: truncated at zero, as `Nat`. -/
def subN53 (a b : Int) : Int := if a > b then a - b else 0

theorem subN53_correct (a b : Leanto.Nat53) : subN53 a.val b.val = ((a - b).val : Int) := by
  unfold subN53
  rw [Leanto.Nat53.val_sub]
  split <;> omega

/- source: runtime/java/leanto/rt/Rt.java
  public static long mulN53(long a, long b) {
    return Math.min(Math.multiplyHigh(a, b) != 0 ? MAX53 : a * b < 0 ? MAX53 : a * b, MAX53);
  }
-/
/-- `mulN53`: `Math.min(Math.multiplyHigh(a, b) != 0 ? MAX53 : a * b < 0 ? MAX53 : a * b, MAX53)`. -/
def mulN53 (a b : Int) : Int :=
  min (if multiplyHigh a b ≠ 0 then max53 else if jlong (a * b) < 0 then max53 else jlong (a * b)) max53

theorem mulN53_correct (a b : Leanto.Nat53) : mulN53 a.val b.val = ((a * b).val : Int) := by
  have ha := a.le
  have hb := b.le
  unfold Leanto.max53 at ha hb
  unfold mulN53 multiplyHigh
  rw [Leanto.Nat53.val_mul]
  unfold Leanto.max53 max53
  rw [natMin_cast]
  have hc : ((a.val * b.val : Nat) : Int) = (a.val : Int) * (b.val : Int) := by push_cast; rfl
  rw [hc]
  have hp0 : (0 : Int) ≤ (a.val : Int) * (b.val : Int) := Int.mul_nonneg (by omega) (by omega)
  generalize (a.val : Int) * (b.val : Int) = p at hp0 ⊢
  unfold jlong
  simp only [Int.min_def, Int.max_def]
  repeat' split
  all_goals omega

/- source: runtime/java/leanto/rt/Rt.java
  public static long divN53(long a, long b) {
    return b == 0 ? 0 : a / b;
  }
-/
/-- `divN53`: `b == 0 ? 0 : a / b` on `long`s (nonnegative here, so `Nat` division). -/
def divN53 (a b : Int) : Int := if b = 0 then 0 else jdiv a b

theorem divN53_correct (a b : Leanto.Nat53) : divN53 a.val b.val = ((a / b).val : Int) := by
  have ha := a.le
  unfold Leanto.max53 at ha
  unfold divN53 jdiv
  rw [Leanto.Nat53.val_div]
  by_cases hb : b.val = 0
  · rw [if_pos (show ((b.val : Nat) : Int) = 0 by omega), hb]
    simp
  · rw [if_neg (show ¬ ((b.val : Nat) : Int) = 0 by omega), ← Int.ofNat_tdiv]
    have hq := Nat.div_le_self a.val b.val
    generalize a.val / b.val = q at hq ⊢
    exact jlong_of_range _ (by omega) (by omega)

/- source: runtime/java/leanto/rt/Rt.java
  public static long modN53(long a, long b) {
    return b == 0 ? a : a % b;
  }
-/
/-- `modN53`: `b == 0 ? a : a % b` on `long`s. -/
def modN53 (a b : Int) : Int := if b = 0 then a else jrem a b

theorem modN53_correct (a b : Leanto.Nat53) : modN53 a.val b.val = ((a % b).val : Int) := by
  unfold modN53 jrem
  rw [Leanto.Nat53.val_mod]
  by_cases hb : b.val = 0
  · rw [if_pos (show ((b.val : Nat) : Int) = 0 by omega), hb]
    simp
  · rw [if_neg (show ¬ ((b.val : Nat) : Int) = 0 by omega), ← Int.ofNat_tmod]

/- source: runtime/java/leanto/rt/Rt.java
  public static long addI53(long a, long b) {
    return sat53(a + b);
  }
-/
/-- `addI53`: `sat53(a + b)`. -/
def addI53 (a b : Int) : Int := sat53 (jlong (a + b))

theorem addI53_correct (a b : Leanto.Int53) : addI53 a.val b.val = (a + b).val := by
  unfold addI53
  rw [jlong_of_range _ (by have := a.le; have := b.le; unfold Leanto.max53 at *; omega)
    (by have := a.le; have := b.le; unfold Leanto.max53 at *; omega), Leanto.Int53.val_add,
    sat53_eq_clamp]

/- source: runtime/java/leanto/rt/Rt.java
  public static long subI53(long a, long b) {
    return sat53(a - b);
  }
-/
/-- `subI53`: `sat53(a - b)`. -/
def subI53 (a b : Int) : Int := sat53 (jlong (a - b))

theorem subI53_correct (a b : Leanto.Int53) : subI53 a.val b.val = (a - b).val := by
  unfold subI53
  rw [jlong_of_range _ (by have := a.le; have := b.le; unfold Leanto.max53 at *; omega)
    (by have := a.le; have := b.le; unfold Leanto.max53 at *; omega), Leanto.Int53.val_sub,
    sat53_eq_clamp]

/- source: runtime/java/leanto/rt/Rt.java
  public static long mulI53(long a, long b) {
    long hi = Math.multiplyHigh(a, b), lo = a * b;
    if (hi != (lo >> 63)) return (a < 0) == (b < 0) ? MAX53 : -MAX53;
    return sat53(lo);
  }
-/
/-- `mulI53`: the `long` product's high word against its sign extension (overflow), else `sat53`. -/
def mulI53 (a b : Int) : Int :=
  if multiplyHigh a b ≠ shr63 (jlong (a * b))
  then (if (a < 0 ↔ b < 0) then max53 else -max53)
  else sat53 (jlong (a * b))

/-- Equal signs give a nonnegative product. -/
theorem sign_mul_nonneg_of_iff (a b : Int) (h : a < 0 ↔ b < 0) : 0 ≤ a * b := by
  rcases Int.lt_or_le a 0 with h1 | h1
  · have h2 : b < 0 := h.mp h1
    rw [← Int.neg_mul_neg]
    exact Int.mul_nonneg (by omega) (by omega)
  · have h2 : ¬ b < 0 := fun h2 => absurd (h.mpr h2) (by omega)
    exact Int.mul_nonneg h1 (by omega)

/-- Opposite signs give a nonpositive product. -/
theorem sign_mul_nonpos_of_not_iff (a b : Int) (h : ¬ (a < 0 ↔ b < 0)) : a * b ≤ 0 := by
  rcases Int.lt_or_le a 0 with h1 | h1
  · have h2 : ¬ b < 0 := fun h2 => h ⟨fun _ => h2, fun _ => h1⟩
    exact Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
  · rcases Int.lt_or_le b 0 with h2 | h2
    · exact Int.mul_nonpos_of_nonneg_of_nonpos h1 (Int.le_of_lt h2)
    · exact absurd (⟨fun h3 => absurd h3 (by omega), fun h3 => absurd h3 (by omega)⟩ : (a < 0 ↔ b < 0)) h

theorem mulI53_correct (a b : Leanto.Int53) : mulI53 a.val b.val = (a * b).val := by
  have ha := a.le
  have hb := b.le
  unfold Leanto.max53 at ha hb
  rw [Leanto.Int53.val_mul, ← sat53_eq_clamp]
  by_cases hs : (a.val < 0 ↔ b.val < 0)
  · have hp := sign_mul_nonneg_of_iff _ _ hs
    unfold mulI53 multiplyHigh shr63 jlong sat53 max53
    simp only [hs, ↓reduceIte]
    generalize a.val * b.val = p at hp ⊢
    repeat' split
    all_goals omega
  · have hp := sign_mul_nonpos_of_not_iff _ _ hs
    unfold mulI53 multiplyHigh shr63 jlong sat53 max53
    simp only [hs, ↓reduceIte]
    generalize a.val * b.val = p at hp ⊢
    repeat' split
    all_goals omega

/- source: runtime/java/leanto/rt/Rt.java
  public static long divI53(long a, long b) {
    return sat53(intDiv(BigInteger.valueOf(a), BigInteger.valueOf(b)).longValueExact());
  }
-/
/-- `divI53`: `sat53(intDiv(a, b))` (`BigInteger`, then `longValueExact`). -/
def divI53 (a b : Int) : Int := sat53 (intDiv a b)

theorem divI53_correct (a b : Leanto.Int53) : divI53 a.val b.val = (a / b).val := by
  unfold divI53
  rw [intDiv_correct, sat53_eq_clamp, Leanto.Int53.val_div]

/- source: runtime/java/leanto/rt/Rt.java
  public static long modI53(long a, long b) {
    return intMod(BigInteger.valueOf(a), BigInteger.valueOf(b)).longValueExact();
  }
-/
/-- `modI53`: `intMod(a, b)` (`BigInteger`, then `longValueExact`). -/
def modI53 (a b : Int) : Int := intMod a b

theorem modI53_correct (a b : Leanto.Int53) : modI53 a.val b.val = (a % b).val := by
  unfold modI53
  rw [intMod_correct, Leanto.Int53.val_mod, ← sat53_eq_clamp]
  have ha := a.le
  have hb := b.le
  unfold Leanto.max53 at ha hb
  unfold sat53 max53
  by_cases hz : b.val = 0
  · rw [hz, Int.emod_zero]
    repeat' split
    all_goals omega
  · have h1 := Int.emod_lt a.val hz
    have h2 := Int.emod_nonneg a.val hz
    repeat' split
    all_goals omega

/-! ## `IntN` (`sint8`..`sint64`) as Java `long`s

The printer wraps each signed result with `Rt.sintSignExtend(…, bits)` (Leanto/Backend/Java.lean:640).
Widths are the four literal ones `8, 16, 32, 64` (`hb`), so the wrap arithmetic is
literal and `omega` decides it. Division and remainder reuse `TS.sintDiv_correct`
and the BitVec facts of `TS.lean`: the Java and TS methods are the same arithmetic.
Not covered here: `sintShiftCount` and `sintPow` (see the report). -/

/- source: runtime/java/leanto/rt/Rt.java
  public static long sintSignExtend(long v, int bits) {
    return switch (bits) {
      case 8 -> (long) (byte) v;
      case 16 -> (long) (short) v;
      case 32 -> (long) (int) v;
      default -> v;
    };
  }
-/
/-- `sintSignExtend`: the low `bits` bits, sign-extended (JLS narrowing, J7). -/
def sintSignExtend (v : Int) (bits : Nat) : Int :=
  if bits = 8 then asIntN 8 v else if bits = 16 then asIntN 16 v else if bits = 32 then asIntN 32 v else v

theorem sintSignExtend_eq (bits : Nat) (hb : bits = 8 ∨ bits = 16 ∨ bits = 32 ∨ bits = 64)
    (v : Int) (hv : -9223372036854775808 ≤ v ∧ v < 9223372036854775808) :
    sintSignExtend v bits = asIntN bits v := by
  rcases hb with rfl | rfl | rfl | rfl
  · simp [sintSignExtend]
  · simp [sintSignExtend]
  · simp [sintSignExtend]
  · have e : (2 : Int) ^ (64 - 1) = 9223372036854775808 := by decide
    have hr : asIntN 64 v = v := asIntN_of_range 64 (by decide) v (by rw [e]; omega) (by rw [e]; omega)
    simp only [sintSignExtend, show (64 : Nat) ≠ 8 by decide, show (64 : Nat) ≠ 16 by decide,
      show (64 : Nat) ≠ 32 by decide, if_false]
    exact hr.symm

/-- `asIntN` does not see the `long` wrap: `2^64` is a multiple of every width. -/
theorem asIntN_jlong (bits : Nat) (hb : bits = 8 ∨ bits = 16 ∨ bits = 32 ∨ bits = 64) (z : Int) :
    asIntN bits (jlong z) = asIntN bits z := by
  unfold jlong
  rcases hb with rfl | rfl | rfl | rfl <;> unfold asIntN <;> simp only [Int.reducePow] <;>
    repeat' split <;> omega

/- source: runtime/java/leanto/rt/Rt.java
  public static long sintDiv(long a, long b, int bits) {
    if (b == 0) return 0;
    if (bits == 64 && a == Long.MIN_VALUE && b == -1) return Long.MIN_VALUE;
    return a / b;
  }
-/
/-- `sintDiv`: `Rt.sintDiv`, with the `MIN / -1` case of width 64 returning `MIN`. -/
def sintDivJ (a b : Int) (bits : Nat) : Int :=
  if b = 0 then 0
  else if bits = 64 ∧ a = -9223372036854775808 ∧ b = -1 then -9223372036854775808
  else a.tdiv b

/-- The quotient of two window operands fits a `long`. -/
theorem sintDivJ_mem (bits : Nat) (hb : bits = 8 ∨ bits = 16 ∨ bits = 32 ∨ bits = 64)
    (x y : Int) (hx1 : -(2 : Int) ^ (bits - 1) ≤ x) (hx2 : x < 2 ^ (bits - 1))
    (hy1 : -(2 : Int) ^ (bits - 1) ≤ y) (hy2 : y < 2 ^ (bits - 1)) :
    -9223372036854775808 ≤ sintDivJ x y bits ∧ sintDivJ x y bits < 9223372036854775808 := by
  unfold sintDivJ
  by_cases hy0 : y = 0
  · rw [if_pos hy0]; decide
  rw [if_neg hy0]
  by_cases hbig : bits = 64 ∧ x = -9223372036854775808 ∧ y = -1
  · rw [if_pos hbig]; decide
  rw [if_neg hbig]
  have hn := Int.natAbs_tdiv x y
  have hle := Int.natAbs_tdiv_le_natAbs x y
  rcases hb with rfl | rfl | rfl | rfl
  · have e : (2 : Int) ^ (8 - 1) = 128 := by decide
    rw [e] at hx1 hx2
    omega
  · have e : (2 : Int) ^ (16 - 1) = 32768 := by decide
    rw [e] at hx1 hx2
    omega
  · have e : (2 : Int) ^ (32 - 1) = 2147483648 := by decide
    rw [e] at hx1 hx2
    omega
  · -- width 64: the only operand past the window is MIN, whose quotient by 1 is MIN
    have e : (2 : Int) ^ (64 - 1) = 9223372036854775808 := by decide
    rw [e] at hx1 hx2 hy1 hy2
    by_cases hmin : x = -9223372036854775808
    · subst hmin
      by_cases h1 : y = 1
      · subst h1; decide
      · have hyn : 2 ≤ y.natAbs ∨ y = -1 := by omega
        rcases hyn with hyn | hyn
        · have hdiv := Nat.div_lt_self (show 0 < 9223372036854775808 by decide) (show 1 < y.natAbs by omega)
          have hq : (Int.tdiv (-9223372036854775808) y).natAbs < 9223372036854775808 := by
            rw [hn]
            have : (-9223372036854775808 : Int).natAbs = 9223372036854775808 := by decide
            rw [this]; exact hdiv
          omega
        · exact absurd hyn (fun h => hbig ⟨rfl, rfl, h⟩)
    · omega

theorem sintDivJ_wrap (bits : Nat) (hb : bits = 8 ∨ bits = 16 ∨ bits = 32 ∨ bits = 64)
    (x y : Int) (hx1 : -(2 : Int) ^ (bits - 1) ≤ x) (hx2 : x < 2 ^ (bits - 1))
    (hy1 : -(2 : Int) ^ (bits - 1) ≤ y) (hy2 : y < 2 ^ (bits - 1)) :
    sintSignExtend (sintDivJ x y bits) bits = asIntN bits (Correctness.Runtime.TS.sintDiv x y) := by
  rw [sintSignExtend_eq bits hb _ (sintDivJ_mem bits hb x y hx1 hx2 hy1 hy2)]
  unfold sintDivJ Correctness.Runtime.TS.sintDiv
  by_cases hy0 : y = 0
  · rw [if_pos hy0, if_pos hy0]
  rw [if_neg hy0, if_neg hy0]
  by_cases hbig : bits = 64 ∧ x = -9223372036854775808 ∧ y = -1
  · rw [if_pos hbig]
    obtain ⟨rfl, rfl, rfl⟩ := hbig
    decide
  · rw [if_neg hbig]

theorem sintDiv_correct (bits : Nat) (hb : bits = 8 ∨ bits = 16 ∨ bits = 32 ∨ bits = 64)
    (x y : Int) (hx1 : -(2 : Int) ^ (bits - 1) ≤ x) (hx2 : x < 2 ^ (bits - 1))
    (hy1 : -(2 : Int) ^ (bits - 1) ≤ y) (hy2 : y < 2 ^ (bits - 1)) :
    sintSignExtend (sintDivJ x y bits) bits = ((BitVec.ofInt bits x).sdiv (BitVec.ofInt bits y)).toInt := by
  have hw : 1 ≤ bits := by omega
  rw [sintDivJ_wrap bits hb x y hx1 hx2 hy1 hy2, Correctness.Runtime.TS.sintDiv_correct bits hw x y hx1 hx2 hy1 hy2]

/- source: runtime/java/leanto/rt/Rt.java
  public static long sintMod(long a, long b, int bits) {
    return b == 0 ? a : a % b;
  }
-/
/-- `sintMod`: `Rt.sintMod`, the dividend for a zero divisor. -/
def sintModJ (a b : Int) : Int := if b = 0 then a else a.tmod b

theorem sintMod_correct (bits : Nat) (hb : bits = 8 ∨ bits = 16 ∨ bits = 32 ∨ bits = 64)
    (x y : Int) (hx1 : -(2 : Int) ^ (bits - 1) ≤ x) (hx2 : x < 2 ^ (bits - 1))
    (hy1 : -(2 : Int) ^ (bits - 1) ≤ y) (hy2 : y < 2 ^ (bits - 1)) :
    sintSignExtend (sintModJ x y) bits = ((BitVec.ofInt bits x).srem (BitVec.ofInt bits y)).toInt := by
  have hw : 1 ≤ bits := by omega
  have hm : sintModJ x y = Correctness.Runtime.TS.sintMod x y := rfl
  have hw' := Correctness.Runtime.TS.sintMod_correct bits hw x y hx1 hx2 hy1 hy2
  have hmem : -(2 : Int) ^ (bits - 1) ≤ Correctness.Runtime.TS.sintMod x y ∧
      Correctness.Runtime.TS.sintMod x y < 2 ^ (bits - 1) :=
    Correctness.Runtime.TS.sintMod_mem bits hw x y hx1 hx2 hy1 hy2
  rw [hm, sintSignExtend_eq bits hb _ (by
    rcases hb with rfl | rfl | rfl | rfl <;> simp only [Int.reducePow, Nat.reduceSub] at hmem <;> omega)]
  exact hw'

/- source: runtime/java/leanto/rt/Rt.java
  public static long sintAbs(long a, int bits) {
    if (a < 0) return a == sintMin(bits) ? a : -a;
    return a;
  }
-/
/-- `sintAbs`: `Rt.sintAbs`, with `-min` left at `min`. -/
def sintAbsJ (a : Int) (bits : Nat) : Int :=
  if a < 0 then (if a = (if bits = 64 then -9223372036854775808 else -(2 ^ (bits - 1))) then a else -a)
  else a

theorem sintAbs_correct (bits : Nat) (hb : bits = 8 ∨ bits = 16 ∨ bits = 32 ∨ bits = 64)
    (x : Int) (hx1 : -(2 : Int) ^ (bits - 1) ≤ x) (hx2 : x < 2 ^ (bits - 1)) :
    sintSignExtend (sintAbsJ x bits) bits = ((BitVec.ofInt bits x).abs).toInt := by
  have hw : 1 ≤ bits := by omega
  have hA := Correctness.Runtime.TS.sintAbs_correct bits hw x hx1 hx2
  have hval : sintSignExtend (sintAbsJ x bits) bits = asIntN bits (Correctness.Runtime.TS.sintAbs x) := by
    rcases hb with rfl | rfl | rfl | rfl <;> simp only [sintSignExtend, sintAbsJ,
      Correctness.Runtime.TS.sintAbs, asIntN, Int.reducePow, Nat.reduceSub, show (8 : Nat) ≠ 16 by decide,
      show (8 : Nat) ≠ 32 by decide, show (8 : Nat) ≠ 64 by decide, show (16 : Nat) ≠ 8 by decide,
      show (16 : Nat) ≠ 32 by decide, show (16 : Nat) ≠ 64 by decide, show (32 : Nat) ≠ 8 by decide,
      show (32 : Nat) ≠ 16 by decide, show (32 : Nat) ≠ 64 by decide, show (64 : Nat) ≠ 8 by decide,
      show (64 : Nat) ≠ 16 by decide, show (64 : Nat) ≠ 32 by decide, if_true, if_false, ↓reduceIte] at hx1 hx2 ⊢ <;>
      repeat' split <;> omega
  rw [hval, hA]

/-- `jlong` lands in the `long` range. -/
theorem jlong_mem (z : Int) : -9223372036854775808 ≤ jlong z ∧ jlong z < 9223372036854775808 := by
  unfold jlong
  omega

/- source: runtime/java/leanto/rt/Rt.java
  public static long sintMul(long a, long b, int bits) {
    return sintSignExtend(a * b, bits);
  }
-/
/-- `sintMul`: the `long` product, sign-extended. -/
def sintMulJ (a b : Int) (bits : Nat) : Int := sintSignExtend (jlong (a * b)) bits

theorem sintMul_correct (bits : Nat) (hb : bits = 8 ∨ bits = 16 ∨ bits = 32 ∨ bits = 64)
    (x y : Int) (hx1 : -(2 : Int) ^ (bits - 1) ≤ x) (hx2 : x < 2 ^ (bits - 1))
    (hy1 : -(2 : Int) ^ (bits - 1) ≤ y) (hy2 : y < 2 ^ (bits - 1)) :
    sintMulJ x y bits = ((BitVec.ofInt bits x) * (BitVec.ofInt bits y)).toInt := by
  have hw : 1 ≤ bits := by omega
  unfold sintMulJ
  rw [sintSignExtend_eq bits hb _ (jlong_mem _), asIntN_jlong bits hb, BitVec.toInt_mul,
    toInt_ofInt_range bits hw x hx1 hx2, toInt_ofInt_range bits hw y hy1 hy2, bmod_eq_asIntN bits hw]

/- source: runtime/java/leanto/rt/Rt.java
  public static long sintMin(int bits) {
    return bits == 64 ? Long.MIN_VALUE : -(1L << (bits - 1));
  }
-/
/-- `sintMin`: the least value of the width. -/
def sintMinJ (bits : Nat) : Int := if bits = 64 then -9223372036854775808 else -(2 ^ (bits - 1))

theorem sintMin_eq (bits : Nat) (hb : bits = 8 ∨ bits = 16 ∨ bits = 32 ∨ bits = 64) :
    sintMinJ bits = -(2 : Int) ^ (bits - 1) := by
  rcases hb with rfl | rfl | rfl | rfl <;> decide

/- source: runtime/java/leanto/rt/Rt.java
  public static long sintToNat(long a, int bits) {
    return a < 0 ? 0 : a;
  }
-/
/-- `sintToNat`: negatives become 0. -/
def sintToNatJ (a : Int) (bits : Nat) : Int := if a < 0 then 0 else a

theorem sintToNat_correct (bits : Nat) (hb : bits = 8 ∨ bits = 16 ∨ bits = 32 ∨ bits = 64)
    (x : Int) (hx1 : -(2 : Int) ^ (bits - 1) ≤ x) (hx2 : x < 2 ^ (bits - 1)) :
    sintToNatJ x bits = (BitVec.ofInt bits x).toInt.toNat := by
  have hw : 1 ≤ bits := by omega
  exact Correctness.Runtime.TS.sintToNat_correct bits hw x hx1 hx2

/- source: runtime/java/leanto/rt/Rt.java
  public static long sintOfNat(BigInteger n, int bits) {
    return sintSignExtend(n.longValue(), bits);
  }
-/
/-- `sintOfNat`: the natural's low `bits` bits, sign-extended (`BigInteger.longValue`, J5). -/
def sintOfNatJ (n : Int) (bits : Nat) : Int := sintSignExtend (jlong n) bits

theorem sintOfNat_correct (bits : Nat) (hb : bits = 8 ∨ bits = 16 ∨ bits = 32 ∨ bits = 64) (n : Nat) :
    sintOfNatJ n bits = (BitVec.ofNat bits n).toInt := by
  have hw : 1 ≤ bits := by omega
  unfold sintOfNatJ
  rw [sintSignExtend_eq bits hb _ (jlong_mem _), asIntN_jlong bits hb, ← BitVec.ofInt_natCast,
    BitVec.toInt_ofInt, bmod_eq_asIntN bits hw]

/- source: runtime/java/leanto/rt/Rt.java
  public static long sintOfInt(BigInteger i, int bits) {
    return sintSignExtend(i.longValue(), bits);
  }
-/
/-- `sintOfInt`: the integer's low `bits` bits, sign-extended (`BigInteger.longValue`, J5). -/
def sintOfIntJ (i : Int) (bits : Nat) : Int := sintSignExtend (jlong i) bits

theorem sintOfInt_correct (bits : Nat) (hb : bits = 8 ∨ bits = 16 ∨ bits = 32 ∨ bits = 64) (i : Int) :
    sintOfIntJ i bits = (BitVec.ofInt bits i).toInt := by
  have hw : 1 ≤ bits := by omega
  unfold sintOfIntJ
  rw [sintSignExtend_eq bits hb _ (jlong_mem _), asIntN_jlong bits hb, BitVec.toInt_ofInt,
    bmod_eq_asIntN bits hw]

/-! ## Shift counts (`sintShiftCount`) -/

/- source: runtime/java/leanto/rt/Rt.java
  public static long sintShiftCount(long a, int bits) {
    long r = a % bits;
    return r < 0 ? r + bits : r;
  }
-/
/-- `sintShiftCount`: the count modulo the width, nonnegative. -/
def sintShiftCountJ (a : Int) (bits : Nat) : Int :=
  let b : Int := bits
  let r := a.tmod b
  if r < 0 then r + b else r

theorem sintShiftCount_eq (a : Int) (bits : Nat) (hb : 0 < bits) :
    sintShiftCountJ a bits = a % bits := by
  have hI := Correctness.Runtime.TS.intMod_correct a bits
  unfold Correctness.Runtime.TS.intMod at hI
  have hne : (bits : Int) ≠ 0 := by omega
  rw [if_neg hne] at hI
  have hm0 := Int.emod_nonneg a hne
  have hmL := Int.emod_lt a hne
  unfold sintShiftCountJ
  dsimp only at hI ⊢
  generalize a.tmod (bits : Int) = r at hI ⊢
  by_cases hr : 0 ≤ r
  · rw [if_pos hr] at hI
    have hnr : ¬ r < 0 := by omega
    rw [if_neg hnr, ← hI]
  · have hpos : (0 : Int) < bits := by omega
    rw [if_neg hr, if_pos hpos] at hI
    rw [if_pos (show r < 0 by omega), ← hI]

theorem sintShiftCount_correct (bits : Nat) (hb : bits = 8 ∨ bits = 16 ∨ bits = 32 ∨ bits = 64)
    (a : Int) (hx1 : -(2 : Int) ^ (bits - 1) ≤ a) (hx2 : a < 2 ^ (bits - 1)) :
    sintShiftCountJ a bits = ((BitVec.ofInt bits a).smod (BitVec.ofNat bits bits)).toInt := by
  have hw : 1 ≤ bits := by omega
  have hw8 : (BitVec.ofNat bits bits).toInt = (bits : Int) := by
    rcases hb with rfl | rfl | rfl | rfl <;> decide
  rw [sintShiftCount_eq a bits (by omega), BitVec.toInt_smod, toInt_ofInt_range bits hw a hx1 hx2, hw8,
    Int.fmod_eq_emod, if_pos (Or.inl (by omega)), Int.add_zero]

/-! ## `sintPow` (Java): the same loop with `sintMul` for each product

`sintMulJ` is the `long` product narrowed to `bits` (`sintSignExtend`), so the
loop's products equal the TS loop's `asIntN` products (`sintMulJ_eq`). -/

theorem sintMulJ_eq (bits : Nat) (hb : bits = 8 ∨ bits = 16 ∨ bits = 32 ∨ bits = 64) (x y : Int) :
    sintMulJ x y bits = asIntN bits (x * y) := by
  unfold sintMulJ
  rw [sintSignExtend_eq bits hb _ (jlong_mem _), asIntN_jlong bits hb]

/-- The loop of Java `sintPow`, with `sintMulJ` for each product. -/
def sintPowLoopJ (bits : Nat) (acc base : Int) (n : Nat) : Int :=
  if h : n = 0 then acc
  else
    sintPowLoopJ bits (if n % 2 = 1 then sintMulJ acc base bits else acc)
      (sintMulJ base base bits) (n / 2)
termination_by n
decreasing_by omega

theorem sintPowLoopJ_eq (bits : Nat) (hb : bits = 8 ∨ bits = 16 ∨ bits = 32 ∨ bits = 64) (n : Nat) :
    ∀ acc base : Int, sintPowLoopJ bits acc base n = Correctness.Runtime.TS.sintPowLoop bits acc base n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro acc base
    by_cases h0 : n = 0
    · subst h0
      rw [sintPowLoopJ, dif_pos rfl, Correctness.Runtime.TS.sintPowLoop_zero]
    · rw [sintPowLoopJ, dif_neg h0, Correctness.Runtime.TS.sintPowLoop_ne bits acc base n h0]
      simp only [sintMulJ_eq bits hb]
      exact ih (n / 2) (by omega) _ _

/- source: runtime/java/leanto/rt/Rt.java
  public static long sintPow(long a, BigInteger n, int bits) {
    long acc = 1, base = a;
    BigInteger e = n;
    while (e.signum() != 0) {
      if (e.testBit(0)) acc = sintMul(acc, base, bits);
      base = sintMul(base, base, bits);
      e = e.shiftRight(1);
    }
    return acc;
  }
-/
/-- `IntN.pow` (Java): `sintPow(long a, BigInteger n, int bits)`. -/
def sintPowJ (a : Int) (n : Nat) (bits : Nat) : Int := sintPowLoopJ bits 1 a n

theorem sintPow_correct (bits : Nat) (hb : bits = 8 ∨ bits = 16 ∨ bits = 32 ∨ bits = 64)
    (a : Int) (n : Nat) :
    sintPowJ a n bits = (BitVec.ofInt bits a ^ n).toInt := by
  unfold sintPowJ
  rw [sintPowLoopJ_eq bits hb n 1 a]
  exact Correctness.Runtime.TS.sintPow_correct bits hb a n

end Correctness.Runtime.Java
