import Correctness.EndToEnd.JavaFloat

/-!
# Java's `double` to `Int8`..`Int64` (link 4)

`float_to_int8` .. `float_to_int64` print `Rt.floatToInt8(x)` .. `Rt.floatToInt64(x)`, which are
`Rt.floatToInt(x, bits)`: NaN to `0`, then a comparison against `±2^(bits-1)` and the cast
`(long) x`. Lean's `Float.toInt64` is `Float.Model`'s: `Int64.ofIntClamp` of the value rounded
toward zero (`UnpackedFloat.roundToInt`). Both are stated on the value of the IEEE decoding,
`Float.Model.unpack`; `roundToInt_eq` proves Lean's rounding is `a / P` on that value's fraction.
Part of Correctness/EndToEnd/JavaPrims.lean's table.
-/

namespace Correctness.EndToEnd

open Leanto.IR Leanto.IR.Eval Correctness.Eval
open Float.Model Float.Model.UnpackedFloat

/-- The value `m · 2^e` of a finite double as a fraction `a / P`, `P` a power of two. -/
def jFrac (m : Nat) (e : Int) : Nat × Nat :=
  if 0 ≤ e then (m * 2 ^ e.toNat, 1) else (m, 2 ^ (-e).toNat)

-- model: a Java `double` is the IEEE 754 binary64 value its bits encode (JLS §4.2.3): a NaN,
-- `±∞`, `±0`, or `±m · 2^e`, which is `Float.Model.unpack` of the same bits.
-- model: `Double.isNaN(v)` is true exactly when `v` is a NaN (its Javadoc).
def jIsNaN (x : Float) : Bool :=
  match x.toModel.unpack with
  | .notANumber => true
  | _ => false

-- model: `x >= d` and `x < d` on `double` compare values (JLS §15.20.1): false when either is a
-- NaN, `+∞` above every finite value and `-∞` below. Here `d` is a double whose value is the
-- integer `n`: `(double) Long.MAX_VALUE` is `2^63` and `(double) Long.MIN_VALUE` is `-2^63`
-- (JLS §5.1.2: the nearest double, `2^63 - 1` rounding to `2^63`); in `x >= hi` the `long`
-- `hi = 2^k` is promoted to the double `2^k` exactly (JLS §5.6.2), and `-(double) hi` is `-2^k`.
def jDGeI (x : Float) (n : Int) : Bool :=
  match x.toModel.unpack with
  | .notANumber => false
  | .infinity .positive => true
  | .infinity .negative => false
  | .zero _ => decide (0 ≥ n)
  | .finite s m e _ => decide (s.apply (jFrac m e).1 ≥ n * (jFrac m e).2)

def jDLtI (x : Float) (n : Int) : Bool :=
  match x.toModel.unpack with
  | .notANumber => false
  | .infinity .positive => false
  | .infinity .negative => true
  | .zero _ => decide (0 < n)
  | .finite s m e _ => decide (s.apply (jFrac m e).1 < n * (jFrac m e).2)

-- model: `(long) x` (JLS §5.1.3): a NaN is `0`; otherwise `x` rounded toward zero, if a `long`
-- holds it, and else `Long.MIN_VALUE` or `Long.MAX_VALUE` by sign (the infinities included).
def jLongCast (x : Float) : Int :=
  match x.toModel.unpack with
  | .notANumber => 0
  | .infinity .positive => 9223372036854775807
  | .infinity .negative => -9223372036854775808
  | .zero _ => 0
  | .finite s m e _ =>
    max (-9223372036854775808) (min 9223372036854775807 (s.apply (((jFrac m e).1 / (jFrac m e).2 : Nat) : Int)))

-- model: `1L << k` is `2^k` for `k < 63` (JLS §15.19), and `hi - 1`, `-hi` do not overflow there.
/- source: runtime/java/leanto/rt/Rt.java
  public static long floatToInt(double x, int bits) {
    if (Double.isNaN(x)) return 0;
    if (bits == 64) {
      // `Long.MAX` `(long)` casts beyond it are undefined; the representable
      // double nearest above `Long.MAX` is exactly `2^63`
      if (x >= (double) Long.MAX_VALUE) return Long.MAX_VALUE;
      if (x < (double) Long.MIN_VALUE) return Long.MIN_VALUE;
      return (long) x;
    }
    long hi = 1L << (bits - 1);
    if (x >= hi) return hi - 1;
    if (x < -(double) hi) return -hi;
    return (long) x;
  }
-/
def jFloatToInt (x : Float) (bits : Nat) : Int :=
  if jIsNaN x then 0
  else if bits = 64 then
    if jDGeI x 9223372036854775808 then 9223372036854775807
    else if jDLtI x (-9223372036854775808) then -9223372036854775808
    else jLongCast x
  else
    if jDGeI x (2 ^ (bits - 1)) then 2 ^ (bits - 1) - 1
    else if jDLtI x (-2 ^ (bits - 1)) then -2 ^ (bits - 1)
    else jLongCast x

/- source: runtime/java/leanto/rt/Rt.java
  public static long floatToInt8(double x) {
    return floatToInt(x, 8);
  }
-/
/- source: runtime/java/leanto/rt/Rt.java
  public static long floatToInt16(double x) {
    return floatToInt(x, 16);
  }
-/
/- source: runtime/java/leanto/rt/Rt.java
  public static long floatToInt32(double x) {
    return floatToInt(x, 32);
  }
-/
/- source: runtime/java/leanto/rt/Rt.java
  public static long floatToInt64(double x) {
    return floatToInt(x, 64);
  }
-/

/-- The statement: the `long` Java returns is the `IntN` Lean's conversion gives. -/
def JFToInt (op : FloatPrim) (bits : Nat) : Prop :=
  ∀ (x : Float) (v : Val), Ran (.float op) [.float x] v → v = .sint bits (jFloatToInt x bits)

/-! ### Lean's rounding toward zero -/

theorem shr_mantissa (em : ExtendedMantissa) : ∀ n : Nat,
    (n.repeat ExtendedMantissa.shiftRightOne em).mantissa = em.mantissa / 2 ^ n
  | 0 => by simp [Nat.repeat]
  | n + 1 => by
    rw [Nat.repeat, ExtendedMantissa.shiftRightOne, shr_mantissa em n, Nat.div_div_eq_div_mul,
      Nat.pow_succ]

theorem roundToInt_eq (s : Sign) (m : Nat) (e : Int) :
    roundToInt s m e = s.apply (((jFrac m e).1 / (jFrac m e).2 : Nat) : Int) := by
  unfold roundToInt decreaseExponent shiftToExponent jFrac
  simp only [ExtendedMantissa.ofMantissaAndAccuracy]
  show s.apply ((((0 - (e - ((e - 0).toNat : Int))).toNat).repeat ExtendedMantissa.shiftRightOne
    ⟨m <<< (e - 0).toNat, false, false⟩).mantissa : Nat) = _
  rw [shr_mantissa]
  simp only [Nat.shiftLeft_eq]
  by_cases he : 0 ≤ e
  · simp only [he, ↓reduceIte]
    rw [show (0 - (e - ((e - 0).toNat : Int))).toNat = 0 by omega, show (e - 0).toNat = e.toNat by omega]
  · simp only [he, ↓reduceIte]
    rw [show (0 - (e - ((e - 0).toNat : Int))).toNat = (-e).toNat by omega, show (e - 0).toNat = 0 by omega]
    simp

theorem frac_pos (m : Nat) (e : Int) : 0 < (jFrac m e).2 := by
  unfold jFrac; split
  · exact Nat.one_pos
  · exact Nat.pow_pos (by decide)

/-! ### The comparisons and the clamp agree -/

theorem branches_pos (A X q k : Int) (hX : 0 < X) (hk : 0 < k) (hk64 : k ≤ 9223372036854775808)
    (hA : 0 ≤ A) (hq : 0 ≤ q) (h1 : X ≤ A → k ≤ q) (h2 : A < X → q < k) :
    (if decide (A ≥ X) = true then k - 1
     else if decide (A < -X) = true then -k
     else max (-9223372036854775808) (min 9223372036854775807 q)) = max (-k) (min (k - 1) q) := by
  by_cases c1 : A ≥ X
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (decide_eq_true c1))]; have := h1 c1; omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simpa using c1))]
    have := h2 (by omega)
    by_cases c2 : A < -X
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (decide_eq_true c2))]; omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simpa using c2))]; omega

theorem branches_neg (A X q k : Int) (hX : 0 < X) (hk : 0 < k) (hk64 : k ≤ 9223372036854775808)
    (hA : 0 ≤ A) (hq : 0 ≤ q) (h1 : X ≤ A → k ≤ q) (h3 : A ≤ X → q ≤ k) :
    (if decide (-A ≥ X) = true then k - 1
     else if decide (-A < -X) = true then -k
     else max (-9223372036854775808) (min 9223372036854775807 (-q))) = max (-k) (min (k - 1) (-q)) := by
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp only [decide_eq_true_eq]; omega))]
  by_cases c2 : -A < -X
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (decide_eq_true c2))]; have := h1 (by omega); omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simpa using c2))]; have := h3 (by omega); omega

/-- `Rt.floatToInt`'s branches on a finite value `±a / P` are the clamp of its truncation to
`[-k, k - 1]`, for `0 < k ≤ 2^63`. -/
theorem branches (s : Sign) (a P k : Nat) (hP : 0 < P) (hk : 0 < k) (hk64 : k ≤ 9223372036854775808) :
    (if decide (s.apply a ≥ (k : Int) * P) = true then (k : Int) - 1
     else if decide (s.apply a < -(k : Int) * P) = true then -(k : Int)
     else max (-9223372036854775808) (min 9223372036854775807 (s.apply (a / P : Nat)))) =
    max (-(k : Int)) (min ((k : Int) - 1) (s.apply (a / P : Nat))) := by
  have h1 : k * P ≤ a → k ≤ a / P := (Nat.le_div_iff_mul_le hP).mpr
  have h2 : a < k * P → a / P < k := (Nat.div_lt_iff_lt_mul hP).mpr
  have h3 : a ≤ k * P → a / P ≤ k := fun h => Nat.div_le_of_le_mul (by rwa [Nat.mul_comm])
  have hkP : 0 < k * P := Nat.mul_pos hk hP
  have e1 : (k : Int) * (P : Int) = ((k * P : Nat) : Int) := by push_cast; rfl
  rw [Int.neg_mul, e1]
  generalize k * P = X at *
  generalize a / P = q at *
  cases s <;> simp only [Sign.apply]
  · exact branches_neg _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun h => by have := h1 (by omega); omega) (fun h => by have := h3 (by omega); omega)
  · exact branches_pos _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun h => by have := h1 (by omega); omega) (fun h => by have := h2 (by omega); omega)

/-! ### Lean's conversions -/

theorem toInt_link (x : Float) (k : Nat) (hk : 0 < k) (hk64 : k ≤ 9223372036854775808) (lo hi : Int)
    (hlo : lo = -(k : Int)) (hhi : hi = (k : Int) - 1) :
    max lo (min hi (toInt lo hi x.toModel.unpack)) =
      (if jIsNaN x then 0 else if jDGeI x k then (k : Int) - 1
       else if jDLtI x (-(k : Int)) then -(k : Int) else jLongCast x) := by
  unfold jIsNaN jDGeI jDLtI jLongCast
  generalize x.toModel.unpack = u
  subst hlo hhi
  cases u with
  | notANumber => simp only [toInt, ↓reduceIte]; omega
  | infinity sg =>
    cases sg
    · simp only [toInt, Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [toInt, Bool.false_eq_true, ↓reduceIte]; omega
  | zero sg =>
    simp only [toInt, Bool.false_eq_true, ↓reduceIte]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp only [decide_eq_true_eq]; omega)),
      ite_eq_right_of_eq_false _ _ (eq_false (by simp only [decide_eq_true_eq]; omega))]
    omega
  | finite sg m e hm =>
    simp only [toInt, Bool.false_eq_true, ↓reduceIte]
    rw [roundToInt_eq, branches sg _ _ k (frac_pos m e) hk hk64]

theorem clamp8 (i : Int) : (Int8.ofIntClamp i).toInt = max (-128) (min 127 i) := by
  unfold Int8.ofIntClamp
  have e1 : Int8.minValue.toInt = -128 := by decide
  have e2 : Int8.maxValue.toInt = 127 := by decide
  by_cases h1 : Int8.minValue.toInt ≤ i
  · by_cases h2 : i ≤ Int8.maxValue.toInt
    · simp only [h1, h2, ↓reduceDIte, Int8.toInt_ofIntLE]; omega
    · simp only [h1, h2, ↓reduceDIte]; omega
  · simp only [h1, ↓reduceDIte]; omega

theorem lean_toInt8 (x : Float) : (Float.toInt8 x).toInt = jFloatToInt x 8 := by
  unfold Float.toInt8 Float.Model.toInt8 UnpackedFloat.toInt8
  rw [clamp8, show Int8.minValue.toInt = -128 by decide, show Int8.maxValue.toInt = 127 by decide,
    toInt_link x 128 (by decide) (by decide) _ _ (by decide) (by decide)]
  simp only [jFloatToInt]; rfl

theorem clamp16 (i : Int) : (Int16.ofIntClamp i).toInt = max (-32768) (min 32767 i) := by
  unfold Int16.ofIntClamp
  have e1 : Int16.minValue.toInt = -32768 := by decide
  have e2 : Int16.maxValue.toInt = 32767 := by decide
  by_cases h1 : Int16.minValue.toInt ≤ i
  · by_cases h2 : i ≤ Int16.maxValue.toInt
    · simp only [h1, h2, ↓reduceDIte, Int16.toInt_ofIntLE]; omega
    · simp only [h1, h2, ↓reduceDIte]; omega
  · simp only [h1, ↓reduceDIte]; omega

theorem lean_toInt16 (x : Float) : (Float.toInt16 x).toInt = jFloatToInt x 16 := by
  unfold Float.toInt16 Float.Model.toInt16 UnpackedFloat.toInt16
  rw [clamp16, show Int16.minValue.toInt = -32768 by decide, show Int16.maxValue.toInt = 32767 by decide,
    toInt_link x 32768 (by decide) (by decide) _ _ (by decide) (by decide)]
  simp only [jFloatToInt]; rfl

theorem clamp32 (i : Int) : (Int32.ofIntClamp i).toInt = max (-2147483648) (min 2147483647 i) := by
  unfold Int32.ofIntClamp
  have e1 : Int32.minValue.toInt = -2147483648 := by decide
  have e2 : Int32.maxValue.toInt = 2147483647 := by decide
  by_cases h1 : Int32.minValue.toInt ≤ i
  · by_cases h2 : i ≤ Int32.maxValue.toInt
    · simp only [h1, h2, ↓reduceDIte, Int32.toInt_ofIntLE]; omega
    · simp only [h1, h2, ↓reduceDIte]; omega
  · simp only [h1, ↓reduceDIte]; omega

theorem lean_toInt32 (x : Float) : (Float.toInt32 x).toInt = jFloatToInt x 32 := by
  unfold Float.toInt32 Float.Model.toInt32 UnpackedFloat.toInt32
  rw [clamp32, show Int32.minValue.toInt = -2147483648 by decide, show Int32.maxValue.toInt = 2147483647 by decide,
    toInt_link x 2147483648 (by decide) (by decide) _ _ (by decide) (by decide)]
  simp only [jFloatToInt]; rfl

theorem clamp64 (i : Int) : (Int64.ofIntClamp i).toInt = max (-9223372036854775808) (min 9223372036854775807 i) := by
  unfold Int64.ofIntClamp
  have e1 : Int64.minValue.toInt = -9223372036854775808 := by decide
  have e2 : Int64.maxValue.toInt = 9223372036854775807 := by decide
  by_cases h1 : Int64.minValue.toInt ≤ i
  · by_cases h2 : i ≤ Int64.maxValue.toInt
    · simp only [h1, h2, ↓reduceDIte, Int64.toInt_ofIntLE]; omega
    · simp only [h1, h2, ↓reduceDIte]; omega
  · simp only [h1, ↓reduceDIte]; omega

theorem lean_toInt64 (x : Float) : (Float.toInt64 x).toInt = jFloatToInt x 64 := by
  unfold Float.toInt64 Float.Model.toInt64 UnpackedFloat.toInt64
  rw [clamp64, show Int64.minValue.toInt = -9223372036854775808 by decide, show Int64.maxValue.toInt = 9223372036854775807 by decide,
    toInt_link x 9223372036854775808 (by decide) (by decide) _ _ (by decide) (by decide)]
  simp only [jFloatToInt]; rfl

/-! ### The links -/

theorem jlink_float_to_int8 : JFToInt .to_int8 8 := by
  intro x v h
  rw [jfloat_out (fun _ _ _ => rfl) h, lean_toInt8]

theorem jlink_float_to_int16 : JFToInt .to_int16 16 := by
  intro x v h
  rw [jfloat_out (fun _ _ _ => rfl) h, lean_toInt16]

theorem jlink_float_to_int32 : JFToInt .to_int32 32 := by
  intro x v h
  rw [jfloat_out (fun _ _ _ => rfl) h, lean_toInt32]

theorem jlink_float_to_int64 : JFToInt .to_int64 64 := by
  intro x v h
  rw [jfloat_out (fun _ _ _ => rfl) h, lean_toInt64]

end Correctness.EndToEnd
