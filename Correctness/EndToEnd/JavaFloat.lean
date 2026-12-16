import Correctness.EndToEnd.JavaModels
import Correctness.EndToEnd.JavaSIntConv

/-!
# Java's `double` primitives (link 4)

`Float` is a `double`. The arithmetic and the `Math.*` functions are `Rt`'s, each a NaN result
replaced by `Double.NaN` (the one NaN Lean's `Float` makes); `==`, `<`, `<=` and
`Double.isNaN`/`isInfinite`/`isFinite` are printed bare; `(double) a` widens an `IntN`.
As in Go's (Correctness/EndToEnd/GoPrims.lean), a result is stated up to `FDen`: the value,
or a NaN for a NaN, under the hypothesis that the canonical bits are a NaN (`Float.ofBits` is
opaque to the kernel). Part of Correctness/EndToEnd/JavaPrims.lean's table.
-/

namespace Correctness.EndToEnd

open Leanto.IR Leanto.IR.Eval Correctness.Eval
open Correctness.Runtime.HostJava (jlong)

-- model: a Java `double` is a Lean `Float`: both are IEEE 754 binary64 (JLS §4.2.3).
-- model: `Double.NaN` is `Double.longBitsToDouble(0x7ff8000000000000L)` (its Javadoc), as
-- `Float.ofBits 0x7ff8000000000000`; `Double.isNaN`, `Double.isInfinite`, `Double.isFinite` report
-- a NaN, an infinity, neither (their Javadoc), as `Float.isNaN`, `Float.isInf`, `Float.isFinite`.
def jCanonNaN : Float := Float.ofBits 0x7ff8000000000000

/- source: runtime/java/leanto/rt/Rt.java
  private static double canonNaN(double r) {
    return Double.isNaN(r) ? Double.NaN : r;
  }
-/
def jFloatCanon (r : Float) : Float := if r.isNaN then jCanonNaN else r

-- model: `a + b`, `a - b`, `a * b`, `a / b` and `-x` on `double` are the IEEE 754 operations,
-- round to nearest (JLS §15.18.2, §15.17.1, §15.17.2, §15.15.4), the operations Lean's `Float`
-- instances compute; `Math.abs`, `Math.sqrt`, `Math.floor`, `Math.ceil` are the exact IEEE
-- results (`Math.sqrt`: "the correctly rounded positive square root"; their Javadoc), as
-- `Float.abs`, `Float.sqrt`, `Float.floor`, `Float.ceil`.
/- source: runtime/java/leanto/rt/Rt.java
  public static double floatAdd(double a, double b) {
    return canonNaN(a + b);
  }
-/
def jFloatAdd (a b : Float) : Float := jFloatCanon (a + b)
/- source: runtime/java/leanto/rt/Rt.java
  public static double floatSub(double a, double b) {
    return canonNaN(a - b);
  }
-/
def jFloatSub (a b : Float) : Float := jFloatCanon (a - b)
/- source: runtime/java/leanto/rt/Rt.java
  public static double floatMul(double a, double b) {
    return canonNaN(a * b);
  }
-/
def jFloatMul (a b : Float) : Float := jFloatCanon (a * b)
/- source: runtime/java/leanto/rt/Rt.java
  public static double floatDiv(double a, double b) {
    return canonNaN(a / b);
  }
-/
def jFloatDiv (a b : Float) : Float := jFloatCanon (a / b)
/- source: runtime/java/leanto/rt/Rt.java
  public static double floatNeg(double x) {
    return Double.isNaN(x) ? Double.NaN : -x;
  }
-/
def jFloatNeg (x : Float) : Float := if x.isNaN then jCanonNaN else Float.neg x
/- source: runtime/java/leanto/rt/Rt.java
  public static double floatFloor(double x) {
    return canonNaN(Math.floor(x));
  }
-/
def jFloatFloor (x : Float) : Float := jFloatCanon (Float.floor x)
/- source: runtime/java/leanto/rt/Rt.java
  public static double floatCeil(double x) {
    return canonNaN(Math.ceil(x));
  }
-/
def jFloatCeil (x : Float) : Float := jFloatCanon (Float.ceil x)
/- source: runtime/java/leanto/rt/Rt.java
  public static double floatAbs(double x) {
    return canonNaN(Math.abs(x));
  }
-/
def jFloatAbs (x : Float) : Float := jFloatCanon (Float.abs x)
/- source: runtime/java/leanto/rt/Rt.java
  public static double floatSqrt(double x) {
    return canonNaN(Math.sqrt(x));
  }
-/
def jFloatSqrt (x : Float) : Float := jFloatCanon (Float.sqrt x)

-- model: `Double.doubleToRawLongBits(x)` is the IEEE 754 bit pattern of `x`, NaN payload kept (its
-- Javadoc), as a `long`: `jlong` of `Float.toBits`; `Double.longBitsToDouble(b)` is the double
-- whose bits are `b`'s 64-bit two's-complement pattern (its Javadoc; JLS §4.2), as `Float.ofBits`.
/- source: runtime/java/leanto/rt/Rt.java
  public static long floatToBits(double x) {
    return Double.doubleToRawLongBits(x);
  }
-/
def jFloatToBits (x : Float) : Int := jlong (x.toBits.toNat : Int)
/- source: runtime/java/leanto/rt/Rt.java
  public static double floatOfBits(long bits) {
    double x = Double.longBitsToDouble(bits);
    return Double.isNaN(x) ? CANON_NAN : x;
  }
-/
/- source: runtime/java/leanto/rt/Rt.java
  public static final double CANON_NAN = Double.longBitsToDouble(0x7ff8000000000000L);
-/
def jFloatOfBits (b : Int) : Float := jFloatCanon (Float.ofBits (UInt64.ofNat (jPattern b)))

-- model: the conversion of a `long` value to `double` (JLS §5.1.2: "using IEEE 754
-- round-to-nearest mode") and `BigInteger.doubleValue()` (its Javadoc: as the narrowing of
-- `double`, round to nearest) give the nearest double, ties to even, as Lean's `UIntN.toFloat`
-- on an `n < 2 ^ N` and `IntN.toFloat` (C's conversion to `double`).
def jUToFloat : Nat → Nat → Float
  | 8, n => (UInt8.ofNat n).toFloat
  | 16, n => (UInt16.ofNat n).toFloat
  | 32, n => (UInt32.ofNat n).toFloat
  | _, n => (UInt64.ofNat n).toFloat
def jSToFloat : Nat → Int → Float
  | 8, i => (Int8.ofInt i).toFloat
  | 16, i => (Int16.ofInt i).toFloat
  | 32, i => (Int32.ofInt i).toFloat
  | _, i => (Int64.ofInt i).toFloat

/- source: runtime/java/leanto/rt/Rt.java
  public static double floatFromUint8(long n) {
    return n & 0xFFL;
  }
-/
def jFloatFromUint8 (n : Int) : Float := jUToFloat 8 (jPattern n % 256)
/- source: runtime/java/leanto/rt/Rt.java
  public static double floatFromUint16(long n) {
    return n & 0xFFFFL;
  }
-/
def jFloatFromUint16 (n : Int) : Float := jUToFloat 16 (jPattern n % 65536)
/- source: runtime/java/leanto/rt/Rt.java
  public static double floatFromUint32(long n) {
    return n & 0xFFFFFFFFL;
  }
-/
def jFloatFromUint32 (n : Int) : Float := jUToFloat 32 (jPattern n % 4294967296)
/- source: runtime/java/leanto/rt/Rt.java
  public static double floatFromUint64(long n) {
    return new BigInteger(Long.toUnsignedString(n)).doubleValue();
  }
-/
def jFloatFromUint64 (n : Int) : Float := jUToFloat 64 (jPattern n)

/-! ### The statements -/

/-- A value up to the NaN's identity: the same `Float`, or both NaNs. -/
def JFDen (x y : Float) : Prop := x = y ∨ (x.isNaN = true ∧ y.isNaN = true)

def JFBin (op : FloatPrim) (f : Float → Float → Float) : Prop :=
  jCanonNaN.isNaN = true → ∀ (a b : Float) (v : Val), Ran (.float op) [.float a, .float b] v →
    ∃ r, v = .float r ∧ JFDen (f a b) r

def JFUn (op : FloatPrim) (f : Float → Float) : Prop :=
  jCanonNaN.isNaN = true → ∀ (a : Float) (v : Val), Ran (.float op) [.float a] v →
    ∃ r, v = .float r ∧ JFDen (f a) r

/-- `a == b`, `a < b`, `a <= b` on `double`s. -/
def JFRel (op : FloatPrim) (f : Float → Float → Bool) : Prop :=
  ∀ (a b : Float) (v : Val), Ran (.float op) [.float a, .float b] v → v = .bool (f a b)

def JFPred (op : FloatPrim) (f : Float → Bool) : Prop :=
  ∀ (a : Float) (v : Val), Ran (.float op) [.float a] v → v = .bool (f a)

/-- `Rt.floatToBits(a)`: the `long` of the `UInt64` the IR returns. -/
def JFToBits : Prop :=
  ∀ (a : Float) (v : Val), Ran (.float .to_bits) [.float a] v →
    ∃ r, v = .uint 64 r ∧ jlong (r : Int) = jFloatToBits a

/-- `Rt.floatOfBits(n)`, on the `long` holding the `UInt64` `n`. -/
def JFOfBits : Prop :=
  jCanonNaN.isNaN = true → ∀ (n : Nat), n < 2 ^ 64 → ∀ (v : Val),
    Ran (.float .of_bits) [.uint 64 n] v → ∃ r, v = .float r ∧ JFDen (jFloatOfBits (jlong n)) r

/-- `Rt.floatFromUintN(n)`, on the `long` holding the `UIntN` `n`. -/
def JFFromU (w : Nat) (op : FloatPrim) (f : Int → Float) : Prop :=
  ∀ (n : Nat), n < 2 ^ w → ∀ (v : Val), Ran (.float op) [.uint w n] v → v = .float (f (jlong n))

/-- `(double) a` of an `IntN` `a`. -/
def JFFromS (w : Nat) (op : FloatPrim) : Prop :=
  ∀ (a : Int), JSRange w a → ∀ (v : Val), Ran (.float op) [.sint w a] v → v = .float (jSToFloat w a)

/-! ### The proofs -/

theorem jfden_canon {r : Float} (hn : jCanonNaN.isNaN = true) : JFDen (jFloatCanon r) r := by
  unfold jFloatCanon
  by_cases h : r.isNaN = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]; exact Or.inr ⟨hn, h⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]; exact Or.inl rfl

theorem jfloat_out {op : Prim} {args : List Val} {v w : Val}
    (hr : ∀ ap p s, runM (evalPrimArms ap op args) p s = .ok (w, s))
    (h : Ran op args v) : v = w := by
  obtain ⟨ap, p, s, s', h⟩ := h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [hr] at h
  exact (Prod.mk.inj (Except.ok.inj h)).1.symm

theorem jlink_float_add : JFBin .add jFloatAdd := fun hn _ _ _ h =>
  ⟨_, jfloat_out (fun _ _ _ => rfl) h, jfden_canon hn⟩
theorem jlink_float_sub : JFBin .sub jFloatSub := fun hn _ _ _ h =>
  ⟨_, jfloat_out (fun _ _ _ => rfl) h, jfden_canon hn⟩
theorem jlink_float_mul : JFBin .mul jFloatMul := fun hn _ _ _ h =>
  ⟨_, jfloat_out (fun _ _ _ => rfl) h, jfden_canon hn⟩
theorem jlink_float_div : JFBin .div jFloatDiv := fun hn _ _ _ h =>
  ⟨_, jfloat_out (fun _ _ _ => rfl) h, jfden_canon hn⟩
theorem jlink_float_floor : JFUn .floor jFloatFloor := fun hn _ _ h =>
  ⟨_, jfloat_out (fun _ _ _ => rfl) h, jfden_canon hn⟩
theorem jlink_float_ceil : JFUn .ceil jFloatCeil := fun hn _ _ h =>
  ⟨_, jfloat_out (fun _ _ _ => rfl) h, jfden_canon hn⟩
theorem jlink_float_abs : JFUn .abs jFloatAbs := fun hn _ _ h =>
  ⟨_, jfloat_out (fun _ _ _ => rfl) h, jfden_canon hn⟩
theorem jlink_float_sqrt : JFUn .sqrt jFloatSqrt := fun hn _ _ h =>
  ⟨_, jfloat_out (fun _ _ _ => rfl) h, jfden_canon hn⟩

/-- `-x` keeps a NaN a NaN (IEEE 754 §5.5.1 flips only the sign bit): the link's hypothesis,
as Go's. -/
theorem jlink_float_neg (hneg : ∀ x : Float, x.isNaN = true → (Float.neg x).isNaN = true) :
    JFUn .neg jFloatNeg := by
  intro hn a v h
  refine ⟨_, jfloat_out (fun _ _ _ => rfl) h, ?_⟩
  unfold jFloatNeg
  by_cases hx : a.isNaN = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hx)]; exact Or.inr ⟨hn, hneg a hx⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hx)]; exact Or.inl rfl

-- model: `==`, `<`, `<=` on `double` are the IEEE comparisons (JLS §15.21.1, §15.20.1: a NaN is
-- unequal and unordered, `-0.0 == 0.0`), as `Float.beq`, `<`, `≤`; `(double) x` of a boxed
-- `Double` unboxes it (JLS §5.1.8), the same value.
def jDEq (a b : Float) : Bool := Float.beq a b
def jDLt (a b : Float) : Bool := decide (a < b)
def jDLe (a b : Float) : Bool := decide (a ≤ b)

theorem jlink_float_eq : JFRel .eq jDEq := fun _ _ _ h => jfloat_out (fun _ _ _ => rfl) h
theorem jlink_float_lt : JFRel .lt jDLt := fun _ _ _ h => jfloat_out (fun _ _ _ => rfl) h
theorem jlink_float_le : JFRel .le jDLe := fun _ _ _ h => jfloat_out (fun _ _ _ => rfl) h
theorem jlink_float_is_nan : JFPred .is_nan Float.isNaN := fun _ _ h => jfloat_out (fun _ _ _ => rfl) h
theorem jlink_float_is_inf : JFPred .is_inf Float.isInf := fun _ _ h => jfloat_out (fun _ _ _ => rfl) h
theorem jlink_float_is_finite : JFPred .is_finite Float.isFinite := fun _ _ h =>
  jfloat_out (fun _ _ _ => rfl) h

theorem jlink_float_to_bits : JFToBits := fun _ _ h => ⟨_, jfloat_out (fun _ _ _ => rfl) h, rfl⟩

theorem jlink_float_of_bits : JFOfBits := by
  intro hn n hn64 v h
  refine ⟨_, jfloat_out (fun _ _ _ => rfl) h, ?_⟩
  unfold jFloatOfBits
  rw [jPattern_jlong (by have : n < 18446744073709551616 := hn64; omega)]
  exact jfden_canon hn

theorem jlink_float_from_uint8 : JFFromU 8 .from_uint8 jFloatFromUint8 := by
  intro n hn v h
  rw [jfloat_out (fun _ _ _ => rfl) h]
  unfold jFloatFromUint8
  rw [jPattern_jlong (by have : n < 256 := hn; omega), Nat.mod_eq_of_lt hn]
  rfl
theorem jlink_float_from_uint16 : JFFromU 16 .from_uint16 jFloatFromUint16 := by
  intro n hn v h
  rw [jfloat_out (fun _ _ _ => rfl) h]
  unfold jFloatFromUint16
  rw [jPattern_jlong (by have : n < 65536 := hn; omega), Nat.mod_eq_of_lt hn]
  rfl
theorem jlink_float_from_uint32 : JFFromU 32 .from_uint32 jFloatFromUint32 := by
  intro n hn v h
  rw [jfloat_out (fun _ _ _ => rfl) h]
  unfold jFloatFromUint32
  rw [jPattern_jlong (by have : n < 4294967296 := hn; omega), Nat.mod_eq_of_lt hn]
  rfl
theorem jlink_float_from_uint64 : JFFromU 64 .from_uint64 jFloatFromUint64 := by
  intro n hn v h
  rw [jfloat_out (fun _ _ _ => rfl) h]
  unfold jFloatFromUint64
  rw [jPattern_jlong (by have : n < 18446744073709551616 := hn; omega)]
  rfl

theorem jlink_float_from_int8 : JFFromS 8 .from_int8 := fun _ _ _ h => jfloat_out (fun _ _ _ => rfl) h
theorem jlink_float_from_int16 : JFFromS 16 .from_int16 := fun _ _ _ h => jfloat_out (fun _ _ _ => rfl) h
theorem jlink_float_from_int32 : JFFromS 32 .from_int32 := fun _ _ _ h => jfloat_out (fun _ _ _ => rfl) h
theorem jlink_float_from_int64 : JFFromS 64 .from_int64 := fun _ _ _ h => jfloat_out (fun _ _ _ => rfl) h

end Correctness.EndToEnd
