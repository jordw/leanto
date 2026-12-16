import Correctness.EndToEnd.JavaFloatInt

/-!
# Java's `Float.ofScientific` (link 4)

`float_of_scientific m s e` prints `Rt.floatOfScientific(m, s, e)`. Lean's `Float.ofScientific`
is a definition with the same two paths: below `2^53` and `10^22`, `m` divided or multiplied by
an exactly representable power of ten (`Float.exactlyRepresentablePowersOfTen`), and otherwise
`Float.Model.ofScientific`, the correctly rounded value. `pow10_exact` checks that each of those
23 doubles is exactly `10^k`, the double Java's `Math.pow(10, k)` returns.
Part of Correctness/EndToEnd/JavaPrims.lean's table.
-/

namespace Correctness.EndToEnd

open Leanto.IR Leanto.IR.Eval Correctness.Eval
open Float.Model Float.Model.UnpackedFloat

/-- `f` is the positive finite double whose value is the natural number `n`. -/
def jIsValue (f : Float) (n : Nat) : Bool :=
  match f.toModel.unpack with
  | .finite .positive m e _ => if 0 ≤ e then m * 2 ^ e.toNat == n else m == n * 2 ^ (-e).toNat
  | _ => false

/-- Lean's table holds `10^0` .. `10^22` exactly. -/
theorem pow10_exact : (List.range 23).all
    (fun k => jIsValue (Float.exactlyRepresentablePowersOfTen[k]!) (10 ^ k)) = true := by decide

-- model: `Math.pow(a, b)` with integer `a` and `b` is exactly `a^b` when that value is a double
-- (its Javadoc: "the result is exactly equal to the mathematical result of raising the first
-- argument to the power of the second argument if that result can in fact be represented exactly
-- as a double value"); `10^k` is for `0 ≤ k ≤ 22`, the only `k` it is called with, and it is the
-- `k`-th entry of Lean's table (`pow10_exact`).
def jMathPow10 (k : Int) : Float := Float.exactlyRepresentablePowersOfTen[k.toNat]!

-- model: `BigInteger.doubleValue()` is the double nearest the value (its Javadoc: as the
-- narrowing conversion of JLS §5.1.3, IEEE 754 round to nearest), which below `2^53` is the value
-- itself, as the conversion `(double)` of a `long` gives (`jUToFloat`, JavaFloat.lean): Lean's
-- `UInt64.toFloat`.
def jBigDoubleValue (m : Nat) : Float := m.toUInt64.toFloat

-- model: `mv / p` and `mv * p` on `double` are the IEEE operations Lean's `Float` computes
-- (JavaFloat.lean's model of `/` and `*`).
-- model: `Double.parseDouble` of the decimal `m e-k` or `m ek` (`BigInteger.toString` is the
-- decimal numeral, its Javadoc) is the double nearest `m · 10^∓k`, ties to even (Javadoc of
-- `Double.valueOf(String)`: "rounded to type double by the usual round-to-nearest rule of IEEE
-- 754"), which is `Float.Model.ofScientific`, Lean's correctly rounded decimal value.
def jParseDecimal (m : Nat) (s : Bool) (e : Nat) : Float :=
  Float.ofModel (Float.Model.ofScientific m (if s then Int.negOfNat e else Int.ofNat e))

/- source: runtime/java/leanto/rt/Rt.java
  public static double floatOfScientific(BigInteger m, boolean s, BigInteger e) {
    if (m.compareTo(BigInteger.ONE.shiftLeft(53)) < 0 && e.compareTo(BigInteger.valueOf(22)) <= 0) {
      double p = Math.pow(10, e.intValue()); // exact for e ≤ 22
      double mv = m.doubleValue();
      return s ? mv / p : mv * p;
    }
    // the slow path: a correctly rounded decimal parse (C `strtod`), which
    // is what Lean's `Float.Model.ofScientific` specifies
    return Double.parseDouble(m.toString() + (s ? "e-" : "e") + e);
  }
-/
def jFloatOfScientific (m : Nat) (s : Bool) (e : Nat) : Float :=
  if jLt (bigCompareTo m (bigShiftLeft 1 53)) 0 && jLe (bigCompareTo e 22) 0 then
    let p := jMathPow10 (jIntValue e)
    let mv := jBigDoubleValue m
    if s then mv / p else mv * p
  else jParseDecimal m s e

def JLFloatOfScientific : Prop := ∀ (m : Nat) (s : Bool) (e : Nat) (v : Val),
  Ran (.float .of_scientific) [.nat m, .bool s, .nat e] v → v = .float (jFloatOfScientific m s e)

theorem lean_ofScientific (m : Nat) (s : Bool) (e : Nat) :
    Float.ofScientific m s e = jFloatOfScientific m s e := by
  unfold Float.ofScientific jFloatOfScientific
  rw [compare_lt, compare_le, show bigShiftLeft 1 53 = 9007199254740992 from rfl]
  by_cases h : m < 2 ^ 53 ∧ e ≤ 22
  · simp only [h, and_self, ↓reduceDIte]
    have hc : (decide ((m : Int) < 9007199254740992) && decide ((e : Int) ≤ 22)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    rw [hc]
    have hi : (jIntValue e).toNat = e := by unfold jIntValue; omega
    simp only [↓reduceIte, jMathPow10, jBigDoubleValue, hi]
    rw [getElem!_pos Float.exactlyRepresentablePowersOfTen e
      (by simp [Float.exactlyRepresentablePowersOfTen]; omega)]
  · simp only [h, ↓reduceDIte]
    have hc : (decide ((m : Int) < 9007199254740992) && decide ((e : Int) ≤ 22)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    rw [hc]
    simp only [Bool.false_eq_true, ↓reduceIte, jParseDecimal]

theorem jlink_float_of_scientific : JLFloatOfScientific := by
  intro m s e v h
  rw [jfloat_out (fun _ _ _ => rfl) h, lean_ofScientific]

end Correctness.EndToEnd
