import Correctness.EndToEnd.JavaSInt
import Correctness.EndToEnd.JavaUBits
import Correctness.EndToEnd.JavaUIntDiv

/-!
# Java's `IntN` primitives at every width (link 4)

An `IntN` value is the `long` of its number. The printer's templates
(`Leanto/Backend/Java.lean`, `sintPrim`): `Rt.sintSignExtend(a op b, w)` for `+ - *`,
`Rt.sintSignExtend(Rt.sintDiv(a, b, w), w)` and likewise `sintMod`; `==`, `<`, `<=` on
`long`; `BigInteger.valueOf(a)` (`to_int`), `BigInteger.valueOf(Rt.sintToNat(a, w))`
(`to_nat`), `Rt.sintOfNat(n, w)`, `Rt.sintOfInt(i, w)`, and
`Rt.sintSignExtend(a, t)` for a conversion to `IntT`. The IR evaluator computes in
Lean's `Int8`..`Int64` (`sops`): `bmod 2^w` of the exact result (`Int8.toInt_add`, ...),
which is what the sign extension of the `long` result keeps (`narrow_jlong8`, ...).
Part of Correctness/EndToEnd/JavaPrims.lean's table.
-/

namespace Correctness.EndToEnd

open Leanto.IR Leanto.IR.Eval Correctness.Eval
open Correctness.Runtime.HostJava (jlong)

attribute [local irreducible] jlong

/-! ## Models -/

-- model: `/` on `long` rounds toward zero, and `Long.MIN_VALUE / -1` overflows to
-- `Long.MIN_VALUE`: the exact quotient wrapped (JLS §15.17.2).
def jLDiv (a b : Int) : Int := jlong (a.tdiv b)

/- source: runtime/java/leanto/rt/Rt.java
  public static long sintDiv(long a, long b, int bits) {
    if (b == 0) return 0;
    if (bits == 64 && a == Long.MIN_VALUE && b == -1) return Long.MIN_VALUE;
    return a / b;
  }
-/
def jSintDiv (a b : Int) (bits : Nat) : Int :=
  if jLEq b 0 then 0
  else if bits = 64 ∧ jLEq a (-9223372036854775808) ∧ jLEq b (-1) then -9223372036854775808
  else jLDiv a b

/- source: runtime/java/leanto/rt/Rt.java
  public static long sintMod(long a, long b, int bits) {
    return b == 0 ? a : a % b;
  }
-/
def jSintMod (a b : Int) (_bits : Nat) : Int := if jLEq b 0 then a else jLRem a b

/- source: runtime/java/leanto/rt/Rt.java
  public static long sintToNat(long a, int bits) {
    return a < 0 ? 0 : a;
  }
-/
def jSintToNat (a : Int) (_bits : Nat) : Int := if jULtL a 0 then 0 else a

/- source: runtime/java/leanto/rt/Rt.java
  public static long sintOfNat(BigInteger n, int bits) {
    return sintSignExtend(n.longValue(), bits);
  }
-/
def jSintOfNat (n : Int) (bits : Nat) : Int := jSintSignExtend (jLongValue n) bits

/- source: runtime/java/leanto/rt/Rt.java
  public static long sintOfInt(BigInteger i, int bits) {
    return sintSignExtend(i.longValue(), bits);
  }
-/
def jSintOfInt (i : Int) (bits : Nat) : Int := jSintSignExtend (jLongValue i) bits

/-! ## Statements -/

/-- A value of `IntN`: in `[-2^(w-1), 2^(w-1))`. -/
def JSRange (w : Nat) (a : Int) : Prop := -((2 ^ (w - 1) : Nat) : Int) ≤ a ∧ a < ((2 ^ (w - 1) : Nat) : Int)

def JSBinW (w : Nat) (op : String) (f : Int → Int → Int) : Prop :=
  ∀ (a b : Int), JSRange w a → JSRange w b → ∀ v, URan (.sint w op) [.sint w a, .sint w b] v → v = .sint w (f a b)
def JSRelW (w : Nat) (op : String) (f : Int → Int → Bool) : Prop :=
  ∀ (a b : Int), JSRange w a → JSRange w b → ∀ v, URan (.sint w op) [.sint w a, .sint w b] v → v = .bool (f a b)
def JSToInt (w : Nat) : Prop :=
  ∀ (a : Int), JSRange w a → ∀ v, URan (.sint w "to_int") [.sint w a] v → v = .int (jUValueOf a)
def JSToNat (w : Nat) : Prop :=
  ∀ (a : Int), JSRange w a → ∀ v, URan (.sint w "to_nat") [.sint w a] v →
    ∃ n : Nat, v = .nat n ∧ (n : Int) = jUValueOf (jSintToNat a w)
def JSOfNat (w : Nat) : Prop :=
  ∀ (n : Nat) v, URan (.sint w "of_nat") [.nat n] v → v = .sint w (jSintOfNat n w)
def JSOfInt (w : Nat) : Prop :=
  ∀ (a : Val) (x : Int) v, IntV a x → URan (.sint w "of_int") [a] v → v = .sint w (jSintOfInt x w)
def JSConv (s t : Nat) (op : String) : Prop :=
  ∀ (a : Int), JSRange s a → ∀ v, URan (.sint s op) [.sint s a] v → v = .sint t (jSintSignExtend a t)

/-! ## Facts -/

theorem jlong_bmod64 (t : Int) : jlong t = t.bmod (2 ^ 64) := (bmod64_eq t).symm

theorem jSintSignExtend64 (x : Int) : jSintSignExtend x 64 = x := by
  simp [jSintSignExtend]

theorem tdiv_zero' (a : Int) : a.tdiv 0 = 0 := Int.tdiv_zero a

/-! ## Width 8 -/

theorem narrow8 (t : Int) : jNarrow 8 t = t.bmod (2 ^ 8) := by
  rw [show jNarrow 8 t = (t + 128) % 256 - 128 from rfl, show (2 : Nat) ^ 8 = 256 from rfl, Int.bmod_def]
  rw [show ((256 : Nat) : Int) = 256 from rfl]
  split <;> omega

theorem narrow_jlong8 (t : Int) : jNarrow 8 (jlong t) = t.bmod (2 ^ 8) := by
  rw [narrow8, show (2 : Nat) ^ 8 = 256 from rfl, Int.bmod_def, Int.bmod_def,
    jlong_emod_dvd (by decide) t]

theorem range8 {a : Int} (h : JSRange 8 a) : -128 ≤ a ∧ a < 128 := by
  have e : ((2 ^ (8 - 1) : Nat) : Int) = 128 := rfl
  unfold JSRange at h; rw [e] at h; exact h

theorem ofInt8 {a : Int} (h : JSRange 8 a) : (Int8.ofInt a).toInt = a := by
  have := range8 h
  rw [Int8.toInt_ofInt, show Int8.size = 256 from rfl, Int.bmod_def]
  rw [show ((256 : Nat) : Int) = 256 from rfl]
  split <;> omega

theorem toInt_range8 (x : Int8) : -128 ≤ x.toInt ∧ x.toInt < 128 := by
  have h1 := Int8.le_toInt x
  have h2 := Int8.toInt_lt x
  rw [show (2 : Int) ^ 7 = 128 from rfl] at h1 h2
  exact ⟨h1, h2⟩


theorem jlink_sint8_add : JSBinW 8 "add" fun x y => jSintSignExtend (jLAdd x y) 8 := by
  rintro a b ha hb v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have e : runM (evalPrimArms ap (.sint 8 "add") [.sint 8 a, .sint 8 b]) p s =
      .ok (.sint 8 ((Int8.ofInt a) + (Int8.ofInt b)).toInt, s) := rfl
  rw [e] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).1]
  refine congrArg (Val.sint 8) ?_
  dsimp only
  rw [Int8.toInt_add, ofInt8 ha, ofInt8 hb, jLAdd.eq_1, show jSintSignExtend (jlong (a + b)) 8 = jNarrow 8 (jlong (a + b)) from rfl,
    narrow_jlong8]

theorem jlink_sint8_sub : JSBinW 8 "sub" fun x y => jSintSignExtend (jLSub x y) 8 := by
  rintro a b ha hb v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have e : runM (evalPrimArms ap (.sint 8 "sub") [.sint 8 a, .sint 8 b]) p s =
      .ok (.sint 8 ((Int8.ofInt a) - (Int8.ofInt b)).toInt, s) := rfl
  rw [e] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).1]
  refine congrArg (Val.sint 8) ?_
  dsimp only
  rw [Int8.toInt_sub, ofInt8 ha, ofInt8 hb, jLSub.eq_1, show jSintSignExtend (jlong (a - b)) 8 = jNarrow 8 (jlong (a - b)) from rfl,
    narrow_jlong8]

theorem jlink_sint8_mul : JSBinW 8 "mul" fun x y => jSintSignExtend (jLMul x y) 8 := by
  rintro a b ha hb v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have e : runM (evalPrimArms ap (.sint 8 "mul") [.sint 8 a, .sint 8 b]) p s =
      .ok (.sint 8 ((Int8.ofInt a) * (Int8.ofInt b)).toInt, s) := rfl
  rw [e] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).1]
  refine congrArg (Val.sint 8) ?_
  dsimp only
  rw [Int8.toInt_mul, ofInt8 ha, ofInt8 hb, jLMul.eq_1, show jSintSignExtend (jlong (a * b)) 8 = jNarrow 8 (jlong (a * b)) from rfl,
    narrow_jlong8]

theorem jlink_sint8_div : JSBinW 8 "div" fun x y => jSintSignExtend (jSintDiv x y 8) 8 := by
  rintro a b ha hb v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have e : runM (evalPrimArms ap (.sint 8 "div") [.sint 8 a, .sint 8 b]) p s =
      .ok (.sint 8 ((Int8.ofInt a) / (Int8.ofInt b)).toInt, s) := rfl
  rw [e] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).1]
  refine congrArg (Val.sint 8) ?_
  dsimp only
  rw [Int8.toInt_div, ofInt8 ha, ofInt8 hb, show jSintSignExtend (jSintDiv a b 8) 8 = jNarrow 8 (jSintDiv a b 8) from rfl]
  unfold jSintDiv
  by_cases hb0 : b = 0
  · subst hb0; simp [jLEq, narrow8]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simpa [jLEq] using hb0)),
      ite_eq_right_of_eq_false _ _ (eq_false (fun hc => absurd hc.1 (by decide))), jLDiv, narrow_jlong8]

theorem jlink_sint8_mod : JSBinW 8 "mod" fun x y => jSintSignExtend (jSintMod x y 8) 8 := by
  rintro a b ha hb v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have e : runM (evalPrimArms ap (.sint 8 "mod") [.sint 8 a, .sint 8 b]) p s =
      .ok (.sint 8 ((Int8.ofInt a) % (Int8.ofInt b)).toInt, s) := rfl
  rw [e] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).1]
  refine congrArg (Val.sint 8) ?_
  dsimp only
  have hr := toInt_range8 (Int8.ofInt a % Int8.ofInt b)
  rw [Int8.toInt_mod, ofInt8 ha, ofInt8 hb] at hr ⊢
  rw [show jSintSignExtend (jSintMod a b 8) 8 = jNarrow 8 (jSintMod a b 8) from rfl, narrow8]
  have hm : jSintMod a b 8 = a.tmod b := by
    unfold jSintMod jLRem jLEq
    by_cases hb0 : b = 0
    · subst hb0; simp
    · simp [hb0]
  rw [hm, show (2 : Nat) ^ 8 = 256 from rfl, Int.bmod_def]
  rw [show ((256 : Nat) : Int) = 256 from rfl]
  split <;> omega

theorem jlink_sint8_eq : JSRelW 8 "eq" jLEq := by
  rintro a b ha hb v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have e : runM (evalPrimArms ap (.sint 8 "eq") [.sint 8 a, .sint 8 b]) p s = .ok (.bool (decide (a = b)), s) := rfl
  rw [e] at h
  exact (Prod.mk.inj (Except.ok.inj h)).1.symm

theorem jlink_sint8_lt : JSRelW 8 "lt" jULtL := by
  rintro a b ha hb v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have e : runM (evalPrimArms ap (.sint 8 "lt") [.sint 8 a, .sint 8 b]) p s =
      .ok (.bool (decide (Int8.ofInt a < Int8.ofInt b)), s) := rfl
  rw [e] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).1, jULtL.eq_1,
    decide_eq_decide.mpr (by rw [Int8.lt_iff_toInt_lt, ofInt8 ha, ofInt8 hb])]

theorem jlink_sint8_le : JSRelW 8 "le" jULeL := by
  rintro a b ha hb v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have e : runM (evalPrimArms ap (.sint 8 "le") [.sint 8 a, .sint 8 b]) p s =
      .ok (.bool (decide (Int8.ofInt a ≤ Int8.ofInt b)), s) := rfl
  rw [e] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).1, jULeL.eq_1,
    decide_eq_decide.mpr (by rw [Int8.le_iff_toInt_le, ofInt8 ha, ofInt8 hb])]

/-! ## Width 16 -/

theorem narrow16 (t : Int) : jNarrow 16 t = t.bmod (2 ^ 16) := by
  rw [show jNarrow 16 t = (t + 32768) % 65536 - 32768 from rfl, show (2 : Nat) ^ 16 = 65536 from rfl, Int.bmod_def]
  rw [show ((65536 : Nat) : Int) = 65536 from rfl]
  split <;> omega

theorem narrow_jlong16 (t : Int) : jNarrow 16 (jlong t) = t.bmod (2 ^ 16) := by
  rw [narrow16, show (2 : Nat) ^ 16 = 65536 from rfl, Int.bmod_def, Int.bmod_def,
    jlong_emod_dvd (by decide) t]

theorem range16 {a : Int} (h : JSRange 16 a) : -32768 ≤ a ∧ a < 32768 := by
  have e : ((2 ^ (16 - 1) : Nat) : Int) = 32768 := rfl
  unfold JSRange at h; rw [e] at h; exact h

theorem ofInt16 {a : Int} (h : JSRange 16 a) : (Int16.ofInt a).toInt = a := by
  have := range16 h
  rw [Int16.toInt_ofInt, show Int16.size = 65536 from rfl, Int.bmod_def]
  rw [show ((65536 : Nat) : Int) = 65536 from rfl]
  split <;> omega

theorem toInt_range16 (x : Int16) : -32768 ≤ x.toInt ∧ x.toInt < 32768 := by
  have h1 := Int16.le_toInt x
  have h2 := Int16.toInt_lt x
  rw [show (2 : Int) ^ 15 = 32768 from rfl] at h1 h2
  exact ⟨h1, h2⟩


theorem jlink_sint16_add : JSBinW 16 "add" fun x y => jSintSignExtend (jLAdd x y) 16 := by
  rintro a b ha hb v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have e : runM (evalPrimArms ap (.sint 16 "add") [.sint 16 a, .sint 16 b]) p s =
      .ok (.sint 16 ((Int16.ofInt a) + (Int16.ofInt b)).toInt, s) := rfl
  rw [e] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).1]
  refine congrArg (Val.sint 16) ?_
  dsimp only
  rw [Int16.toInt_add, ofInt16 ha, ofInt16 hb, jLAdd.eq_1, show jSintSignExtend (jlong (a + b)) 16 = jNarrow 16 (jlong (a + b)) from rfl,
    narrow_jlong16]

theorem jlink_sint16_sub : JSBinW 16 "sub" fun x y => jSintSignExtend (jLSub x y) 16 := by
  rintro a b ha hb v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have e : runM (evalPrimArms ap (.sint 16 "sub") [.sint 16 a, .sint 16 b]) p s =
      .ok (.sint 16 ((Int16.ofInt a) - (Int16.ofInt b)).toInt, s) := rfl
  rw [e] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).1]
  refine congrArg (Val.sint 16) ?_
  dsimp only
  rw [Int16.toInt_sub, ofInt16 ha, ofInt16 hb, jLSub.eq_1, show jSintSignExtend (jlong (a - b)) 16 = jNarrow 16 (jlong (a - b)) from rfl,
    narrow_jlong16]

theorem jlink_sint16_mul : JSBinW 16 "mul" fun x y => jSintSignExtend (jLMul x y) 16 := by
  rintro a b ha hb v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have e : runM (evalPrimArms ap (.sint 16 "mul") [.sint 16 a, .sint 16 b]) p s =
      .ok (.sint 16 ((Int16.ofInt a) * (Int16.ofInt b)).toInt, s) := rfl
  rw [e] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).1]
  refine congrArg (Val.sint 16) ?_
  dsimp only
  rw [Int16.toInt_mul, ofInt16 ha, ofInt16 hb, jLMul.eq_1, show jSintSignExtend (jlong (a * b)) 16 = jNarrow 16 (jlong (a * b)) from rfl,
    narrow_jlong16]

theorem jlink_sint16_div : JSBinW 16 "div" fun x y => jSintSignExtend (jSintDiv x y 16) 16 := by
  rintro a b ha hb v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have e : runM (evalPrimArms ap (.sint 16 "div") [.sint 16 a, .sint 16 b]) p s =
      .ok (.sint 16 ((Int16.ofInt a) / (Int16.ofInt b)).toInt, s) := rfl
  rw [e] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).1]
  refine congrArg (Val.sint 16) ?_
  dsimp only
  rw [Int16.toInt_div, ofInt16 ha, ofInt16 hb, show jSintSignExtend (jSintDiv a b 16) 16 = jNarrow 16 (jSintDiv a b 16) from rfl]
  unfold jSintDiv
  by_cases hb0 : b = 0
  · subst hb0; simp [jLEq, narrow16]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simpa [jLEq] using hb0)),
      ite_eq_right_of_eq_false _ _ (eq_false (fun hc => absurd hc.1 (by decide))), jLDiv, narrow_jlong16]

theorem jlink_sint16_mod : JSBinW 16 "mod" fun x y => jSintSignExtend (jSintMod x y 16) 16 := by
  rintro a b ha hb v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have e : runM (evalPrimArms ap (.sint 16 "mod") [.sint 16 a, .sint 16 b]) p s =
      .ok (.sint 16 ((Int16.ofInt a) % (Int16.ofInt b)).toInt, s) := rfl
  rw [e] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).1]
  refine congrArg (Val.sint 16) ?_
  dsimp only
  have hr := toInt_range16 (Int16.ofInt a % Int16.ofInt b)
  rw [Int16.toInt_mod, ofInt16 ha, ofInt16 hb] at hr ⊢
  rw [show jSintSignExtend (jSintMod a b 16) 16 = jNarrow 16 (jSintMod a b 16) from rfl, narrow16]
  have hm : jSintMod a b 16 = a.tmod b := by
    unfold jSintMod jLRem jLEq
    by_cases hb0 : b = 0
    · subst hb0; simp
    · simp [hb0]
  rw [hm, show (2 : Nat) ^ 16 = 65536 from rfl, Int.bmod_def]
  rw [show ((65536 : Nat) : Int) = 65536 from rfl]
  split <;> omega

theorem jlink_sint16_eq : JSRelW 16 "eq" jLEq := by
  rintro a b ha hb v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have e : runM (evalPrimArms ap (.sint 16 "eq") [.sint 16 a, .sint 16 b]) p s = .ok (.bool (decide (a = b)), s) := rfl
  rw [e] at h
  exact (Prod.mk.inj (Except.ok.inj h)).1.symm

theorem jlink_sint16_lt : JSRelW 16 "lt" jULtL := by
  rintro a b ha hb v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have e : runM (evalPrimArms ap (.sint 16 "lt") [.sint 16 a, .sint 16 b]) p s =
      .ok (.bool (decide (Int16.ofInt a < Int16.ofInt b)), s) := rfl
  rw [e] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).1, jULtL.eq_1,
    decide_eq_decide.mpr (by rw [Int16.lt_iff_toInt_lt, ofInt16 ha, ofInt16 hb])]

theorem jlink_sint16_le : JSRelW 16 "le" jULeL := by
  rintro a b ha hb v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have e : runM (evalPrimArms ap (.sint 16 "le") [.sint 16 a, .sint 16 b]) p s =
      .ok (.bool (decide (Int16.ofInt a ≤ Int16.ofInt b)), s) := rfl
  rw [e] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).1, jULeL.eq_1,
    decide_eq_decide.mpr (by rw [Int16.le_iff_toInt_le, ofInt16 ha, ofInt16 hb])]

/-! ## Width 32 -/

theorem narrow32 (t : Int) : jNarrow 32 t = t.bmod (2 ^ 32) := by
  rw [show jNarrow 32 t = (t + 2147483648) % 4294967296 - 2147483648 from rfl, show (2 : Nat) ^ 32 = 4294967296 from rfl, Int.bmod_def]
  rw [show ((4294967296 : Nat) : Int) = 4294967296 from rfl]
  split <;> omega

theorem narrow_jlong32 (t : Int) : jNarrow 32 (jlong t) = t.bmod (2 ^ 32) := by
  rw [narrow32, show (2 : Nat) ^ 32 = 4294967296 from rfl, Int.bmod_def, Int.bmod_def,
    jlong_emod_dvd (by decide) t]

theorem range32 {a : Int} (h : JSRange 32 a) : -2147483648 ≤ a ∧ a < 2147483648 := by
  have e : ((2 ^ (32 - 1) : Nat) : Int) = 2147483648 := rfl
  unfold JSRange at h; rw [e] at h; exact h

theorem ofInt32 {a : Int} (h : JSRange 32 a) : (Int32.ofInt a).toInt = a := by
  have := range32 h
  rw [Int32.toInt_ofInt, show Int32.size = 4294967296 from rfl, Int.bmod_def]
  rw [show ((4294967296 : Nat) : Int) = 4294967296 from rfl]
  split <;> omega

theorem toInt_range32 (x : Int32) : -2147483648 ≤ x.toInt ∧ x.toInt < 2147483648 := by
  have h1 := Int32.le_toInt x
  have h2 := Int32.toInt_lt x
  rw [show (2 : Int) ^ 31 = 2147483648 from rfl] at h1 h2
  exact ⟨h1, h2⟩


theorem jlink_sint32_add : JSBinW 32 "add" fun x y => jSintSignExtend (jLAdd x y) 32 := by
  rintro a b ha hb v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have e : runM (evalPrimArms ap (.sint 32 "add") [.sint 32 a, .sint 32 b]) p s =
      .ok (.sint 32 ((Int32.ofInt a) + (Int32.ofInt b)).toInt, s) := rfl
  rw [e] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).1]
  refine congrArg (Val.sint 32) ?_
  dsimp only
  rw [Int32.toInt_add, ofInt32 ha, ofInt32 hb, jLAdd.eq_1, show jSintSignExtend (jlong (a + b)) 32 = jNarrow 32 (jlong (a + b)) from rfl,
    narrow_jlong32]

theorem jlink_sint32_sub : JSBinW 32 "sub" fun x y => jSintSignExtend (jLSub x y) 32 := by
  rintro a b ha hb v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have e : runM (evalPrimArms ap (.sint 32 "sub") [.sint 32 a, .sint 32 b]) p s =
      .ok (.sint 32 ((Int32.ofInt a) - (Int32.ofInt b)).toInt, s) := rfl
  rw [e] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).1]
  refine congrArg (Val.sint 32) ?_
  dsimp only
  rw [Int32.toInt_sub, ofInt32 ha, ofInt32 hb, jLSub.eq_1, show jSintSignExtend (jlong (a - b)) 32 = jNarrow 32 (jlong (a - b)) from rfl,
    narrow_jlong32]

theorem jlink_sint32_mul : JSBinW 32 "mul" fun x y => jSintSignExtend (jLMul x y) 32 := by
  rintro a b ha hb v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have e : runM (evalPrimArms ap (.sint 32 "mul") [.sint 32 a, .sint 32 b]) p s =
      .ok (.sint 32 ((Int32.ofInt a) * (Int32.ofInt b)).toInt, s) := rfl
  rw [e] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).1]
  refine congrArg (Val.sint 32) ?_
  dsimp only
  rw [Int32.toInt_mul, ofInt32 ha, ofInt32 hb, jLMul.eq_1, show jSintSignExtend (jlong (a * b)) 32 = jNarrow 32 (jlong (a * b)) from rfl,
    narrow_jlong32]

theorem jlink_sint32_div : JSBinW 32 "div" fun x y => jSintSignExtend (jSintDiv x y 32) 32 := by
  rintro a b ha hb v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have e : runM (evalPrimArms ap (.sint 32 "div") [.sint 32 a, .sint 32 b]) p s =
      .ok (.sint 32 ((Int32.ofInt a) / (Int32.ofInt b)).toInt, s) := rfl
  rw [e] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).1]
  refine congrArg (Val.sint 32) ?_
  dsimp only
  rw [Int32.toInt_div, ofInt32 ha, ofInt32 hb, show jSintSignExtend (jSintDiv a b 32) 32 = jNarrow 32 (jSintDiv a b 32) from rfl]
  unfold jSintDiv
  by_cases hb0 : b = 0
  · subst hb0; simp [jLEq, narrow32]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simpa [jLEq] using hb0)),
      ite_eq_right_of_eq_false _ _ (eq_false (fun hc => absurd hc.1 (by decide))), jLDiv, narrow_jlong32]

theorem jlink_sint32_mod : JSBinW 32 "mod" fun x y => jSintSignExtend (jSintMod x y 32) 32 := by
  rintro a b ha hb v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have e : runM (evalPrimArms ap (.sint 32 "mod") [.sint 32 a, .sint 32 b]) p s =
      .ok (.sint 32 ((Int32.ofInt a) % (Int32.ofInt b)).toInt, s) := rfl
  rw [e] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).1]
  refine congrArg (Val.sint 32) ?_
  dsimp only
  have hr := toInt_range32 (Int32.ofInt a % Int32.ofInt b)
  rw [Int32.toInt_mod, ofInt32 ha, ofInt32 hb] at hr ⊢
  rw [show jSintSignExtend (jSintMod a b 32) 32 = jNarrow 32 (jSintMod a b 32) from rfl, narrow32]
  have hm : jSintMod a b 32 = a.tmod b := by
    unfold jSintMod jLRem jLEq
    by_cases hb0 : b = 0
    · subst hb0; simp
    · simp [hb0]
  rw [hm, show (2 : Nat) ^ 32 = 4294967296 from rfl, Int.bmod_def]
  rw [show ((4294967296 : Nat) : Int) = 4294967296 from rfl]
  split <;> omega

theorem jlink_sint32_eq : JSRelW 32 "eq" jLEq := by
  rintro a b ha hb v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have e : runM (evalPrimArms ap (.sint 32 "eq") [.sint 32 a, .sint 32 b]) p s = .ok (.bool (decide (a = b)), s) := rfl
  rw [e] at h
  exact (Prod.mk.inj (Except.ok.inj h)).1.symm

theorem jlink_sint32_lt : JSRelW 32 "lt" jULtL := by
  rintro a b ha hb v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have e : runM (evalPrimArms ap (.sint 32 "lt") [.sint 32 a, .sint 32 b]) p s =
      .ok (.bool (decide (Int32.ofInt a < Int32.ofInt b)), s) := rfl
  rw [e] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).1, jULtL.eq_1,
    decide_eq_decide.mpr (by rw [Int32.lt_iff_toInt_lt, ofInt32 ha, ofInt32 hb])]

theorem jlink_sint32_le : JSRelW 32 "le" jULeL := by
  rintro a b ha hb v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have e : runM (evalPrimArms ap (.sint 32 "le") [.sint 32 a, .sint 32 b]) p s =
      .ok (.bool (decide (Int32.ofInt a ≤ Int32.ofInt b)), s) := rfl
  rw [e] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).1, jULeL.eq_1,
    decide_eq_decide.mpr (by rw [Int32.le_iff_toInt_le, ofInt32 ha, ofInt32 hb])]

end Correctness.EndToEnd
