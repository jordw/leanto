import Correctness.EndToEnd.JavaString

/-!
# Java's `Nat53` and `Int53` (link 4)

A `Nat53` or `Int53` is a `long` holding its value (at most `2^53 - 1` in magnitude): the
literal `kL`, `Rt.addN53`, `Rt.subN53`, `Rt.addI53`, `Rt.subI53`, `-a`, `Math.min`, `Math.max`,
`==`, `<`, `<=`, `Rt.n53`, `Rt.i53`, `Math.max(a, 0L)`, and `BigInteger.valueOf(a)` back to
`Int`. Part of Correctness/EndToEnd/JavaPrims.lean's table.
-/

namespace Correctness.EndToEnd

open Leanto.IR Leanto.IR.Eval Correctness.Eval
open Correctness.Runtime.HostJava (jlong)

attribute [local irreducible] jlong

/-- The bound, `Rt.MAX53`. -/
def jMax53 : Int := 9007199254740991

-- model: `Math.max(long, long)` is the larger argument (javadoc); `Math.min` the smaller
-- (`jMathMin`); a `long` literal `kL` is `k` (JLS §3.10.1); `BigInteger.longValueExact()` is
-- the value when it fits in a `long` (javadoc), as it does below `MAX53`.
def jMathMax (a b : Int) : Int := max a b

/- source: runtime/java/leanto/rt/Rt.java
  private static long sat53(long x) {
    return Math.max(-MAX53, Math.min(x, MAX53));
  }
-/
def jSat53 (x : Int) : Int := jMathMax (-jMax53) (jMathMin x jMax53)

/- source: runtime/java/leanto/rt/Rt.java
  public static long n53(BigInteger n) {
    return n.compareTo(BIG_MAX53) > 0 ? MAX53 : n.longValueExact();
  }
-/
def jN53 (n : Int) : Int := if jGt (bigCompareTo n jMax53) 0 then jMax53 else n

/- source: runtime/java/leanto/rt/Rt.java
  public static long i53(BigInteger n) {
    return n.compareTo(BIG_MAX53) > 0 ? MAX53 : n.compareTo(BIG_MAX53.negate()) < 0 ? -MAX53 : n.longValueExact();
  }
-/
def jI53 (n : Int) : Int :=
  if jGt (bigCompareTo n jMax53) 0 then jMax53 else if jLt (bigCompareTo n (-jMax53)) 0 then -jMax53 else n

/- source: runtime/java/leanto/rt/Rt.java
  public static long addN53(long a, long b) {
    return Math.min(a + b, MAX53);
  }
-/
def jAddN53 (a b : Int) : Int := jMathMin (jLAdd a b) jMax53

/- source: runtime/java/leanto/rt/Rt.java
  public static long subN53(long a, long b) {
    return a > b ? a - b : 0;
  }
-/
def jSubN53 (a b : Int) : Int := if jGt a b then jLSub a b else 0

/- source: runtime/java/leanto/rt/Rt.java
  public static long addI53(long a, long b) {
    return sat53(a + b);
  }
-/
def jAddI53 (a b : Int) : Int := jSat53 (jLAdd a b)

/- source: runtime/java/leanto/rt/Rt.java
  public static long subI53(long a, long b) {
    return sat53(a - b);
  }
-/
def jSubI53 (a b : Int) : Int := jSat53 (jLSub a b)

/-! ### The statements -/

def N53 (n : Nat) : Prop := n ≤ 9007199254740991
def I53 (i : Int) : Prop := -9007199254740991 ≤ i ∧ i ≤ 9007199254740991

def JN53Bin (op : Prim) (f : Int → Int → Int) : Prop := ∀ (a b : Nat) (v : Val), N53 a → N53 b →
  Ran op [.nat a, .nat b] v → ∃ n : Nat, v = .nat n ∧ (n : Int) = f a b
def JN53Rel (op : Prim) (f : Int → Int → Bool) : Prop := ∀ (a b : Nat) (v : Val), N53 a → N53 b →
  Ran op [.nat a, .nat b] v → v = .bool (f a b)
def JI53Bin (op : Prim) (f : Int → Int → Int) : Prop := ∀ (a b : Int) (v : Val), I53 a → I53 b →
  Ran op [.int a, .int b] v → v = .int (f a b)
def JI53Rel (op : Prim) (f : Int → Int → Bool) : Prop := ∀ (a b : Int) (v : Val), I53 a → I53 b →
  Ran op [.int a, .int b] v → v = .bool (f a b)

/-- The literal `kL`. -/
def JLN53Lit : Prop := ∀ (k : Nat) (v : Val), N53 k → Ran .n53_lit [.nat k] v → v = .nat k
def JLI53Lit : Prop := ∀ (k : Nat) (v : Val), N53 k → Ran .i53_lit [.nat k] v → v = .int k
def JLN53OfNat : Prop := ∀ (n : Nat) (v : Val), Ran .n53_of_nat [.nat n] v →
  ∃ m : Nat, v = .nat m ∧ (m : Int) = jN53 n
def JLI53OfInt : Prop := ∀ (i : Int) (v : Val), Ran .i53_of_int [.int i] v → v = .int (jI53 i)
def JLI53OfNat : Prop := ∀ (n : Nat) (v : Val), Ran .i53_of_nat [.nat n] v → v = .int (jI53 n)
/-- The `long` itself. -/
def JLN53ToI53 : Prop := ∀ (n : Nat) (v : Val), N53 n → Ran .n53_to_i53 [.nat n] v → v = .int n
def JLI53ToN53 : Prop := ∀ (i : Int) (v : Val), I53 i → Ran .i53_to_n53 [.int i] v →
  ∃ m : Nat, v = .nat m ∧ (m : Int) = jMathMax i 0
def JLI53ToInt : Prop := ∀ (i : Int) (v : Val), Ran .i53_to_int [.int i] v → v = .int (bigValueOf i)
def JLI53Neg : Prop := ∀ (i : Int) (v : Val), I53 i → Ran .i53_neg [.int i] v → v = .int (jLNeg i)

/-! ### The proofs -/

theorem ofInt53_val (i : Int) :
    (Leanto.Int53.ofInt i).val = max (-9007199254740991) (min i 9007199254740991) := by
  unfold Leanto.Int53.ofInt
  by_cases h1 : i > (Leanto.max53 : Int)
  · simp only [h1, ↓reduceDIte]; simp only [Leanto.max53] at h1 ⊢; omega
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : i < -(Leanto.max53 : Int)
    · simp only [h2, ↓reduceDIte]; simp only [Leanto.max53] at h1 h2 ⊢; omega
    · simp only [h2, ↓reduceDIte]; simp only [Leanto.max53] at h1 h2 ⊢; omega

theorem compare_gt (a b : Int) : jGt (bigCompareTo a b) 0 = decide (a > b) := by
  unfold jGt bigCompareTo; split <;> (try split) <;> simp_all <;> omega

theorem small53 {x : Int} (h1 : -18014398509481982 ≤ x) (h2 : x ≤ 18014398509481982) : jlong x = x :=
  jlong_small (by omega) (by omega)

theorem jlink_n53_add : JN53Bin .n53_add jAddN53 := by
  intro a b v ha hb h
  refine ⟨_, jfloat_out (fun _ _ _ => rfl) h, ?_⟩
  unfold N53 at ha hb
  rw [jAddN53, jLAdd, small53 (by omega) (by omega)]
  simp only [Leanto.Nat53.add, Leanto.Nat53.ofNat, Leanto.max53, jMathMin, jMax53]
  omega

theorem jlink_n53_sub : JN53Bin .n53_sub jSubN53 := by
  intro a b v ha hb h
  refine ⟨_, jfloat_out (fun _ _ _ => rfl) h, ?_⟩
  unfold N53 at ha hb
  unfold jSubN53 jGt
  by_cases hab : (a : Int) > b
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (decide_eq_true hab)), jLSub, small53 (by omega) (by omega)]
    simp only [Leanto.Nat53.sub, Leanto.Nat53.ofNat, Leanto.max53]
    omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simpa using hab))]
    simp only [Leanto.Nat53.sub, Leanto.Nat53.ofNat, Leanto.max53]
    omega

theorem jlink_n53_min : JN53Bin .n53_min jMathMin := by
  intro a b v ha hb h
  refine ⟨_, jfloat_out (fun _ _ _ => rfl) h, ?_⟩
  unfold N53 at ha hb
  simp only [Leanto.Nat53.min, jMathMin]
  have ea : (Leanto.Nat53.ofNat a).val = a := by simp [Leanto.Nat53.ofNat, Leanto.max53]; omega
  have eb : (Leanto.Nat53.ofNat b).val = b := by simp [Leanto.Nat53.ofNat, Leanto.max53]; omega
  by_cases hc : (Leanto.Nat53.ofNat a).val ≤ (Leanto.Nat53.ofNat b).val
  · simp only [hc, ↓reduceIte]; omega
  · simp only [hc, ↓reduceIte]; omega

theorem jlink_n53_max : JN53Bin .n53_max jMathMax := by
  intro a b v ha hb h
  refine ⟨_, jfloat_out (fun _ _ _ => rfl) h, ?_⟩
  unfold N53 at ha hb
  simp only [Leanto.Nat53.max, jMathMax]
  have ea : (Leanto.Nat53.ofNat a).val = a := by simp [Leanto.Nat53.ofNat, Leanto.max53]; omega
  have eb : (Leanto.Nat53.ofNat b).val = b := by simp [Leanto.Nat53.ofNat, Leanto.max53]; omega
  by_cases hc : (Leanto.Nat53.ofNat a).val ≤ (Leanto.Nat53.ofNat b).val
  · simp only [hc, ↓reduceIte]; omega
  · simp only [hc, ↓reduceIte]; omega

theorem jlink_n53_eq : JN53Rel .n53_eq jLEq := by
  intro a b v _ _ h
  rw [jfloat_out (fun _ _ _ => rfl) h]; simp only [jLEq, Val.bool.injEq]; try exact decide_eq_decide.mpr (by omega)
theorem jlink_n53_lt : JN53Rel .n53_lt jULtL := by
  intro a b v _ _ h
  rw [jfloat_out (fun _ _ _ => rfl) h]; simp only [jULtL, Val.bool.injEq]; try exact decide_eq_decide.mpr (by omega)
theorem jlink_n53_le : JN53Rel .n53_le jULeL := by
  intro a b v _ _ h
  rw [jfloat_out (fun _ _ _ => rfl) h]; simp only [jULeL, Val.bool.injEq]; try exact decide_eq_decide.mpr (by omega)

theorem jlink_i53_add : JI53Bin .i53_add jAddI53 := by
  intro a b v ha hb h
  rw [jfloat_out (fun _ _ _ => rfl) h]
  unfold I53 at ha hb
  refine congrArg Val.int ?_
  rw [jAddI53, jLAdd, small53 (by omega) (by omega)]
  simp only [Leanto.Int53.add, ofInt53_val, jSat53, jMathMin, jMathMax, jMax53]
  omega

theorem jlink_i53_sub : JI53Bin .i53_sub jSubI53 := by
  intro a b v ha hb h
  rw [jfloat_out (fun _ _ _ => rfl) h]
  unfold I53 at ha hb
  refine congrArg Val.int ?_
  rw [jSubI53, jLSub, small53 (by omega) (by omega)]
  simp only [Leanto.Int53.sub, ofInt53_val, jSat53, jMathMin, jMathMax, jMax53]
  omega

theorem jlink_i53_min : JI53Bin .i53_min jMathMin := by
  intro a b v ha hb h
  rw [jfloat_out (fun _ _ _ => rfl) h]
  unfold I53 at ha hb
  refine congrArg Val.int ?_
  simp only [Leanto.Int53.min, jMathMin]
  have ea := ofInt53_val a
  have eb := ofInt53_val b
  by_cases hc : (Leanto.Int53.ofInt a).val ≤ (Leanto.Int53.ofInt b).val
  · simp only [hc, ↓reduceIte]; omega
  · simp only [hc, ↓reduceIte]; omega

theorem jlink_i53_max : JI53Bin .i53_max jMathMax := by
  intro a b v ha hb h
  rw [jfloat_out (fun _ _ _ => rfl) h]
  unfold I53 at ha hb
  refine congrArg Val.int ?_
  simp only [Leanto.Int53.max, jMathMax]
  have ea := ofInt53_val a
  have eb := ofInt53_val b
  by_cases hc : (Leanto.Int53.ofInt a).val ≤ (Leanto.Int53.ofInt b).val
  · simp only [hc, ↓reduceIte]; omega
  · simp only [hc, ↓reduceIte]; omega

theorem jlink_i53_eq : JI53Rel .i53_eq jLEq := by
  intro a b v _ _ h
  rw [jfloat_out (fun _ _ _ => rfl) h]; simp only [jLEq]; try exact decide_eq_decide.mpr (by omega)
theorem jlink_i53_lt : JI53Rel .i53_lt jULtL := by
  intro a b v _ _ h
  rw [jfloat_out (fun _ _ _ => rfl) h]; simp only [jULtL]; try exact decide_eq_decide.mpr (by omega)
theorem jlink_i53_le : JI53Rel .i53_le jULeL := by
  intro a b v _ _ h
  rw [jfloat_out (fun _ _ _ => rfl) h]; simp only [jULeL]; try exact decide_eq_decide.mpr (by omega)

theorem jlink_n53_lit : JLN53Lit := by
  intro k v hk h
  rw [jfloat_out (fun _ _ _ => rfl) h]
  unfold N53 at hk
  simp [Leanto.Nat53.ofNat, Leanto.max53]; omega

theorem jlink_i53_lit : JLI53Lit := by
  intro k v hk h
  rw [jfloat_out (fun _ _ _ => rfl) h]
  unfold N53 at hk
  refine congrArg Val.int ?_
  rw [ofInt53_val]
  simp only [Int.ofNat_eq_natCast]
  omega

theorem jlink_n53_of_nat : JLN53OfNat := by
  intro n v h
  refine ⟨_, jfloat_out (fun _ _ _ => rfl) h, ?_⟩
  unfold jN53
  rw [compare_gt]
  simp only [Leanto.Nat53.ofNat, Leanto.max53, jMax53]
  by_cases hc : (n : Int) > 9007199254740991 <;> simp [hc] <;> omega

theorem jlink_i53_of_int : JLI53OfInt := by
  intro i v h
  rw [jfloat_out (fun _ _ _ => rfl) h]
  refine congrArg Val.int ?_
  unfold jI53
  rw [compare_gt, compare_lt]
  rw [ofInt53_val]
  have hM : jMax53 = 9007199254740991 := rfl
  by_cases h1 : i > jMax53
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (decide_eq_true h1))]; omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simpa using h1))]
    by_cases h2 : i < -jMax53
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (decide_eq_true h2))]; omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simpa using h2))]; omega

theorem jlink_i53_of_nat : JLI53OfNat := by
  rintro n v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have e : runM (evalPrimArms ap .i53_of_nat [.nat n]) p s =
      .ok (.int (Leanto.Int53.ofInt (Int.ofNat n)).val, s) := rfl
  rw [e] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).1]
  refine congrArg Val.int ?_
  unfold jI53
  rw [compare_gt, compare_lt]
  rw [ofInt53_val]
  simp only [Int.ofNat_eq_natCast]
  have hM : jMax53 = 9007199254740991 := rfl
  by_cases h1 : (n : Int) > jMax53
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (decide_eq_true h1))]; omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simpa using h1))]
    by_cases h2 : (n : Int) < -jMax53
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (decide_eq_true h2))]; omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simpa using h2))]; omega

theorem jlink_n53_to_i53 : JLN53ToI53 := fun _ _ _ h => jfloat_out (fun _ _ _ => rfl) h

theorem jlink_i53_to_n53 : JLI53ToN53 := by
  intro i v hi h
  refine ⟨_, jfloat_out (fun _ _ _ => rfl) h, ?_⟩
  unfold I53 at hi
  simp only [Leanto.Int53.toNat53, jMathMax]
  rw [ofInt53_val]
  omega

theorem jlink_i53_to_int : JLI53ToInt := fun _ _ h => jfloat_out (fun _ _ _ => rfl) h

theorem jlink_i53_neg : JLI53Neg := by
  intro i v hi h
  rw [jfloat_out (fun _ _ _ => rfl) h]
  unfold I53 at hi
  refine congrArg Val.int ?_
  rw [jLNeg, small53 (by omega) (by omega)]
  simp only [Leanto.Int53.neg]
  rw [ofInt53_val]
  omega

end Correctness.EndToEnd
