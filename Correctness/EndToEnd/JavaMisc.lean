import Correctness.EndToEnd.JavaFloat

/-!
# Small Java links the Examples reach (link 4)

`enum_eq` (`a == b` on enum constants), `bool_eq` (`a == b`, or `a`/`!a` against a known
Boolean), `array_get` (`xs.get(i.intValueExact())`), `list_get_bang` (`Rt.getBang`),
`panic_unless` (`Rt.panicUnless`), `string_to_list`/`string_of_list`/`string_to_utf8`
(`Rt.stringToList`, `Rt.stringOfList`, `Rt.stringToUtf8`), `char_val`
(`Integer.toUnsignedLong(c)`), `array_empty` (`List.of()`) and `IntN` negation
(`Rt.sintSignExtend(-a, w)`). Part of Correctness/EndToEnd/JavaPrims.lean's table.
-/

namespace Correctness.EndToEnd

open Leanto.IR Leanto.IR.Eval Correctness.Eval
open Correctness.Runtime.HostJava (jlong)

attribute [local irreducible] jlong

-- model: an IR constructor without fields of an enum-like type is a constant of the generated
-- Java `enum`, one per constructor; `==` on two enum constants is true iff they are the same
-- constant (JLS §8.9: "no instances of an enum class exist other than those defined by its
-- enum constants"; §15.21.3, reference equality).
def jEnumSame (c d : String) : Bool := c == d

-- model: `==` on `boolean` is true iff both are `true` or both `false` (JLS §15.21.2); `!` is
-- the complement (JLS §15.15.6).
def jBoolEq (a b : Bool) : Bool := a == b

-- model: `BigInteger.intValueExact()` is the value when it fits in an `int` and throws
-- `ArithmeticException` otherwise (javadoc).
def jIntValueExact (i : Int) : Option Int :=
  if -2147483648 ≤ i ∧ i < 2147483648 then some i else none

/- source: runtime/java/leanto/rt/Rt.java
  public static <A> A getBang(List<A> xs, BigInteger i, A dflt) {
    return i.compareTo(BigInteger.valueOf(xs.size())) < 0 ? xs.get(i.intValue()) : dflt;
  }
-/
-- model: `inst.default()` is the `default` component of the `Inhabited` record (JLS §8.10.3,
-- a record's accessor returns its component): the IR dictionary's field `default`.
def jGetBang (xs : List Val) (i : Nat) (d : Val) : Val :=
  if jLt (bigCompareTo i (bigValueOf (jSize xs))) 0 then (jGet? xs i).getD d else d

/- source: runtime/java/leanto/rt/Rt.java
  public static <A> A panicUnless(boolean ok, String msg, A v) {
    if (!ok) System.err.println(msg);
    return v;
  }
-/
-- model: `System.err.println` writes to the error stream and changes no value (javadoc of
-- `PrintStream.println`); Lean's panic message goes there too, and its value is the same.
def jPanicUnless (_ok : Bool) (_msg v : Val) : Val := v

/- source: runtime/java/leanto/rt/Rt.java
  public static List<Integer> stringToList(String s) {
    return s.codePoints().boxed().toList();
  }
-/
-- model: `s.codePoints()` is the string's code points in order (javadoc of
-- `CharSequence.codePoints`); `boxed().toList()` keeps them in order (javadoc of `Stream.toList`).
def jStringToList (t : String) : List Int := t.toList.map jCodePoint

/- source: runtime/java/leanto/rt/Rt.java
  public static String stringOfList(List<Integer> cs) {
    StringBuilder b = new StringBuilder();
    for (int c : cs) b.appendCodePoint(c);
    return b.toString();
  }
-/
-- model: `appendCodePoint(c)` appends the character whose code point is `c` (javadoc of
-- `StringBuilder.appendCodePoint`); the code points here are a `Char`'s, Unicode scalar values.
def jStringOfList (ps : List Int) : String := String.ofList (ps.map fun p => Char.ofNat p.toNat)

/- source: runtime/java/leanto/rt/Rt.java
  public static List<Long> stringToUtf8(String s) {
    List<Long> out = new ArrayList<>();
    for (byte b : s.getBytes(java.nio.charset.StandardCharsets.UTF_8)) out.add((long) (b & 0xff));
    return frozen(out);
  }
-/
-- model: `s.getBytes(UTF_8)` is the UTF-8 encoding of the string's code points (javadoc of
-- `String.getBytes`, `StandardCharsets.UTF_8`; the string is well-formed: a `Char` is a scalar
-- value), Lean's `String.toUTF8`; `(long) (b & 0xff)` is the byte's unsigned value, 0..255
-- (JLS §5.6, §15.22.1).
def jStringToUtf8 (t : String) : List Int := t.toUTF8.toList.map fun b => (b.toNat : Int)

-- model: `Integer.toUnsignedLong(x)` is `x` zero-extended to 64 bits, `x mod 2^32` (javadoc).
def jToUnsignedLong (x : Int) : Int := x % 4294967296

-- model: unary `-` on `long` is two's-complement negation, wrapping modulo 2^64 (JLS §15.15.4).
def jLNeg (x : Int) : Int := jlong (-x)

/-! ### The statements -/

def JLEnumEq : Prop := ∀ (t : Lean.Name) (c : String) (fs : List (String × Val)) (t' : Lean.Name)
  (d : String) (fs' : List (String × Val)) (v : Val),
  Ran .enum_eq [.rec_ t c fs, .rec_ t' d fs'] v → v = .bool (jEnumSame c d)

/-- With either operand known, the printer writes the other or its `!`. -/
def JLBoolEq : Prop := ∀ (a b : Bool) (v : Val), Ran .bool_eq [.bool a, .bool b] v →
  v = .bool (jBoolEq a b) ∧ jBoolEq a true = a ∧ jBoolEq a false = !a ∧ jBoolEq true b = b ∧
    jBoolEq false b = !b

def JLArrayGet : Prop := ∀ (a : Val) (xs : List Val) (i : Nat) (v : Val),
  (a = .array xs.toArray ∨ a = .list xs) → JHostLen xs.length → Ran .array_get [a, .nat i] v →
    jIntValueExact i = some i ∧ jGet? xs i = some v

def JLListGetBang : Prop := ∀ (t : Lean.Name) (c : String) (fs : List (String × Val)) (d a : Val)
  (xs : List Val) (i : Nat) (v : Val), fs.lookup "default" = some d →
  (a = .array xs.toArray ∨ a = .list xs) → JHostLen xs.length →
  Ran .list_get_bang [.rec_ t c fs, a, .nat i] v → v = jGetBang xs i d

def JLPanicUnless : Prop := ∀ (ok : Bool) (m e v : Val), Ran .panic_unless [.bool ok, m, e] v →
  v = jPanicUnless ok m e

def JLStringToList : Prop := ∀ (t : String) (v : Val), Ran .string_to_list [.str t] v →
  ∃ cs : List Char, v = .list (cs.map .char) ∧ cs.map jCodePoint = jStringToList t

def JLStringOfList : Prop := ∀ (cs : List Char) (v : Val), Ran .string_of_list [.list (cs.map .char)] v →
  v = .str (jStringOfList (cs.map jCodePoint))

def JLStringToUtf8 : Prop := ∀ (t : String) (v : Val), Ran .string_to_utf8 [.str t] v →
  ∃ bs : List Nat, v = .array (bs.map (Val.uint 8)).toArray ∧ bs.map (fun n : Nat => jlong (n : Int)) = jStringToUtf8 t

def JLCharVal : Prop := ∀ (c : Char) (v : Val), Ran .char_val [.char c] v →
  ∃ n : Nat, v = .uint 32 n ∧ jlong n = jToUnsignedLong (jCodePoint c)

def JLArrayEmpty : Prop := ∀ v, Ran .array_empty [] v → v = .array (jListOf : List Val).toArray

/-- `Rt.sintSignExtend(-a, w)` (no extension at 64 bits). -/
def JSNeg (w : Nat) : Prop := ∀ (a : Int), JSRange w a → ∀ (v : Val), Ran (.sint w "neg") [.sint w a] v →
  v = .sint w (jSintSignExtend (jLNeg a) w)

/-! ### The proofs -/

theorem jlink_enum_eq : JLEnumEq := fun _ _ _ _ _ _ _ h => jfloat_out (fun _ _ _ => rfl) h

theorem jlink_bool_eq : JLBoolEq := by
  intro a b v h
  refine ⟨jfloat_out (fun _ _ _ => rfl) h, ?_, ?_, ?_, ?_⟩ <;> cases a <;> cases b <;> rfl

theorem jlink_array_get : JLArrayGet := by
  rintro a xs i v ha hl ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have hget : xs[i]? = some v := by
    rcases ha with rfl | rfl
    all_goals
      unfold evalPrimArms at h; dsimp only [arrayOf, natOf] at h
      simp only [pure_bind] at h
      rw [List.getElem?_toArray] at h
      cases hx : xs[i]? with
      | none => rw [hx] at h; exact (runM_failWith_ne h).elim
      | some w => rw [hx] at h; exact congrArg some (runM_pure_ok' h).1.symm
  refine ⟨?_, hget⟩
  have hi : i < xs.length := by
    rcases List.getElem?_eq_some_iff.mp hget with ⟨hi, -⟩; exact hi
  unfold JHostLen at hl
  unfold jIntValueExact
  exact ite_eq_left_of_eq_true _ _ (eq_true (by omega))

theorem jlink_list_get_bang : JLListGetBang := by
  rintro t c fs d a xs i v hd ha - ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have e : ∀ ys : List Val, runM (seqOf a) p s = .ok ((ys, a matches .array _), s) → ys = xs →
      runM (evalPrimArms ap .list_get_bang [.rec_ t c fs, a, .nat i]) p s = .ok (jGetBang xs i d, s) := by
    intro ys _ hys
    subst hys
    unfold jGetBang jGet? jSize bigValueOf
    rw [compare_lt]
    rcases ha with rfl | rfl
    all_goals
      unfold evalPrimArms; dsimp only [seqOf, natOf]
      simp only [pure_bind]
      by_cases hi : i < ys.length
      · have hd' : decide ((i : Int) < (ys.length : Int)) = true := by simp; omega
        rw [List.getElem?_eq_getElem hi]
        simp only [hd', ↓reduceIte, Option.getD_some]
        rfl
      · have hd' : decide ((i : Int) < (ys.length : Int)) = false := by simp; omega
        rw [List.getElem?_eq_none (by omega)]
        simp only [hd', Bool.false_eq_true, ↓reduceIte, hd]
        rfl
  rcases ha with rfl | rfl
  · rw [e xs rfl rfl] at h; exact (Prod.mk.inj (Except.ok.inj h)).1.symm
  · rw [e xs rfl rfl] at h; exact (Prod.mk.inj (Except.ok.inj h)).1.symm

theorem jlink_panic_unless : JLPanicUnless := fun _ _ _ _ h => jfloat_out (fun _ _ _ => rfl) h

theorem jlink_string_to_list : JLStringToList := fun t _ h =>
  ⟨t.toList, jfloat_out (fun _ _ _ => rfl) h, rfl⟩

theorem mapM_charOf (cs : List Char) : (cs.map Val.char).mapM charOf = (pure cs : EvalM (List Char)) := by
  induction cs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.mapM_cons, ih]; rfl

theorem jlink_string_of_list : JLStringOfList := by
  rintro cs v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [listOf] at h
  simp only [pure_bind, mapM_charOf] at h
  rw [(runM_pure_ok' h).1]
  unfold jStringOfList jCodePoint
  rw [List.map_map]
  congr 2
  conv => rhs; arg 1; ext c; simp only [Function.comp, Int.toNat_natCast, Char.ofNat_toNat]
  simp

theorem jlong_byte (b : UInt8) : jlong (b.toNat : Int) = (b.toNat : Int) := by
  have := b.toNat_lt
  exact jlong_small (by omega) (by omega)

theorem utf8_map (l : List UInt8) :
    (l.map (·.toNat)).map (fun n : Nat => jlong (n : Int)) = l.map (fun b => (b.toNat : Int)) := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [List.map_cons, List.map_cons, List.map_cons, ih, jlong_byte]

theorem jlink_string_to_utf8 : JLStringToUtf8 := by
  rintro t v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [strOf] at h
  simp only [pure_bind] at h
  refine ⟨t.toUTF8.toList.map (·.toNat), ?_, ?_⟩
  · rw [(runM_pure_ok' h).1, List.map_map]; rfl
  · unfold jStringToUtf8
    exact utf8_map _

theorem jlong_char (c : Char) : jlong (c.val.toNat : Int) = (c.val.toNat : Int) := by
  have := c.val.toNat_lt
  exact jlong_small (by omega) (by omega)

theorem jlink_char_val : JLCharVal := by
  intro c v h
  refine ⟨c.val.toNat, jfloat_out (fun _ _ _ => rfl) h, ?_⟩
  have hl := c.val.toNat_lt
  rw [jlong_char]
  unfold jToUnsignedLong jCodePoint
  rw [Char.toNat]
  omega

theorem jlink_array_empty : JLArrayEmpty := fun _ h => jfloat_out (fun _ _ _ => rfl) h

theorem jlink_sint8_neg : JSNeg 8 := by
  rintro a ha v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have e : runM (evalPrimArms ap (.sint 8 "neg") [.sint 8 a]) p s =
      .ok (.sint 8 (-(Int8.ofInt a)).toInt, s) := rfl
  rw [e] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).1]
  refine congrArg (Val.sint 8) ?_
  rw [Int8.toInt_neg, ofInt8 ha, jLNeg.eq_1, jSE8, narrow_jlong8]

theorem jlink_sint16_neg : JSNeg 16 := by
  rintro a ha v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have e : runM (evalPrimArms ap (.sint 16 "neg") [.sint 16 a]) p s =
      .ok (.sint 16 (-(Int16.ofInt a)).toInt, s) := rfl
  rw [e] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).1]
  refine congrArg (Val.sint 16) ?_
  rw [Int16.toInt_neg, ofInt16 ha, jLNeg.eq_1, jSE16, narrow_jlong16]

theorem jlink_sint32_neg : JSNeg 32 := by
  rintro a ha v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have e : runM (evalPrimArms ap (.sint 32 "neg") [.sint 32 a]) p s =
      .ok (.sint 32 (-(Int32.ofInt a)).toInt, s) := rfl
  rw [e] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).1]
  refine congrArg (Val.sint 32) ?_
  rw [Int32.toInt_neg, ofInt32 ha, jLNeg.eq_1, jSE32, narrow_jlong32]

theorem jlink_sint64_neg : JSNeg 64 := by
  rintro a ha v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have e : runM (evalPrimArms ap (.sint 64 "neg") [.sint 64 a]) p s =
      .ok (.sint 64 (-(Int64.ofInt a)).toInt, s) := rfl
  rw [e] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).1]
  refine congrArg (Val.sint 64) ?_
  rw [Int64.toInt_neg, ofInt64 (range64 ha), bmod64_eq, jSintSignExtend64, jLNeg.eq_1]

end Correctness.EndToEnd
