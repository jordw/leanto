import Leanto.Backend.Java.JavaModel
import Leanto.Backend.TypeScript.TSString
/-!
# What the model says of Rt.java is what Rt.java does

JavaModel.lean says what each function of Rt.java gives (`fn`, `parts`, `whole`). Here each function is copied from Rt.java, and where
the model has a value for it, that is what the copy gives. (Where the model has none, it says nothing. The arithmetic is in
Java.lean, which the model uses as it is.)

Trusted, besides what Java.lean and JavaModel.lean say of Java: the loops are the recursions they are copied as; a `String` is its
UTF-16 units (TSString.lean), of which `codePointBefore` reads one character backwards and `appendCodePoint` adds one's; and no array has
2 ^ 31 elements.
-/
namespace Leanto.Backend.Java.Model.Runtime
open Leanto.Verification Correctness.Runtime.Java Correctness.Runtime.TSString
open Check.Read hiding Lang
open Leanto.Backend.Dyn Leanto.Backend.Java.Model

/-! ## Lists -/

theorem ofItems_of : ∀ {l : Val} {vs}, items l = some vs → l = ofItems vs := by
  intro l vs h
  fun_induction items l generalizing vs with
  | case1 => cases h; rfl
  | case2 h' t ih => obtain ⟨us, h1, rfl⟩ := Option.map_eq_some_iff.1 h; rw [ih h1]; rfl
  | case3 => cases h
theorem ofItems_append (vs us : List Val) (r : Val) : ofItems (vs ++ us) r = ofItems vs (ofItems us r) := by simp [ofItems]

/- source: Leanto/Backend/Java/Rt.java
  public static <A> List<A> listOf(Array<A> xs) {
    List<A> r = null;
    for (int i = xs.size() - 1; i >= 0; i--) r = new List<>(xs.get(i), r);
    return r;
  }
-/
/-- The loop, where `i` elements are left: the last of them goes on the front. -/
def rt_listOf_loop (xs : List Val) : Nat → Val → Option Val
  | 0, r => some r
  | i + 1, r => (xs[i]?).bind fun x => rt_listOf_loop xs i (cons x r)
def rt_listOf (xs : List Val) : Option Val := rt_listOf_loop xs xs.length .nil
theorem listOf_loop (xs : List Val) : ∀ i r, i ≤ xs.length → rt_listOf_loop xs i r = some (ofItems (xs.take i) r)
  | 0, r, _ => by simp [rt_listOf_loop, ofItems]
  | i + 1, r, h => by
    rw [rt_listOf_loop, List.getElem?_eq_getElem (by omega), Option.bind_some, listOf_loop xs i _ (by omega), List.take_succ_eq_append_getElem (by omega), ofItems_append]; rfl
theorem listOf (xs : List Val) : fn "Rt.listOf" [.tup xs] = rt_listOf xs := by rw [rt_listOf, listOf_loop xs _ _ (Nat.le_refl _), List.take_length]; rfl

/- source: Leanto/Backend/Java/Rt.java
  public static <A> Array<A> array(List<A> l) {
    int n = 0;
    for (List<A> t = l; t != null; t = t.tail) n++;
    Object[] r = new Object[n];
    n = 0;
    for (; l != null; l = l.tail) r[n++] = l.head;
    return new Array<>(r);
  }
-/
/-- The first loop: how many there are. -/
def rt_array_count : Val → Option Nat
  | .nil => some 0
  | .data "Rt.List" [("head", _), ("tail", t)] => (rt_array_count t).map (· + 1)
  | _ => none
/-- The second, which has filled `n`. -/
def rt_array_fill (r : List Val) (n : Nat) : Val → Option (List Val)
  | .nil => some r
  | .data "Rt.List" [("head", h), ("tail", t)] => rt_array_fill (r.set n h) (n + 1) t
  | _ => none
def rt_array (l : Val) : Option (List Val) := (rt_array_count l).bind fun n => rt_array_fill (List.replicate n .nil) 0 l
theorem array_count : ∀ vs : List Val, rt_array_count (ofItems vs) = some vs.length
  | [] => rfl
  | v :: vs => by show rt_array_count (cons v (ofItems vs)) = _; rw [cons, rt_array_count, array_count vs]; rfl
theorem array_fill : ∀ (vs r : List Val), rt_array_fill (r ++ List.replicate vs.length .nil) r.length (ofItems vs) = some (r ++ vs)
  | [], r => by simp [ofItems, rt_array_fill]
  | v :: vs, r => by
    show rt_array_fill _ _ (cons v (ofItems vs)) = _
    have := array_fill vs (r ++ [v])
    rw [cons, rt_array_fill]
    simpa [List.replicate_succ, List.set_append] using this
theorem array {l v : Val} (h : fn "Rt.array" [l] = some v) : (rt_array l).map Val.tup = some v := by
  obtain ⟨vs, h1, rfl⟩ := Option.map_eq_some_iff.1 (show (items l).map Val.tup = _ from h)
  rw [ofItems_of h1, rt_array, array_count, Option.bind_some]
  have := array_fill vs []
  simp only [List.nil_append, List.length_nil] at this
  rw [this]; rfl

/- source: Leanto/Backend/Java/Rt.java
  public static <A> List<A> reverse(List<A> l) {
    return reverseOnto(l, null);
  }

  /** `l` backwards, then `rest`. */
  public static <A> List<A> reverseOnto(List<A> l, List<A> rest) {
    for (; l != null; l = l.tail) rest = new List<>(l.head, rest);
    return rest;
  }
-/
def rt_reverseOnto (r : Val) : Val → Option Val
  | .nil => some r
  | .data "Rt.List" [("head", h), ("tail", t)] => rt_reverseOnto (cons h r) t
  | _ => none
theorem reverse_loop : ∀ (vs : List Val) (r : Val), rt_reverseOnto r (ofItems vs) = some (ofItems vs.reverse r)
  | [], r => rfl
  | v :: vs, r => by show rt_reverseOnto r (cons v (ofItems vs)) = _; rw [cons, rt_reverseOnto, reverse_loop vs, List.reverse_cons, ofItems_append]; rfl
theorem reverse {l v : Val} (h : fn "Rt.reverse" [l] = some v) : rt_reverseOnto .nil l = some v := by
  obtain ⟨vs, h1, rfl⟩ := Option.map_eq_some_iff.1 (show (items l).map (fun vs => ofItems vs.reverse) = _ from h)
  rw [ofItems_of h1, reverse_loop]
theorem reverseOnto {l r v : Val} (h : fn "Rt.reverseOnto" [l, r] = some v) : rt_reverseOnto r l = some v := by
  obtain ⟨vs, h1, rfl⟩ := Option.map_eq_some_iff.1 (show (items l).map (fun vs => ofItems vs.reverse r) = _ from h)
  rw [ofItems_of h1, reverse_loop]

/-! ## Arrays

`Arrays.copyOf(xs, n)` with more than there are: the others are `null`. -/

/- source: Leanto/Backend/Java/Rt.java
  public static <A> Array<A> set(Array<A> xs, BigInteger i, A x) {
    Object[] r = xs.xs.clone();
    r[i.intValue()] = x;
    return new Array<>(r);
  }

  public static <A> Array<A> push(Array<A> xs, A x) {
    Object[] r = Arrays.copyOf(xs.xs, xs.xs.length + 1);
    r[xs.xs.length] = x;
    return new Array<>(r);
  }
-/
/-- An index that is outside throws. -/
def store (r : List Val) (i : Int) (x : Val) : Option (List Val) := if 0 ≤ i ∧ i < r.length then some (r.set i.toNat x) else none
def copyOf (xs : List Val) (n : Nat) : List Val := xs.take n ++ List.replicate (n - xs.length) .nil
theorem set {xs : List Val} {i : Int} {x v : Val} (h : fn "Rt.set" [.tup xs, .int i, x] = some v) : (store xs i x).map Val.tup = some v := by
  replace h : (if 0 ≤ i ∧ i.toNat < xs.length then some (Val.tup (xs.set i.toNat x)) else none) = some v := h
  split at h <;> cases h
  rw [store, ite_eq_left ⟨by omega, by omega⟩]; rfl
def rt_push (xs : List Val) (x : Val) : Option (List Val) := store (copyOf xs (xs.length + 1)) xs.length x
theorem push (xs : List Val) (x : Val) : fn "Rt.push" [.tup xs, x] = (rt_push xs x).map Val.tup := by
  have e : copyOf xs (xs.length + 1) = xs ++ [.nil] := by simp [copyOf, List.take_of_length_le, show xs.length + 1 - xs.length = 1 by omega]
  rw [rt_push, e, store, ite_eq_left ⟨by omega, by simp; omega⟩, Int.toNat_natCast]
  simp [List.set_append]; rfl

/- source: Leanto/Backend/Java/Rt.java
  public static <A> Array<A> append(Array<A> xs, Array<A> ys) {
    Object[] r = Arrays.copyOf(xs.xs, xs.xs.length + ys.xs.length);
    System.arraycopy(ys.xs, 0, r, xs.xs.length, ys.xs.length);
    return new Array<>(r);
  }

  /** From `i` up to `j`, or to the end. */
  public static <A> Array<A> slice(Array<A> xs, BigInteger i, BigInteger j) {
    int n = xs.xs.length;
    int b = index(j, n);
    return new Array<>(Arrays.copyOfRange(xs.xs, Math.min(index(i, n), b), b));
  }

  private static int index(BigInteger i, int n) {
    return i.bitLength() < 32 ? Math.min(i.intValue(), n) : n;
  }
-/
/-- `System.arraycopy(ys, 0, r, n, ys.length)` -/
def arraycopy (ys r : List Val) (n : Nat) : List Val := r.take n ++ ys ++ r.drop (n + ys.length)
def rt_append (xs ys : List Val) : List Val := arraycopy ys (copyOf xs (xs.length + ys.length)) xs.length
theorem append (xs ys : List Val) : fn "Rt.append" [.tup xs, .tup ys] = some (.tup (rt_append xs ys)) := by
  have e : copyOf xs (xs.length + ys.length) = xs ++ List.replicate ys.length .nil := by rw [copyOf, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
  rw [rt_append, e, arraycopy]; simp; rfl
/-- `i.bitLength()`, of a number that isn't negative: the least `k` for which `i < 2 ^ k`. -/
def bitLength (n : Nat) : Nat := if n = 0 then 0 else n.log2 + 1
theorem bits_le (n k : Nat) : bitLength n ≤ k ↔ n < 2 ^ k := by
  unfold bitLength; split
  · rename_i h; subst h; simp [Nat.pow_pos]
  · rename_i h; rw [Nat.add_one_le_iff, Nat.log2_lt h]
/-- (`intValue` of fewer than 32 bits is the number.) -/
def rt_index (i n : Nat) : Nat := if bitLength i < 32 then min i n else n
theorem index_is {i n : Nat} (h : n < 2 ^ 31) : rt_index i n = min i n := by
  unfold rt_index; split
  · rfl
  · rename_i hb; have : ¬ i < 2 ^ 31 := fun h => hb (by have := (bits_le i 31).2 h; omega)
    omega
/-- `Arrays.copyOfRange(xs, a, b)` -/
def rt_slice (xs : List Val) (i j : Nat) : List Val :=
  let n := xs.length; let b := rt_index j n; let a := min (rt_index i n) b
  (xs.drop a).take (b - a)
theorem slice {xs : List Val} {i j : Int} {v : Val} (hn : xs.length < 2 ^ 31) (h : fn "Rt.slice" [.tup xs, .int i, .int j] = some v) : some (.tup (rt_slice xs i.toNat j.toNat)) = some v := by
  replace h : (if 0 ≤ i ∧ 0 ≤ j then some (Val.tup ((xs.drop i.toNat).take (j.toNat - i.toNat))) else none) = some v := h
  split at h <;> cases h
  congr 2
  unfold rt_slice; dsimp only; rw [index_is hn, index_is hn]
  generalize i.toNat = i; generalize j.toNat = j
  by_cases h1 : i < j ∧ i < xs.length
  · rw [show min (min i xs.length) (min j xs.length) = i by omega]
    by_cases h2 : j ≤ xs.length
    · rw [show min j xs.length = j by omega]
    · rw [show min j xs.length = xs.length by omega, List.take_of_length_le (by simp), List.take_of_length_le (by simp; omega)]
  · rw [show min j xs.length - min (min i xs.length) (min j xs.length) = 0 by omega, List.take_zero]
    by_cases h2 : i < j
    · rw [List.drop_eq_nil_of_le (by omega)]; simp
    · rw [show j - i = 0 by omega, List.take_zero]
/- source: Leanto/Backend/Java/Rt.java
  public static <A> Array<A> empty() {
    return new Array<>(new Object[0]);
  }
-/
theorem empty : fn "Rt.empty" [] = some (.tup (List.replicate 0 .nil)) := rfl

/-! ## Numbers -/

/- source: Leanto/Backend/Java/Rt.java
  public static BigInteger intToNat(BigInteger a) {
    return a.signum() < 0 ? BigInteger.ZERO : a;
  }
-/
theorem intToNat (a : Int) : fn "Rt.intToNat" [.int a] = some (.int (if a < 0 then 0 else a)) := rfl
/- source: Leanto/Backend/Java/Rt.java
  private static final BigInteger TWO_64 = BigInteger.ONE.shiftLeft(64);
-/
/- source: Leanto/Backend/Java/Rt.java
  /** The number that the 64 bits of `a` are, without a sign. */
  public static BigInteger ofU64(long a) {
    BigInteger n = BigInteger.valueOf(a);
    return a < 0 ? n.add(TWO_64) : n;
  }
-/
def rt_ofU64 (n : Nat) : Int := let a := signed 64 n; if a < 0 then a + 2 ^ 64 else a
theorem ofU64 {n : Nat} (h : n < 2 ^ 64) : fn "Rt.ofU64" [.fix 64 n] = some (.int (rt_ofU64 n)) := by
  show some (Val.int n) = _
  congr 2; unfold rt_ofU64 signed; dsimp only; split <;> split <;> omega
/- source: Leanto/Backend/Java/Rt.java
  /** Not a character: the character 0. */
  public static int charOfNat(BigInteger n) {
    if (n.bitLength() > 21) return 0;
    int c = n.intValue();
    return isChar(c) ? c : 0;
  }

  private static boolean isChar(int c) {
    return 0 <= c && c < 0xD800 || 0xDFFF < c && c <= 0x10FFFF;
  }
-/
def rt_isChar (c : Int) : Bool := decide (0 ≤ c) && decide (c < 0xD800) || decide (0xDFFF < c) && decide (c ≤ 0x10FFFF)
def rt_charOfNat (n : Nat) : Nat := if bitLength n > 21 then 0 else if rt_isChar n then n else 0
theorem charOfNat (n : Nat) : fn "Rt.charOfNat" [.int n] = some (.fix 32 (rt_charOfNat n)) := by
  show (if (0 : Int) ≤ n then some (Val.fix 32 (Java.charOfNat (n : Int).toNat)) else none) = _
  rw [ite_eq_left (by omega), Int.toNat_natCast]
  congr 2
  have hb : bitLength n > 21 ↔ 2 ^ 21 ≤ n := by have := bits_le n 21; omega
  unfold rt_charOfNat Java.charOfNat rt_isChar
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hb]
  split <;> split <;> (try split) <;> omega

/-! ## Strings

`.str s` is the units of its characters, `enc s.toList`. -/

/- source: Leanto/Backend/Java/Rt.java
  /** `a < b`, character by character; `compareTo` would go by UTF-16 units. */
  public static boolean strLt(String a, String b) {
    int i = 0;
    int j = 0;
    while (i < a.length() && j < b.length()) {
      int c = a.codePointAt(i);
      int d = b.codePointAt(j);
      if (c != d) return c < d;
      i += Character.charCount(c);
      j += Character.charCount(d);
    }
    return i >= a.length() && j < b.length();
  }
-/
/-- The loop is TypeScript's: `codePointAt` is the same, and `charCount` is 2 above 0xffff. -/
theorem strLt (a b : String) : fn "Rt.strLt" [.str a, .str b] = some (.bool (stringLt (enc a.toList) (enc b.toList))) := by
  show some (Val.bool (Go.runeLt a.toList b.toList)) = _
  rw [stringLt_correct, Go.runeLt_eq]; congr 2
  exact decide_eq_decide.2 (by rw [String.lt_iff]; simp)
/- source: Leanto/Backend/Java/Rt.java
  /** A string's characters. */
  public static List<Integer> chars(String s) {
    List<Integer> r = null;
    int c;
    for (int i = s.length(); i > 0; i -= Character.charCount(c)) {
      c = s.codePointBefore(i);
      r = new List<>(c, r);
    }
    return r;
  }
-/
/-- `s.codePointBefore(i)`: a trail surrogate after a lead surrogate is the pair's code point; any other unit is itself. -/
def codePointBefore (A : Units) (i : Nat) : Nat :=
  let y := A[i - 1]!; let x := A[i - 2]!
  if 0xDC00 ≤ y ∧ y ≤ 0xDFFF ∧ 2 ≤ i ∧ 0xD800 ≤ x ∧ x ≤ 0xDBFF then (x - 0xD800) * 0x400 + (y - 0xDC00) + 0x10000 else y
def charCount (c : Nat) : Nat := if 0xFFFF < c then 2 else 1
def rt_chars_loop (A : Units) (i : Nat) (r : Val) : Val :=
  if h : 0 < i then let c := codePointBefore A i; rt_chars_loop A (i - charCount c) (cons (.fix 32 c) r) else r
termination_by i
decreasing_by unfold charCount; split <;> omega
def rt_chars (A : Units) : Val := rt_chars_loop A A.length .nil
theorem before_enc (c : Char) (P S : Units) : codePointBefore (P ++ encCP c.val.toNat ++ S) (P.length + (encCP c.val.toNat).length) = c.val.toNat := by
  have hv := char_valid c
  generalize c.val.toNat = n at hv ⊢
  unfold encCP; split
  · rename_i h
    have e1 : (P ++ [n] ++ S)[P.length + [n].length - 1]! = n := by simp
    unfold codePointBefore; dsimp only
    rw [e1, ite_eq_right (by omega)]
  · rename_i h
    have e1 : (P ++ [0xD800 + (n - 0x10000) / 0x400, 0xDC00 + (n - 0x10000) % 0x400] ++ S)[P.length + [0xD800 + (n - 0x10000) / 0x400, 0xDC00 + (n - 0x10000) % 0x400].length - 1]! = 0xDC00 + (n - 0x10000) % 0x400 := by simp
    have e2 : (P ++ [0xD800 + (n - 0x10000) / 0x400, 0xDC00 + (n - 0x10000) % 0x400] ++ S)[P.length + [0xD800 + (n - 0x10000) / 0x400, 0xDC00 + (n - 0x10000) % 0x400].length - 2]! = 0xD800 + (n - 0x10000) / 0x400 := by simp
    unfold codePointBefore; dsimp only
    rw [e1, e2, ite_eq_left (by simp only [List.length_cons, List.length_nil]; omega)]; omega
theorem chars_loop : ∀ (zs : List Char) (S : Units) (r : Val), rt_chars_loop (enc zs.reverse ++ S) (enc zs.reverse).length r = ofItems (zs.reverse.map fun c => .fix 32 c.toNat) r
  | [], S, r => by rw [rt_chars_loop]; simp [enc, ofItems]
  | c :: zs, S, r => by
    have e : enc (c :: zs).reverse = enc zs.reverse ++ encCP c.val.toNat := by simp [enc]
    have l := encCP_length c.val.toNat
    rw [rt_chars_loop, dif_pos (by rw [e, List.length_append, l]; split <;> omega)]
    dsimp only
    rw [e, List.length_append, before_enc, show charCount c.val.toNat = (encCP c.val.toNat).length from l.symm, Nat.add_sub_cancel, List.append_assoc, chars_loop zs]
    rw [List.reverse_cons, List.map_append, ofItems_append]; rfl
theorem chars (s : String) : fn "Rt.chars" [.str s] = some (rt_chars (enc s.toList)) := by
  have := chars_loop s.toList.reverse [] .nil
  rw [List.reverse_reverse, List.append_nil] at this
  rw [rt_chars, this]; rfl
/- source: Leanto/Backend/Java/Rt.java
  public static String string(List<Integer> l) {
    StringBuilder b = new StringBuilder();
    for (; l != null; l = l.tail) b.appendCodePoint(l.head);
    return b.toString();
  }
-/
/-- `appendCodePoint` throws for what is none. -/
def rt_string (b : Units) : Val → Option Units
  | .nil => some b
  | .data "Rt.List" [("head", .fix 32 c), ("tail", t)] => if c ≤ 0x10FFFF then rt_string (b ++ encCP c) t else none
  | _ => none
theorem string_loop : ∀ {vs ns}, chars? vs = some ns → ∀ b, rt_string b (ofItems vs) = some (b ++ enc (ns.map Char.ofNat))
  | [], _, h, b => by cases h; simp [ofItems, rt_string, enc]
  | v :: vs, _, h, b => by
    unfold chars? at h; split at h
    · rename_i e; cases e
    · rename_i n _ e; cases e
      split at h
      case isFalse => cases h
      rename_i hv
      obtain ⟨us, h', rfl⟩ := Option.map_eq_some_iff.1 h
      show rt_string b (cons (.fix 32 n) (ofItems vs)) = _
      rw [cons, rt_string, ite_eq_left (by rcases hv with hv | hv <;> omega), string_loop h', List.map_cons, enc_cons, ofNat_val_valid n hv, List.append_assoc]
    · cases h
theorem string {l v : Val} (h : fn "Rt.string" [l] = some v) : ∃ s, v = .str s ∧ rt_string [] l = some (enc s.toList) := by
  obtain ⟨vs, h1, h⟩ := Option.bind_eq_some_iff.1 (show (items l).bind _ = _ from h)
  obtain ⟨ns, h2, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨_, rfl, by rw [ofItems_of h1, string_loop h2]; simp⟩

/-! ## Checks -/

/- source: Leanto/Backend/Java/Rt.java
  public static boolean badNat(BigInteger x) {
    return x == null || x.signum() < 0;
  }

  public static boolean badChar(Integer x) {
    return x == null || !isChar(x);
  }
-/
def rt_badNat : Val → Option Val | .nil => some (.bool true) | .int x => some (.bool (decide (x < 0))) | _ => none
theorem badNat (x : Val) : fn "Rt.badNat" [x] = rt_badNat x := by cases x <;> rfl
theorem isChar_is {n : Nat} (h : n < 2 ^ 32) : rt_isChar (signed 32 n) = decide n.isValidChar := by
  rw [Bool.eq_iff_iff]; unfold rt_isChar signed Nat.isValidChar
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  split <;> omega
theorem badChar {n : Nat} (h : n < 2 ^ 32) : fn "Rt.badChar" [.fix 32 n] = some (.bool !(rt_isChar (signed 32 n))) := by rw [isChar_is h]; rfl
/- source: Leanto/Backend/Java/Rt.java
  /** `null`, or a string with half of a surrogate pair. */
  public static boolean badString(String x) {
    if (x == null) return true;
    for (int i = 0; i < x.length(); i++) {
      char c = x.charAt(i);
      if (!Character.isSurrogate(c)) continue;
      if (!Character.isHighSurrogate(c) || ++i == x.length() || !Character.isLowSurrogate(x.charAt(i))) return true;
    }
    return false;
  }
-/
/-- The loop, over the units that are left. -/
def rt_badString : Units → Bool
  | [] => false
  | c :: r => if !(decide (0xD800 ≤ c) && decide (c ≤ 0xDFFF)) then rt_badString r else if !(decide (0xD800 ≤ c) && decide (c ≤ 0xDBFF)) then true else match r with
    | [] => true
    | d :: r => if !(decide (0xDC00 ≤ d) && decide (d ≤ 0xDFFF)) then true else rt_badString r
theorem badString_enc : ∀ cs : List Char, rt_badString (enc cs) = false
  | [] => rfl
  | c :: cs => by
    have hv := char_valid c
    rw [enc_cons]
    generalize c.val.toNat = n at hv ⊢
    unfold encCP; split
    · rename_i h
      show rt_badString (n :: enc cs) = false
      rw [rt_badString.eq_def]; dsimp only; rw [ite_eq_left (by simp; omega)]; exact badString_enc cs
    · show rt_badString (_ :: _ :: enc cs) = false
      rw [rt_badString.eq_def]; dsimp only
      rw [ite_eq_right (by simp; omega), ite_eq_right (by simp; omega)]
      rw [ite_eq_right (by simp; omega)]; exact badString_enc cs
theorem badString (s : String) : fn "Rt.badString" [.str s] = some (.bool (rt_badString (enc s.toList))) := by rw [badString_enc]; rfl

/-- What the model has of a function that is given the check `f`. -/
def given (g : String) (f : Val → Option Val) (x : Val) : Option Val := (parts g x).bind fun us => (us.mapM f).bind (javaDy.whole g x)
/-- `if (bad.test(x)) return true;`, and then the others. -/
def anyBad (f : Val → Option Val) : List Val → Option Bool
  | [] => some false
  | x :: xs => match f x with | some (.bool true) => some true | some (.bool false) => anyBad f xs | _ => none
theorem any_ok {f : Val → Option Val} : ∀ {xs rs bs}, xs.mapM f = some rs → bools? rs = some bs → anyBad f xs = some (bs.any id)
  | [], _, _, h, hb => by cases h; cases hb; rfl
  | x :: xs, _, _, h, hb => by
    rw [List.mapM_cons] at h
    obtain ⟨y, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ys, h2, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    obtain ⟨b, rfl⟩ : ∃ b, y = .bool b := by cases y <;> first | exact ⟨_, rfl⟩ | cases hb
    obtain ⟨bs, h3, rfl⟩ := Option.map_eq_some_iff.1 (show (bools? ys).map (b :: ·) = _ from hb)
    rw [anyBad, h1]; cases b
    · have := any_ok h2 h3; exact this
    · rfl
theorem given_some {g f x v} (h : given g f x = some v) : ∃ (us : List Val) (bs : List Bool), parts g x = some us ∧ anyBad f us = some (bs.any id) ∧ whole g x (bs.map Val.bool) = some v := by
  obtain ⟨us, h1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨rs, h2, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨bs, h3, h'⟩ := Option.bind_eq_some_iff.1 (show (bools? rs).bind _ = _ from h)
  have e : ∀ {rs : List Val} {bs : List Bool}, bools? rs = some bs → rs = bs.map Val.bool := by
    intro rs; induction rs with
    | nil => intro _ h; cases h; rfl
    | cons r rs ih =>
      intro _ h
      obtain ⟨b, rfl⟩ : ∃ b, r = .bool b := by cases r <;> first | exact ⟨_, rfl⟩ | cases h
      obtain ⟨_, h3, rfl⟩ := Option.map_eq_some_iff.1 (show (bools? rs).map (b :: ·) = _ from h); rw [ih h3]; rfl
  exact ⟨us, bs, h1, any_ok h2 h3, e h3 ▸ h⟩
theorem bools_of : ∀ bs : List Bool, bools? (bs.map Val.bool) = some bs | [] => rfl | b :: bs => by rw [List.map_cons, bools?, bools_of bs]; rfl
/- source: Leanto/Backend/Java/Rt.java
  public static <A> boolean badArray(Array<A> xs, Predicate<A> bad) {
    if (xs == null) return true;
    for (int i = 0; i < xs.size(); i++) if (bad.test(xs.get(i))) return true;
    return false;
  }
-/
def rt_badArray (f : Val → Option Val) : Val → Option Bool | .nil => some true | .tup xs => anyBad f xs | _ => none
theorem badArray {f x v} (h : given "Rt.badArray" f x = some v) : (rt_badArray f x).map Val.bool = some v := by
  obtain ⟨us, bs, h1, h2, h3⟩ := given_some h
  replace h3 : (bools? _).bind _ = some v := h3
  rw [bools_of, Option.bind_some] at h3
  cases x <;> cases h1
  · cases h2'' : bs <;> cases h3 <;> rfl
  · cases h3; rw [rt_badArray, h2]; rfl
/- source: Leanto/Backend/Java/Rt.java
  public static <A> boolean badList(List<A> l, Predicate<A> bad) {
    for (; l != null; l = l.tail) if (bad.test(l.head)) return true;
    return false;
  }
-/
def rt_badList (f : Val → Option Val) : Val → Option Bool
  | .nil => some false
  | .data "Rt.List" [("head", h), ("tail", t)] => match f h with | some (.bool true) => some true | some (.bool false) => rt_badList f t | _ => none
  | _ => none
theorem badList_loop {f} {x : Val} : ∀ {b}, (heads x).2 = true → anyBad f (heads x).1 = some b → rt_badList f x = some b := by
  fun_induction heads x with
  | case1 => intro b _ h; exact h
  | case2 h t ih =>
    intro b h1 h2
    rw [rt_badList]; rw [anyBad] at h2
    split at h2 <;> simp_all
  | case3 => intro _ h; cases h
theorem badList {f x v} (h : given "Rt.badList" f x = some v) : (rt_badList f x).map Val.bool = some v := by
  obtain ⟨us, bs, h1, h2, h3⟩ := given_some h
  replace h3 : (bools? _).bind _ = some v := h3
  rw [bools_of, Option.bind_some] at h3
  replace h3 : (if (heads x).2 then some (Val.bool (bs.any id)) else none) = some v := h3
  split at h3 <;> cases h3
  rename_i he
  cases (show some (heads x).1 = some us from h1)
  rw [badList_loop he h2]; rfl
/- source: Leanto/Backend/Java/Rt.java
  /** What a host function returned, refused where it is not of the type it should be. */
  public static <A> A hostResult(A v, Predicate<A> bad, String want) {
    if (bad.test(v)) throw refused("a callback's result", want, v);
    return v;
  }
-/
def rt_hostResult (f : Val → Option Val) (v : Val) : Option Val := match f v with | some (.bool false) => some v | _ => none
theorem hostResult {f x v} (h : given "Rt.hostResult" f x = some v) : rt_hostResult f x = some v := by
  obtain ⟨us, bs, h1, h2, h3⟩ := given_some h
  cases (show some [x] = some us from h1)
  replace h3 : (bools? _).bind _ = some v := h3
  rw [bools_of, Option.bind_some] at h3
  replace h3 : (if bs.any id then none else some x) = some v := h3
  split at h3 <;> cases h3
  rename_i hb
  rw [anyBad] at h2; rw [rt_hostResult]
  split at h2
  · rw [← Option.some.inj h2] at hb; exact absurd rfl hb
  · rename_i e; rw [e]
  · cases h2
/- source: Leanto/Backend/Java/Rt.java
    public static <A> Array<A> copyOf(Collection<? extends A> xs) {
      if (xs instanceof Array<?> a) return (Array<A>) a;
      return new Array<>(Arrays.copyOf(xs.toArray(), xs.size(), Object[].class));
    }
-/
theorem arrayCopyOf (xs : List Val) : fn "Rt.Array.copyOf" [.tup xs] = some (.tup (copyOf xs xs.length)) := by simp [copyOf, fn]
end Leanto.Backend.Java.Model.Runtime
