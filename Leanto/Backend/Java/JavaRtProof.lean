import Leanto.Backend.Java.JavaRt
/-!
# What the model says of Rt.java is what Rt.java does

JavaModel.lean says what each function of Rt.java gives (`fn`, `parts`, `whole`). Here, where it has a value, a call of the function that
was read from Rt.java returns that value: of arrays, strings and numbers that aren't too big for Java (`Fits`).
-/
namespace Leanto.Backend.Java.Rt
open Leanto.Backend.Dyn (Val Env clsVal)
open Leanto.Backend.Dyn.Rt
open Leanto.Backend.Java.Model (ofItems items signed cons heads bools?)
open Leanto.Backend.Java.Model.Runtime (bitLength bits_le)
open Correctness.Runtime.Java Correctness.Runtime.HostJava Correctness.Runtime.TSString
open Leanto.Verification
open Check.Read (X)

variable {mine : Bool} {h : Nat → List Val → Option Val}

/-- Of a size that Java has: an array and a string have fewer than 2 ^ 31 elements or units, and a number as many bits; an `int` and a
`long` have their own. -/
def Fits : Val → Prop | .tup vs => vs.length < 2147483648 | .str s => (enc s.toList).length < 2147483648 | .int i => bitLength i.natAbs < 2147483648 | .fix w n => n < 2 ^ w | _ => True

/-! ## Where the names are -/

theorem at_natSub : rt.find? (·.name == "natSub") = some (java_rt_function "natSub") := by rfl
theorem at_natDiv : rt.find? (·.name == "natDiv") = some (java_rt_function "natDiv") := by rfl
theorem at_natMod : rt.find? (·.name == "natMod") = some (java_rt_function "natMod") := by rfl
theorem at_intDiv : rt.find? (·.name == "intDiv") = some (java_rt_function "intDiv") := by rfl
theorem at_intMod : rt.find? (·.name == "intMod") = some (java_rt_function "intMod") := by rfl
theorem at_intToNat : rt.find? (·.name == "intToNat") = some (java_rt_function "intToNat") := by rfl
theorem at_ofU64 : rt.find? (·.name == "ofU64") = some (java_rt_function "ofU64") := by rfl
theorem at_charOfNat : rt.find? (·.name == "charOfNat") = some (java_rt_function "charOfNat") := by rfl
theorem at_isChar : rt.find? (·.name == "isChar") = some (java_rt_function "isChar") := by rfl
theorem at_strLt : rt.find? (·.name == "strLt") = some (java_rt_function "strLt") := by rfl
theorem at_chars : rt.find? (·.name == "chars") = some (java_rt_function "chars") := by rfl
theorem at_string : rt.find? (·.name == "string") = some (java_rt_function "string") := by rfl
theorem at_empty : rt.find? (·.name == "empty") = some (java_rt_function "empty") := by rfl
theorem at_set : rt.find? (·.name == "set") = some (java_rt_function "set") := by rfl
theorem at_push : rt.find? (·.name == "push") = some (java_rt_function "push") := by rfl
theorem at_append : rt.find? (·.name == "append") = some (java_rt_function "append") := by rfl
theorem at_slice : rt.find? (·.name == "slice") = some (java_rt_function "slice") := by rfl
theorem at_index : rt.find? (·.name == "index") = some (java_rt_function "index") := by rfl
theorem at_array : rt.find? (·.name == "array") = some (java_rt_function "array") := by rfl
theorem at_listOf : rt.find? (·.name == "listOf") = some (java_rt_function "listOf") := by rfl
theorem at_reverse : rt.find? (·.name == "reverse") = some (java_rt_function "reverse") := by rfl
theorem at_reverseOnto : rt.find? (·.name == "reverseOnto") = some (java_rt_function "reverseOnto") := by rfl
theorem at_badNat : rt.find? (·.name == "badNat") = some (java_rt_function "badNat") := by rfl
theorem at_badChar : rt.find? (·.name == "badChar") = some (java_rt_function "badChar") := by rfl
theorem at_badString : rt.find? (·.name == "badString") = some (java_rt_function "badString") := by rfl
theorem at_badArray : rt.find? (·.name == "badArray") = some (java_rt_function "badArray") := by rfl
theorem at_badList : rt.find? (·.name == "badList") = some (java_rt_function "badList") := by rfl
theorem at_hostResult : rt.find? (·.name == "hostResult") = some (java_rt_function "hostResult") := by rfl
theorem at_copyOf : rt.find? (·.name == "Array.copyOf") = some (java_rt_function "Array.copyOf") := by rfl
/-- What isn't a function of Rt.java is Java's. -/
theorem not_ours : rt.find? (·.name == "BigInteger.valueOf") = none ∧ rt.find? (·.name == "Character.charCount") = none ∧ rt.find? (·.name == "Character.isSurrogate") = none ∧
    rt.find? (·.name == "Character.isHighSurrogate") = none ∧ rt.find? (·.name == "Character.isLowSurrogate") = none ∧ rt.find? (·.name == "new Object[]") = none ∧ rt.find? (·.name == "new StringBuilder") = none ∧
    rt.find? (·.name == "Math.min") = none ∧ rt.find? (·.name == "Arrays.copyOf") = none ∧ rt.find? (·.name == "Arrays.copyOfRange") = none ∧ rt.find? (·.name == "System.arraycopy") = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl
theorem new_list (a b : Val) : new "Rt.List" [a, b] = some (cons a b) := by rfl
attribute [local irreducible] rt

/-! ## Numbers of 32 bits -/

theorem s32 {n : Nat} (hn : n < 2147483648) : signed 32 n = n := ite_eq_left hn
theorem int32 {k : Nat} (hk : k < 2147483648) : Model.int k "" = some (.fix 32 k) := by unfold Model.int; rw [ite_eq_left rfl, ite_eq_left hk]
theorem isInt {k : Nat} (hk : k < 2147483648) : int? k = some (.fix 32 k) := ite_eq_left hk
theorem isAt {k : Nat} (hk : k < 2147483648) : at? (.fix 32 k) = some k := ite_eq_left hk
theorem add32 {a b : Nat} (hs : a + b < 4294967296) : binop "+" (.fix 32 a) (.fix 32 b) = some (.fix 32 (a + b)) := by
  show some (Val.fix 32 ((a + b) % 2 ^ 32)) = _; rw [Nat.mod_eq_of_lt hs]
theorem sub32 {a b : Nat} (hb : b ≤ a) (ha : a < 4294967296) : binop "-" (.fix 32 a) (.fix 32 b) = some (.fix 32 (a - b)) := by
  show some (Val.fix 32 (((a : Int) - b) % 2 ^ 32).toNat) = _; congr 2; omega
theorem lt32 (a b : Nat) : binop "<" (.fix 32 a) (.fix 32 b) = some (.bool (decide (signed 32 a < signed 32 b))) := rfl
theorem le32 (a b : Nat) : binop "<=" (.fix 32 a) (.fix 32 b) = some (.bool (decide (signed 32 a ≤ signed 32 b))) := rfl
theorem gt32 (a b : Nat) : binop ">" (.fix 32 a) (.fix 32 b) = some (.bool (decide (signed 32 b < signed 32 a))) := rfl
theorem ge32 (a b : Nat) : binop ">=" (.fix 32 a) (.fix 32 b) = some (.bool (decide (signed 32 b ≤ signed 32 a))) := rfl
theorem eq32 (a b : Nat) : binop "==" (.fix 32 a) (.fix 32 b) = some (.bool (decide (a = b))) := rfl
theorem ne32 (a b : Nat) : binop "!=" (.fix 32 a) (.fix 32 b) = some (.bool !(decide (a = b))) := rfl
theorem low32 {n : Nat} (hn : n < 4294967296) : ((n : Int) % 4294967296).toNat = n := by omega
theorem sign_eq (i : Int) : (binop "==" (Model.sign i) (.fix 32 0)) = some (.bool (decide (i = 0))) := by
  unfold Model.sign; rw [eq32]; congr 3; split <;> (try split) <;> simp <;> omega
theorem sign_gt (i : Int) : (binop ">" (Model.sign i) (.fix 32 0)) = some (.bool (decide (0 < i))) := by
  unfold Model.sign; rw [gt32, s32 (by omega)]; congr 3; unfold signed; split <;> (try split) <;> simp <;> omega
theorem sign_lt (i : Int) : (binop "<" (Model.sign i) (.fix 32 0)) = some (.bool (decide (i < 0))) := by
  unfold Model.sign; rw [lt32, s32 (n := 0) (by omega)]; congr 3; unfold signed; split <;> (try split) <;> simp <;> omega
theorem sign_ge (i : Int) : (binop ">=" (Model.sign i) (.fix 32 0)) = some (.bool (decide (0 ≤ i))) := by
  unfold Model.sign; rw [ge32, s32 (n := 0) (by omega)]; congr 3; unfold signed; split <;> (try split) <;> simp <;> omega

/-- What running code asks for: each form of it, one step of fuel at a time. -/
macro "runs" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| simp [call, vars, run, step, eval, evals, apply, andThen, ok, rtMod, List.lookup, global, Model.global,
  field, method, Model.unop, Dyn.isNil, new_list, setIn, pushIn, builtin, not_ours, int32, isInt, isAt, clsVal, $ts,*])
/-- `runs` of one call, where what it calls is known: that isn't opened. -/
macro "runs1" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (rw [call]; simp [vars, run, step, eval, evals, apply, andThen, ok, rtMod, List.lookup, global, Model.global,
  field, method, Model.unop, Dyn.isNil, new_list, setIn, pushIn, builtin, not_ours, int32, isInt, isAt, clsVal, $ts,*]))

/-- `runs`, where Java's own functions aren't opened. -/
macro "opens" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| simp [call, vars, run, step, eval, evals, apply, andThen, ok, rtMod, List.lookup, global, Model.global,
  field, method, Model.unop, Dyn.isNil, not_ours, int32, isInt, isAt, $ts,*])

/-! ## Numbers -/

theorem natSub_is (a b : Int) : Returns (rtMod mine h) "natSub" [.int a, .int b] (.int (natSub a b)) := ⟨20, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have x : (0 < a - b) = (b < a) := propext (by omega)
  by_cases e : b < a <;> runs [at_natSub, natSub, sign_gt, x, e]⟩
theorem bits63 (a : Int) (ha : 0 ≤ a) : (signed 32 (bitLength a.toNat) < 64) = (a < 9223372036854775808) ∨ ¬ bitLength a.toNat < 2147483648 := by
  by_cases hf : bitLength a.toNat < 2147483648
  · left; rw [s32 hf]; have := bits_le a.toNat 63; apply propext; omega
  · exact .inr hf
theorem s64 {a : Int} (h0 : 0 ≤ a) (h1 : a < 9223372036854775808) : signed 64 (a % 18446744073709551616).toNat = a := by unfold signed; split <;> omega
theorem back64 {a : Int} (h0 : -9223372036854775808 ≤ a) (h1 : a < 9223372036854775808) : signed 64 (a % 18446744073709551616).toNat = a := by unfold signed; split <;> omega
theorem div64 {x y : Nat} (hy : signed 64 y ≠ 0) : binop "/" (.fix 64 x) (.fix 64 y) = some (.fix 64 ((signed 64 x).tdiv (signed 64 y) % 18446744073709551616).toNat) := by
  simp [binop, hy]
theorem mod64 {x y : Nat} (hy : signed 64 y ≠ 0) : binop "%" (.fix 64 x) (.fix 64 y) = some (.fix 64 ((signed 64 x).tmod (signed 64 y) % 18446744073709551616).toNat) := by
  simp [binop, hy]
theorem natDiv_is {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (fa : bitLength a.toNat < 2147483648) (fb : bitLength b.toNat < 2147483648) : Returns (rtMod mine h) "natDiv" [.int a, .int b] (.int (natDiv a b)) := ⟨20, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have x := (bits63 a ha).resolve_right (by omega)
  have y := (bits63 b hb).resolve_right (by omega)
  have z : signed 32 64 = 64 := rfl
  by_cases e : b = 0
  · runs [at_natDiv, natDiv, sign_eq, e]
  by_cases c : a < 9223372036854775808 <;> by_cases d : b < 9223372036854775808
  · have q : (a.tdiv b) = ((a.toNat / b.toNat : Nat) : Int) := by rw [Int.ofNat_tdiv, Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb]
    have q' := Nat.div_le_self a.toNat b.toNat
    generalize a.toNat / b.toNat = u at q q'
    have r : signed 64 ((a.tdiv b) % 18446744073709551616).toNat = a.tdiv b := back64 (by omega) (by omega)
    have r' : jdiv a b = a.tdiv b := jlong_of_range _ (by omega) (by omega)
    have w := div64 (x := (a % 18446744073709551616).toNat) (y := (b % 18446744073709551616).toNat) (by rw [s64 hb d]; exact e)
    rw [s64 ha c, s64 hb d] at w
    runs [at_natDiv, natDiv, sign_eq, e, ha, hb, fa, fb, lt32, x, y, z, c, d, w, r, r']
  all_goals runs [at_natDiv, natDiv, sign_eq, e, ha, hb, fa, fb, lt32, x, y, z, c, d]⟩
theorem natMod_is {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (fa : bitLength a.toNat < 2147483648) (fb : bitLength b.toNat < 2147483648) : Returns (rtMod mine h) "natMod" [.int a, .int b] (.int (natMod a b)) := ⟨20, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have x := (bits63 a ha).resolve_right (by omega)
  have y := (bits63 b hb).resolve_right (by omega)
  have z : signed 32 64 = 64 := rfl
  by_cases e : b = 0
  · runs [at_natMod, natMod, sign_eq, e]
  have p : 0 < b := by omega
  by_cases c : a < 9223372036854775808 <;> by_cases d : b < 9223372036854775808
  · have q : (a.tmod b) = ((a.toNat % b.toNat : Nat) : Int) := by rw [Int.ofNat_tmod, Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb]
    have q' := Nat.mod_le a.toNat b.toNat
    generalize a.toNat % b.toNat = u at q q'
    have r : signed 64 ((a.tmod b) % 18446744073709551616).toNat = a.tmod b := back64 (by omega) (by omega)
    have w := mod64 (x := (a % 18446744073709551616).toNat) (y := (b % 18446744073709551616).toNat) (by rw [s64 hb d]; exact e)
    rw [s64 ha c, s64 hb d] at w
    runs [at_natMod, natMod, sign_eq, e, ha, hb, fa, fb, lt32, x, y, z, c, d, w, r, jrem]
  all_goals runs [at_natMod, natMod, sign_eq, e, ha, hb, fa, fb, lt32, x, y, z, c, d, p]⟩
theorem intDiv_is (a b : Int) : Returns (rtMod mine h) "intDiv" [.int a, .int b] (.int (intDiv a b)) := ⟨20, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  by_cases e : b = 0
  · runs [at_intDiv, intDiv, sign_eq, e]
  by_cases c : 0 ≤ a.tmod b <;> by_cases d : 0 < b <;> runs [at_intDiv, intDiv, sign_eq, sign_ge, sign_gt, e, c, d]⟩
theorem intMod_is (a b : Int) : Returns (rtMod mine h) "intMod" [.int a, .int b] (.int (intMod a b)) := ⟨20, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  by_cases e : b = 0
  · runs [at_intMod, intMod, sign_eq, e]
  · have p : (0 : Int) < b.natAbs := by omega
    runs [at_intMod, intMod, sign_eq, e, p]⟩
theorem intToNat_is (a : Int) : Returns (rtMod mine h) "intToNat" [.int a] (.int (if a < 0 then 0 else a)) := ⟨20, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  by_cases e : a < 0 <;> runs [at_intToNat, sign_lt, e]⟩
theorem ofU64_is {k : Nat} (hk : k < 18446744073709551616) : Returns (rtMod mine h) "ofU64" [.fix 64 k] (.int k) := ⟨20, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have w : binop "<" (.fix 64 k) (.fix 32 0) = some (.bool (decide (signed 64 k < 0))) := rfl
  by_cases e : k < 9223372036854775808
  · have s : signed 64 k = k := ite_eq_left e
    have t : ¬ (k : Int) < 0 := by omega
    runs [at_ofU64, w, s, t]
  · have s : signed 64 k = (k : Int) - 18446744073709551616 := ite_eq_right e
    have t : (k : Int) - 18446744073709551616 < 0 := by omega
    runs [at_ofU64, w, s, t]⟩
theorem isChar_calls (c : Nat) (n : Nat) (hn : 20 ≤ n) : call n (rtMod mine h) "isChar" [.fix 32 c] = some (.ok (.bool (Model.Runtime.rt_isChar (signed 32 c)))) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z0 : signed 32 0 = 0 := rfl
  have z1 : signed 32 55296 = 55296 := rfl
  have z2 : signed 32 57343 = 57343 := rfl
  have z3 : signed 32 1114111 = 1114111 := rfl
  by_cases a : 0 ≤ signed 32 c <;> by_cases b : signed 32 c < 55296 <;> by_cases d : 57343 < signed 32 c <;> by_cases e : signed 32 c ≤ 1114111 <;>
    runs [at_isChar, Model.Runtime.rt_isChar, le32, lt32, z0, z1, z2, z3, a, b, d, e]
theorem charOfNat_is {i : Int} (hi : 0 ≤ i) (fi : bitLength i.toNat < 2147483648) : Returns (rtMod mine h) "charOfNat" [.int i] (.fix 32 (Java.charOfNat i.toNat)) := ⟨40, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have m := Model.Runtime.charOfNat i.toNat
  have m : Java.charOfNat i.toNat = Model.Runtime.rt_charOfNat i.toNat := by
    have m' : (if (0 : Int) ≤ i.toNat then some (Val.fix 32 (Java.charOfNat (i.toNat : Int).toNat)) else none) = _ := m
    rw [ite_eq_left (by omega), Int.toNat_natCast] at m'; injection m' with m'; injection m'
  rw [m, Model.Runtime.rt_charOfNat]
  have z : signed 32 21 = 21 := rfl
  by_cases b : 21 < bitLength i.toNat
  · have b' : (21 : Int) < bitLength i.toNat := by omega
    runs [at_charOfNat, hi, fi, gt32, z, s32 fi, b, b']
  · have b' : ¬ (21 : Int) < bitLength i.toNat := by omega
    have c := (bits_le i.toNat 21).1 (by omega)
    have a := isChar_calls (mine := mine) (h := h) i.toNat (n + 32) (by omega)
    have l : (i % 4294967296).toNat = i.toNat := by omega
    rw [rtMod, s32 (by omega)] at a
    cases d : Model.Runtime.rt_isChar i.toNat <;> rw [d] at a <;> runs1 [at_charOfNat, at_isChar, hi, fi, gt32, z, s32 fi, b, b', l, a, d]⟩

/-! ## Arrays -/

theorem empty_is : Returns (rtMod mine h) "empty" [] (.tup []) := ⟨20, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  runs [at_empty]⟩
theorem set_is {xs : List Val} {i : Int} (v : Val) (hi : 0 ≤ i ∧ i.toNat < xs.length) (fx : xs.length < 2147483648) : Returns (rtMod mine h) "set" [.tup xs, .int i, v] (.tup (xs.set i.toNat v)) := ⟨20, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have l : (i % 4294967296).toNat = i.toNat := by omega
  have m : i.toNat < 2147483648 := by omega
  have m' : i < xs.length := by omega
  runs [at_set, l, hi, m, m']⟩
theorem push_is {xs : List Val} (v : Val) (fx : xs.length + 1 < 2147483648) : Returns (rtMod mine h) "push" [.tup xs, v] (.tup (xs ++ [v])) := ⟨20, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e : Model.Runtime.copyOf xs (xs.length + 1) = xs ++ [.nil] := by simp [Model.Runtime.copyOf, List.take_of_length_le, show xs.length + 1 - xs.length = 1 by omega]
  have m : xs.length < 2147483648 := by omega
  have a : xs.length + 1 < 4294967296 := by omega
  runs [at_push, add32 a, e, fx, m, List.set_append]⟩
theorem append_is {xs ys : List Val} (fx : xs.length + ys.length < 2147483648) : Returns (rtMod mine h) "append" [.tup xs, .tup ys] (.tup (xs ++ ys)) := ⟨20, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e : Model.Runtime.copyOf xs (xs.length + ys.length) = xs ++ List.replicate ys.length .nil := by rw [Model.Runtime.copyOf, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
  have m : xs.length < 2147483648 := by omega
  have m' : ys.length < 2147483648 := by omega
  have a : xs.length + ys.length < 4294967296 := by omega
  runs [at_append, add32 a, e, fx, m, m', Model.Runtime.arraycopy]⟩
theorem index_calls {i : Int} {k : Nat} (hi : 0 ≤ i) (fi : bitLength i.toNat < 2147483648) (fk : k < 2147483648) (n : Nat) (hn : 20 ≤ n) : call n (rtMod mine h) "index" [.int i, .fix 32 k] = some (.ok (.fix 32 (min i.toNat k))) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z : signed 32 32 = 32 := rfl
  have b := bits_le i.toNat 31
  by_cases c : i.toNat < 2147483648
  · have c' : (bitLength i.toNat : Int) < 32 := by omega
    have l : (i % 4294967296).toNat = i.toNat := by omega
    runs [at_index, hi, fi, lt32, z, s32 fi, c', l, c, fk]
  · have c' : ¬ (bitLength i.toNat : Int) < 32 := by omega
    have m : min i.toNat k = k := by omega
    runs [at_index, hi, fi, lt32, z, s32 fi, c', m]
theorem slice_is {xs : List Val} {i j : Int} (hi : 0 ≤ i ∧ 0 ≤ j) (fi : bitLength i.toNat < 2147483648) (fj : bitLength j.toNat < 2147483648) (fx : xs.length < 2147483648) :
    Returns (rtMod mine h) "slice" [.tup xs, .int i, .int j] (.tup ((xs.drop i.toNat).take (j.toNat - i.toNat))) := ⟨40, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have m := Model.Runtime.slice (xs := xs) (i := i) (j := j) (v := .tup ((xs.drop i.toNat).take (j.toNat - i.toNat))) fx (by simp [Model.fn, hi])
  have m := Option.some.inj m
  rw [Model.Runtime.rt_slice, Model.Runtime.index_is fx, Model.Runtime.index_is fx] at m
  rw [← m]; clear m
  have a := fun n hn => index_calls (mine := mine) (h := h) hi.1 fi fx n hn
  have b := fun n hn => index_calls (mine := mine) (h := h) hi.2 fj fx n hn
  have a1 := a (n + 30) (by omega)
  have a2 := a (n + 31) (by omega)
  have a3 := a (n + 28) (by omega)
  have b1 := b (n + 34) (by omega)
  have m1 : min j.toNat xs.length < 2147483648 := by omega
  have m2 : min i.toNat xs.length < 2147483648 := by omega
  have m3 : min i.toNat (min j.toNat xs.length) < 2147483648 := by omega
  rw [rtMod] at a1 a2 a3 b1
  runs1 [at_slice, at_index, a1, a2, a3, b1, fx, m1, m2, m3, Nat.min_le_right]⟩
theorem copyOf_is {xs : List Val} (fx : xs.length < 2147483648) : Returns (rtMod mine h) "Array.copyOf" [.tup xs] (.tup xs) := ⟨20, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  cases mine <;> runs [at_copyOf, fx, Model.Runtime.copyOf]⟩

/-! ## Lists -/

theorem ofItems_cons (v vs r) : ofItems (v :: vs) r = .data "Rt.List" [("head", v), ("tail", ofItems vs r)] := rfl
theorem look_ne {x y : String} {v : Val} {ρ : Env} (h : y ≠ x) : List.lookup y ((x, v) :: ρ) = ρ.lookup y := by
  rw [List.lookup, beq_eq_false_iff_ne.2 h]

/-- `for (; l != null; l = l.tail) rest = new List<>(l.head, rest);` -/
theorem onto_loop : ∀ (vs : List Val) (r : Val) (ρ : Env), ρ.lookup "l" = some (ofItems vs) → ρ.lookup "rest" = some r →
    ∃ ρ', (∀ n, vs.length + 15 ≤ n → loop n (rtMod mine h) ρ (.un "!" (.isNull (.id "l"))) [.set "rest" (.new "Rt.List" [.mem (.id "l") "head", .id "rest"]), .set "l" (.mem (.id "l") "tail")] = some (.ok (.next ρ'))) ∧
      ρ'.lookup "rest" = some (ofItems vs.reverse r)
  | [], r, ρ, h1, h2 => ⟨ρ, fun n hn => by obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn; runs [loop, h1, ofItems], by simp [h2, ofItems]⟩
  | v :: vs, r, ρ, h1, h2 => by
    rw [ofItems_cons] at h1
    obtain ⟨ρ', e, l1⟩ := onto_loop vs (cons v r) (("l", ofItems vs) :: ("rest", cons v r) :: ρ) (by simp [List.lookup]) (by simp [List.lookup])
    refine ⟨ρ', fun n hn => ?_, by rw [l1, List.reverse_cons]; simp [ofItems]⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [show n + ((v :: vs).length + 15) = n + vs.length + 15 + 1 by simp; omega, loop, ← e (n + vs.length + 15) (by omega)]
    runs [h1, h2]
theorem reverseOnto_calls (vs : List Val) (r : Val) (n : Nat) (hn : vs.length + 30 ≤ n) : call n (rtMod mine h) "reverseOnto" [ofItems vs, r] = some (.ok (ofItems vs.reverse r)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 30 _) hn)
  obtain ⟨ρ', e, l1⟩ := onto_loop (mine := mine) (h := h) vs r [("l", ofItems vs), ("rest", r)] (by simp [List.lookup]) (by simp [List.lookup])
  have e := e (n + 27) (by omega)
  rw [rtMod] at e
  runs [at_reverseOnto, e, l1]
theorem reverse_is (vs : List Val) : Returns (rtMod mine h) "reverse" [ofItems vs] (ofItems vs.reverse) := ⟨vs.length + 60, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 60 _) hn)
  have a := reverseOnto_calls (mine := mine) (h := h) vs .nil (n + 55) (by omega)
  rw [rtMod] at a
  runs1 [at_reverse, at_reverseOnto, a]⟩

/-- `for (List<A> t = l; t != null; t = t.tail) n++;` -/
theorem count_loop : ∀ (vs : List Val) (k : Nat) (ρ : Env), k + vs.length < 2147483648 → ρ.lookup "t" = some (ofItems vs) → ρ.lookup "n" = some (.fix 32 k) →
    ∃ ρ', (∀ n, vs.length + 15 ≤ n → loop n (rtMod mine h) ρ (.un "!" (.isNull (.id "t"))) [.set "n" (.bin "+" (.id "n") (.int 1 "")), .set "t" (.mem (.id "t") "tail")] = some (.ok (.next ρ'))) ∧
      ρ'.lookup "n" = some (.fix 32 (k + vs.length)) ∧ ∀ y, y ≠ "t" → y ≠ "n" → ρ'.lookup y = ρ.lookup y
  | [], k, ρ, _, h1, h2 => ⟨ρ, fun n hn => by obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn; runs [loop, h1, ofItems], by simp [h2], fun _ _ _ => rfl⟩
  | v :: vs, k, ρ, hk, h1, h2 => by
    rw [ofItems_cons] at h1
    simp only [List.length_cons] at hk
    obtain ⟨ρ', e, l1, l2⟩ := count_loop vs (k + 1) (("t", ofItems vs) :: ("n", .fix 32 (k + 1)) :: ρ) (by omega) (by simp [List.lookup]) (by simp [List.lookup])
    refine ⟨ρ', fun n hn => ?_, by rw [l1, List.length_cons]; congr 2; omega, fun y h1 h2 => by rw [l2 y h1 h2, look_ne h1, look_ne h2]⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have a : k + 1 < 4294967296 := by omega
    rw [show n + ((v :: vs).length + 15) = n + vs.length + 15 + 1 by simp; omega, loop, ← e (n + vs.length + 15) (by omega)]
    runs [h1, h2, add32 a]
/-- `for (; l != null; l = l.tail) r[n++] = l.head;` -/
theorem fill_loop : ∀ (vs us : List Val) (ρ : Env), us.length + vs.length < 2147483648 → ρ.lookup "l" = some (ofItems vs) → ρ.lookup "n" = some (.fix 32 us.length) → ρ.lookup "r" = some (.tup (us ++ List.replicate vs.length .nil)) →
    ∃ ρ', (∀ n, vs.length + 15 ≤ n → loop n (rtMod mine h) ρ (.un "!" (.isNull (.id "l"))) [.setAt "r" (.id "n") (.mem (.id "l") "head"), .set "n" (.bin "+" (.id "n") (.int 1 "")), .set "l" (.mem (.id "l") "tail")] = some (.ok (.next ρ'))) ∧
      ρ'.lookup "r" = some (.tup (us ++ vs))
  | [], us, ρ, _, h1, h2, h3 => ⟨ρ, fun n hn => by obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn; runs [loop, h1, ofItems], by simp [h3]⟩
  | v :: vs, us, ρ, hk, h1, h2, h3 => by
    rw [ofItems_cons] at h1
    simp only [List.length_cons] at hk h3
    have s : (us ++ List.replicate (vs.length + 1) Val.nil).set us.length v = us ++ v :: List.replicate vs.length Val.nil := by rw [List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self]; rfl
    obtain ⟨ρ', e, l1⟩ := fill_loop vs (us ++ [v]) (("l", ofItems vs) :: ("n", .fix 32 (us.length + 1)) :: ("r", .tup (us ++ v :: List.replicate vs.length .nil)) :: ρ) (by simp; omega) (by simp [List.lookup]) (by simp [List.lookup]) (by simp [List.lookup])
    refine ⟨ρ', fun n hn => ?_, by simpa using l1⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have a : us.length + 1 < 4294967296 := by omega
    have b : us.length < 2147483648 := by omega
    rw [show n + ((v :: vs).length + 15) = n + vs.length + 15 + 1 by simp; omega, loop, ← e (n + vs.length + 15) (by omega)]
    runs [h1, h2, h3, add32 a, b, s]
theorem array_is {vs : List Val} (fx : vs.length < 2147483648) : Returns (rtMod mine h) "array" [ofItems vs] (.tup vs) := ⟨vs.length + 40, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 40 _) hn)
  obtain ⟨ρ', e, l1, l2⟩ := count_loop (mine := mine) (h := h) vs 0 [("t", ofItems vs), ("n", .fix 32 0), ("l", ofItems vs)] (by omega) (by simp [List.lookup]) (by simp [List.lookup])
  have l4 : ρ'.lookup "new Object[]" = none := (l2 _ (by decide) (by decide)).trans (by simp [List.lookup])
  have l2 : ρ'.lookup "l" = some (ofItems vs) := (l2 _ (by decide) (by decide)).trans (by simp [List.lookup])
  rw [Nat.zero_add] at l1
  obtain ⟨ρ'', e', l3⟩ := fill_loop (mine := mine) (h := h) vs [] (("n", .fix 32 0) :: ("r", .tup (List.replicate vs.length .nil)) :: ρ') (by simpa using fx) (by simp [List.lookup, l2]) (by simp [List.lookup]) (by simp [List.lookup])
  have e := e (n + 35) (by omega)
  have e' := e' (n + 32) (by omega)
  rw [rtMod] at e e'
  rw [List.nil_append] at l3
  runs [at_array, e, e', l1, l2, l3, l4, fx]⟩

/-- `for (int i = xs.size() - 1; i >= 0; i--) r = new List<>(xs.get(i), r);`, where `k` are left. -/
def left (k : Nat) : Nat := if k = 0 then 4294967295 else k - 1
theorem left_sub {k : Nat} (hk : k < 2147483648) : binop "-" (.fix 32 k) (.fix 32 1) = some (.fix 32 (left k)) := by
  show some (Val.fix 32 (((k : Int) - 1) % 2 ^ 32).toNat) = _; unfold left; congr 2; split <;> omega
theorem listOf_loop {xs : List Val} (fx : xs.length < 2147483648) : ∀ (k : Nat) (r : Val) (ρ : Env), k ≤ xs.length → ρ.lookup "xs" = some (.tup xs) → ρ.lookup "i" = some (.fix 32 (left k)) → ρ.lookup "r" = some r →
    ∃ ρ', (∀ n, k + 15 ≤ n → loop n (rtMod mine h) ρ (.bin ">=" (.id "i") (.int 0 "")) [.set "r" (.new "Rt.List" [.call (.mem (.id "xs") "get") [.id "i"], .id "r"]), .set "i" (.bin "-" (.id "i") (.int 1 ""))] = some (.ok (.next ρ'))) ∧
      ρ'.lookup "r" = some (ofItems (xs.take k) r)
  | 0, r, ρ, _, h1, h2, h3 => ⟨ρ, fun n hn => by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have s : signed 32 (left 0) = -1 := rfl
      have z : signed 32 0 = 0 := rfl
      runs [loop, h2, ge32, s, z], by simp [h3, ofItems]⟩
  | k + 1, r, ρ, hk, h1, h2, h3 => by
    have hx : xs[k]? = some xs[k] := List.getElem?_eq_getElem (by omega)
    have h2 : ρ.lookup "i" = some (.fix 32 k) := h2
    obtain ⟨ρ', e, l1⟩ := listOf_loop fx k (cons xs[k] r) (("i", .fix 32 (left k)) :: ("r", cons xs[k] r) :: ρ) (by omega) (by simp [List.lookup, h1]) (by simp [List.lookup]) (by simp [List.lookup])
    refine ⟨ρ', fun n hn => ?_, by rw [l1, List.take_succ_eq_append_getElem (show k < xs.length by omega)]; simp only [ofItems, List.foldr_append]; rfl⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have a : k < 2147483648 := by omega
    have z : signed 32 0 = 0 := rfl
    have p : (0 : Int) ≤ k := by omega
    rw [show n + (k + 1 + 15) = n + k + 15 + 1 by omega, loop, ← e (n + k + 15) (by omega)]
    runs [h1, h2, h3, hx, a, ge32, s32 a, z, p, left_sub a]
theorem listOf_is {xs : List Val} (fx : xs.length < 2147483648) : Returns (rtMod mine h) "listOf" [.tup xs] (ofItems xs) := ⟨xs.length + 40, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 40 _) hn)
  obtain ⟨ρ', e, l1⟩ := listOf_loop (mine := mine) (h := h) fx xs.length .nil [("i", .fix 32 (left xs.length)), ("r", .nil), ("xs", .tup xs)] (Nat.le_refl _) (by simp [List.lookup]) (by simp [List.lookup]) (by simp [List.lookup])
  have e := e (n + 35) (by omega)
  rw [rtMod] at e
  rw [List.take_length] at l1
  runs [at_listOf, e, l1, fx, left_sub fx]⟩

/-! ## Strings -/

theorem chars_loop {s : String} (fs : (enc s.toList).length < 2147483648) : ∀ (zs : List Char) (S : Units) (r : Val) (ρ : Env), enc s.toList = enc zs.reverse ++ S → ρ.lookup "s" = some (.str s) → ρ.lookup "i" = some (.fix 32 (enc zs.reverse).length) → ρ.lookup "r" = some r → ρ.lookup "Character.charCount" = none →
    ∃ ρ', (∀ n, zs.length + 15 ≤ n → loop n (rtMod mine h) ρ (.bin ">" (.id "i") (.int 0 "")) [.set "c" (.call (.mem (.id "s") "codePointBefore") [.id "i"]), .set "r" (.new "Rt.List" [.id "c", .id "r"]), .set "i" (.bin "-" (.id "i") (.call (.id "Character.charCount") [.id "c"]))] = some (.ok (.next ρ'))) ∧
      ρ'.lookup "r" = some (ofItems (zs.reverse.map fun c => .fix 32 c.toNat) r)
  | [], S, r, ρ, _, _, h2, h3, _ => ⟨ρ, fun n hn => by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have z : signed 32 0 = 0 := rfl
      have h2 : ρ.lookup "i" = some (.fix 32 0) := h2
      runs [loop, h2, gt32, z], by simp [h3, ofItems]⟩
  | c :: zs, S, r, ρ, hs, h1, h2, h3, h4 => by
    have e0 : enc (c :: zs).reverse = enc zs.reverse ++ encCP c.val.toNat := by simp [enc]
    have l := encCP_length c.val.toNat
    have pos : 0 < (encCP c.val.toNat).length := by rw [l]; split <;> omega
    rw [e0] at hs h2
    have len : (enc s.toList).length = (enc zs.reverse).length + (encCP c.val.toNat).length + S.length := by rw [hs, List.length_append, List.length_append]
    rw [List.length_append] at h2
    have b := Model.Runtime.before_enc c (enc zs.reverse) S
    rw [← hs] at b
    obtain ⟨ρ', e, l1⟩ := chars_loop fs zs (encCP c.val.toNat ++ S) (cons (.fix 32 c.toNat) r) (("i", .fix 32 (enc zs.reverse).length) :: ("r", cons (.fix 32 c.toNat) r) :: ("c", .fix 32 c.toNat) :: ρ)
      (by rw [hs, List.append_assoc]) (by simp [List.lookup, h1]) (by simp [List.lookup]) (by simp [List.lookup]) (by simp [List.lookup, h4])
    refine ⟨ρ', fun n hn => ?_, by rw [l1, List.reverse_cons, List.map_append, Model.Runtime.ofItems_append]; rfl⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have cc : Model.Runtime.charCount c.toNat = (encCP c.val.toNat).length := l.symm
    have sb : before s ((enc zs.reverse).length + (encCP c.val.toNat).length) = some (.fix 32 c.toNat) := by unfold before; rw [ite_eq_left ⟨by omega, by omega⟩, b]; rfl
    have a : (enc zs.reverse).length + (encCP c.val.toNat).length < 2147483648 := by omega
    have z : signed 32 0 = 0 := rfl
    have p : 0 < (enc zs.reverse).length + (encCP c.val.toNat).length := by omega
    have d := sub32 (a := (enc zs.reverse).length + (encCP c.val.toNat).length) (b := (encCP c.val.toNat).length) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at d
    rw [show n + ((c :: zs).length + 15) = n + zs.length + 15 + 1 by simp; omega, loop, ← e (n + zs.length + 15) (by omega)]
    generalize (enc zs.reverse).length + (encCP c.val.toNat).length = m at h2 sb a p d
    generalize (encCP c.val.toNat).length = m' at cc d
    runs [h1, h2, h3, h4, gt32, s32 a, z, p, a, sb, cc, d]
theorem chars_is {s : String} (fs : (enc s.toList).length < 2147483648) : Returns (rtMod mine h) "chars" [.str s] (ofItems (s.toList.map fun c => .fix 32 c.toNat)) := ⟨s.toList.length + 40, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 40 _) hn)
  obtain ⟨ρ', e, l1⟩ := chars_loop (mine := mine) (h := h) fs s.toList.reverse [] .nil [("i", .fix 32 (enc s.toList).length), ("r", .nil), ("s", .str s)] (by simp) (by simp [List.lookup]) (by simp [List.lookup]) (by simp [List.lookup]) (by simp [List.lookup])
  have e := e (n + 35) (by simp; omega)
  rw [rtMod] at e
  rw [List.reverse_reverse] at l1
  runs [at_chars, e, l1, fs]⟩

theorem string_loop : ∀ (vs : List Val) (ns : List Nat) (t : String) (ρ : Env), Model.chars? vs = some ns → ρ.lookup "l" = some (ofItems vs) → ρ.lookup "b" = some (.str t) →
    ∃ ρ', (∀ n, vs.length + 15 ≤ n → loop n (rtMod mine h) ρ (.un "!" (.isNull (.id "l"))) [.push "b" (.mem (.id "l") "head"), .set "l" (.mem (.id "l") "tail")] = some (.ok (.next ρ'))) ∧
      ρ'.lookup "b" = some (.str (t ++ String.ofList (ns.map Char.ofNat)))
  | [], _, t, ρ, hs, h1, h2 => by
    cases hs
    exact ⟨ρ, fun n hn => by obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn; runs [loop, h1, ofItems], by simp [h2]⟩
  | v :: vs, ns, t, ρ, hs, h1, h2 => by
    rw [ofItems_cons] at h1
    obtain ⟨c, us, rfl, hc, hv, rfl⟩ : ∃ c us, v = .fix 32 c ∧ c.isValidChar ∧ Model.chars? vs = some us ∧ ns = c :: us := by
      unfold Model.chars? at hs; split at hs
      · contradiction
      · rename_i e; cases e
        split at hs
        · obtain ⟨us, h', rfl⟩ := Option.map_eq_some_iff.1 hs; exact ⟨_, _, rfl, ‹_›, h', rfl⟩
        · cases hs
      · cases hs
    obtain ⟨ρ', e, l1⟩ := string_loop vs us (t ++ String.singleton (Char.ofNat c)) (("l", ofItems vs) :: ("b", .str (t ++ String.singleton (Char.ofNat c))) :: ρ) hv (by simp [List.lookup]) (by simp [List.lookup])
    refine ⟨ρ', fun n hn => ?_, by rw [l1]; congr 2; apply String.toList_inj.1; simp⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [show n + ((Val.fix 32 c :: vs).length + 15) = n + vs.length + 15 + 1 by simp; omega, loop, ← e (n + vs.length + 15) (by omega)]
    runs [h1, h2, hc]
theorem string_is {vs : List Val} {ns : List Nat} (hs : Model.chars? vs = some ns) : Returns (rtMod mine h) "string" [ofItems vs] (.str (String.ofList (ns.map Char.ofNat))) := ⟨vs.length + 40, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 40 _) hn)
  obtain ⟨ρ', e, l1⟩ := string_loop (mine := mine) (h := h) vs ns "" [("b", .str ""), ("l", ofItems vs)] hs (by simp [List.lookup]) (by simp [List.lookup])
  have e := e (n + 36) (by omega)
  rw [rtMod] at e
  rw [String.empty_append] at l1
  runs [at_string, e, l1]⟩

/-! ## Strings, by their units -/

theorem enc_mid (P : Units) (c : Char) (cs : List Char) : codePointAt (P ++ enc (c :: cs)) P.length = c.val.toNat := by
  rw [codePointAt_append, enc_cons, codePointAt_encCP]
theorem char_lt (x y : Char) (hne : x.val.toNat ≠ y.val.toNat) (xs ys : List Char) : decide (x :: xs < y :: ys) = decide (x.val.toNat < y.val.toNat) := by
  have : x ≠ y := fun e => hne (by rw [e])
  rw [decide_eq_decide, List.cons_lt_cons_iff]
  constructor
  · rintro (h | ⟨h, _⟩)
    · exact h
    · exact absurd h this
  · exact fun h => .inl h
theorem code_small (c : Char) : c.val.toNat < 2147483648 := by have := char_valid c; omega
theorem strLt_loop {a b : String} (fa : (enc a.toList).length < 2147483648) (fb : (enc b.toList).length < 2147483648) : ∀ (xs ys : List Char) (P Q : Units) (ρ : Env),
    enc a.toList = P ++ enc xs → enc b.toList = Q ++ enc ys → ρ.lookup "a" = some (.str a) → ρ.lookup "b" = some (.str b) → ρ.lookup "i" = some (.fix 32 P.length) → ρ.lookup "j" = some (.fix 32 Q.length) →
    ρ.lookup "Character.charCount" = none →
    ∃ c, (∀ n, xs.length + 20 ≤ n → loop n (rtMod mine h) ρ (.bin "&&" (.bin "<" (.id "i") (.call (.mem (.id "a") "length") [])) (.bin "<" (.id "j") (.call (.mem (.id "b") "length") [])))
        [.set "c" (.call (.mem (.id "a") "codePointAt") [.id "i"]), .set "d" (.call (.mem (.id "b") "codePointAt") [.id "j"]), .ifS (.bin "!=" (.id "c") (.id "d")) [.ret (.bin "<" (.id "c") (.id "d"))] [],
          .set "i" (.bin "+" (.id "i") (.call (.id "Character.charCount") [.id "c"])), .set "j" (.bin "+" (.id "j") (.call (.id "Character.charCount") [.id "d"]))] = some (.ok c)) ∧
      (c = .ret (.bool (decide (xs < ys))) ∨ ∃ ρ' i j, c = .next ρ' ∧ ρ'.lookup "a" = some (.str a) ∧ ρ'.lookup "b" = some (.str b) ∧ ρ'.lookup "i" = some (.fix 32 i) ∧ ρ'.lookup "j" = some (.fix 32 j) ∧
        i ≤ (enc a.toList).length ∧ j ≤ (enc b.toList).length ∧ (decide (xs < ys) = (decide ((enc a.toList).length ≤ i) && decide (j < (enc b.toList).length))))
  | [], ys, P, Q, ρ, ha, hb, h1, h2, h3, h4, _ => by
    have la : (enc a.toList).length = P.length := by rw [ha]; simp [enc]
    have lb : (enc b.toList).length = Q.length + (enc ys).length := by rw [hb, List.length_append]
    refine ⟨.next ρ, fun n hn => ?_, .inr ⟨ρ, _, _, rfl, h1, h2, h3, h4, by omega, by omega, ?_⟩⟩
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have i : P.length < 2147483648 := by omega
      runs [loop, h1, h3, lt32, la, i, s32 i]
    · rw [la, lb]; cases ys with
      | nil => simp [enc]
      | cons y ys => have := enc_length_pos y ys; simp; omega
  | x :: xs, [], P, Q, ρ, ha, hb, h1, h2, h3, h4, _ => by
    have p := enc_length_pos x xs
    have la : (enc a.toList).length = P.length + (enc (x :: xs)).length := by rw [ha, List.length_append]
    have lb : (enc b.toList).length = Q.length := by rw [hb]; simp [enc]
    refine ⟨.next ρ, fun n hn => ?_, .inr ⟨ρ, _, _, rfl, h1, h2, h3, h4, by omega, by omega, ?_⟩⟩
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have i : P.length < 2147483648 := by omega
      have j : Q.length < 2147483648 := by omega
      have q : P.length < (enc a.toList).length := by omega
      runs [loop, h1, h2, h3, h4, lt32, lb, i, j, fa, s32 i, s32 j, s32 fa, q]
    · have : ¬ (enc a.toList).length ≤ P.length := by omega
      simp [this]
  | x :: xs, y :: ys, P, Q, ρ, ha, hb, h1, h2, h3, h4, h5 => by
    have p := enc_length_pos x xs
    have q := enc_length_pos y ys
    have la : (enc a.toList).length = P.length + (enc (x :: xs)).length := by rw [ha, List.length_append]
    have lb : (enc b.toList).length = Q.length + (enc (y :: ys)).length := by rw [hb, List.length_append]
    have i : P.length < 2147483648 := by omega
    have j : Q.length < 2147483648 := by omega
    have i' : P.length < (enc a.toList).length := by omega
    have j' : Q.length < (enc b.toList).length := by omega
    have cx : codePointAt (enc a.toList) P.length = x.val.toNat := by rw [ha]; exact enc_mid P x xs
    have cy : codePointAt (enc b.toList) Q.length = y.val.toNat := by rw [hb]; exact enc_mid Q y ys
    have sx := code_small x
    have sy := code_small y
    by_cases hne : x.val.toNat = y.val.toNat
    · have hxy := char_eq_of_toNat x y hne
      subst hxy
      have lx : (encCP x.val.toNat).length ≤ (enc (x :: xs)).length := by rw [enc_cons, List.length_append]; omega
      have ly : (encCP x.val.toNat).length ≤ (enc (x :: ys)).length := by rw [enc_cons, List.length_append]; omega
      have cc : Model.Runtime.charCount x.val.toNat = (encCP x.val.toNat).length := (encCP_length _).symm
      have ai := add32 (a := P.length) (b := (encCP x.val.toNat).length) (by omega)
      have aj := add32 (a := Q.length) (b := (encCP x.val.toNat).length) (by omega)
      obtain ⟨c, e, l⟩ := strLt_loop fa fb xs ys (P ++ encCP x.val.toNat) (Q ++ encCP x.val.toNat)
        (("j", .fix 32 (Q.length + (encCP x.val.toNat).length)) :: ("i", .fix 32 (P.length + (encCP x.val.toNat).length)) :: ("d", .fix 32 x.val.toNat) :: ("c", .fix 32 x.val.toNat) :: ρ)
        (by rw [ha, enc_cons, List.append_assoc]) (by rw [hb, enc_cons, List.append_assoc]) (by simp [List.lookup, h1]) (by simp [List.lookup, h2]) (by simp [List.lookup]) (by simp [List.lookup]) (by simp [List.lookup, h5])
      have d : decide (x :: xs < x :: ys) = decide (xs < ys) := by rw [decide_eq_decide, List.cons_lt_cons_iff]; simp
      refine ⟨c, fun n hn => ?_, by rw [d]; exact l⟩
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [show n + ((x :: xs).length + 20) = n + xs.length + 20 + 1 by simp; omega, loop, ← e (n + xs.length + 20) (by omega)]
      generalize (encCP x.val.toNat).length = m at cc ai aj
      generalize x.val.toNat = k at cx cy cc sx
      runs [h1, h2, h3, h4, h5, lt32, ne32, i, j, i', j', fa, fb, s32 i, s32 j, s32 fa, s32 fb, cx, cy, cc, ai, aj]
    · refine ⟨_, fun n hn => ?_, .inl rfl⟩
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [char_lt x y hne]
      rw [show n + ((x :: xs).length + 20) = n + xs.length + 20 + 1 by simp; omega, loop]
      generalize x.val.toNat = k at cx sx hne
      generalize y.val.toNat = k' at cy sy hne
      runs [h1, h2, h3, h4, h5, lt32, ne32, i, j, i', j', fa, fb, s32 i, s32 j, s32 fa, s32 fb, cx, cy, hne, s32 sx, s32 sy]
theorem strLt_is {a b : String} (fa : (enc a.toList).length < 2147483648) (fb : (enc b.toList).length < 2147483648) : Returns (rtMod mine h) "strLt" [.str a, .str b] (.bool (Go.runeLt a.toList b.toList)) := ⟨a.toList.length + 40, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 40 _) hn)
  rw [Go.runeLt_eq]
  obtain ⟨c, e, l⟩ := strLt_loop (mine := mine) (h := h) fa fb a.toList b.toList [] [] [("j", .fix 32 0), ("i", .fix 32 0), ("a", .str a), ("b", .str b)] (by simp) (by simp) (by simp [List.lookup]) (by simp [List.lookup]) (by simp [List.lookup]) (by simp [List.lookup]) (by simp [List.lookup])
  have e := e (n + 35) (by omega)
  rw [rtMod] at e
  rcases l with rfl | ⟨ρ', i, j, rfl, h1, h2, h3, h4, h5, h6, l⟩
  · runs [at_strLt, e]
  · have i' : i < 2147483648 := by omega
    have j' : j < 2147483648 := by omega
    rw [l]
    by_cases q : (enc a.toList).length ≤ i <;> runs [at_strLt, e, h1, h2, h3, h4, fa, fb, lt32, ge32, s32 i', s32 j', s32 fa, s32 fb, q]⟩

/-- The three questions about a unit, by their answers. -/
theorem is_sur {k : Nat} {b : Bool} (e : decide (0xD800 ≤ k ∧ k ≤ 0xDFFF) = b) : builtin "Character.isSurrogate" [.fix 16 k] = some (.bool b) := by subst e; rfl
theorem is_high {k : Nat} (e : 0xD800 ≤ k ∧ k ≤ 0xDBFF) : builtin "Character.isHighSurrogate" [.fix 16 k] = some (.bool true) := by rw [← decide_eq_true e]; rfl
theorem is_low {k : Nat} (e : 0xDC00 ≤ k ∧ k ≤ 0xDFFF) : builtin "Character.isLowSurrogate" [.fix 16 k] = some (.bool true) := by rw [← decide_eq_true e]; rfl
theorem mid (P : Units) (u : Nat) (R : Units) : (P ++ u :: R)[P.length]! = u := by simp
/-- What is done with the two halves of a pair, the first of which is at `m`. -/
def pair_body : List St := [.ifS (.un "!" (.call (.id "Character.isHighSurrogate") [.id "c"])) [.ret (.id "true")] [], .set "i" (.bin "+" (.id "i") (.int 1 "")),
  .ifS (.bin "==" (.id "i") (.call (.mem (.id "x") "length") [])) [.ret (.id "true")] [],
  .ifS (.un "!" (.call (.id "Character.isLowSurrogate") [.call (.mem (.id "x") "charAt") [.id "i"]])) [.ret (.id "true")] []]
theorem pair_run {s : String} {ρ : Env} {m hi lo : Nat} (n : Nat) (h1 : ρ.lookup "x" = some (.str s)) (h2 : ρ.lookup "i" = some (.fix 32 m)) (h3 : ρ.lookup "c" = some (.fix 16 hi)) (h4 : ρ.lookup "Character.isHighSurrogate" = none)
    (h5 : ρ.lookup "Character.isLowSurrogate" = none) (fs : (enc s.toList).length < 2147483648) (q : m + 1 < (enc s.toList).length) (u : (enc s.toList)[m + 1]'q = lo)
    (s2 : 0xD800 ≤ hi ∧ hi ≤ 0xDBFF) (s3 : 0xDC00 ≤ lo ∧ lo ≤ 0xDFFF) : run (n + 20) (rtMod mine h) ρ pair_body = some (.ok (.next (("i", .fix 32 (m + 1)) :: ρ))) := by
  have a := add32 (a := m) (b := 1) (by omega)
  have i : m + 1 < 2147483648 := by omega
  have q' : ¬ m + 1 = (enc s.toList).length := by omega
  generalize m + 1 = m' at a i q q' u
  have e : binop "==" (.fix 32 m') (.fix 32 (enc s.toList).length) = some (.bool false) := by rw [eq32, decide_eq_false q']
  unfold pair_body
  opens [h1, h2, h3, h4, h5, a, i, q, u, fs, e, is_high s2, is_low s3]
/-- The loop of `badString`. -/
def units_body : List St := [.set "c" (.call (.mem (.id "x") "charAt") [.id "i"]), .ifS (.un "!" (.call (.id "Character.isSurrogate") [.id "c"])) [] pair_body, .set "i" (.bin "+" (.id "i") (.int 1 ""))]
def units_go : X := .bin "<" (.id "i") (.call (.mem (.id "x") "length") [])
theorem pair_step {s : String} {ρ : Env} {m hi lo : Nat} (N : Nat) (h1 : ρ.lookup "x" = some (.str s)) (h2 : ρ.lookup "i" = some (.fix 32 m)) (h3 : ρ.lookup "Character.isSurrogate" = none) (h4 : ρ.lookup "Character.isHighSurrogate" = none)
    (h5 : ρ.lookup "Character.isLowSurrogate" = none) (fs : (enc s.toList).length < 2147483648) (q' : m + 1 < (enc s.toList).length) (u : (enc s.toList)[m]'(by omega) = hi) (u' : (enc s.toList)[m + 1]'q' = lo)
    (s2 : 0xD800 ≤ hi ∧ hi ≤ 0xDBFF) (s3 : 0xDC00 ≤ lo ∧ lo ≤ 0xDFFF) :
    loop (N + 30 + 1) (rtMod mine h) ρ units_go units_body = loop (N + 30) (rtMod mine h) (("i", .fix 32 (m + 1 + 1)) :: ("i", .fix 32 (m + 1)) :: ("c", .fix 16 hi) :: ρ) units_go units_body := by
  have q : m < (enc s.toList).length := by omega
  have i : m < 2147483648 := by omega
  have a := add32 (a := m + 1) (b := 1) (by omega)
  have s1 := is_sur (k := hi) (decide_eq_true (by omega))
  have b := pair_run (mine := mine) (h := h) (ρ := ("c", .fix 16 hi) :: ρ) (N + 7) (by simp [List.lookup, h1]) (by simp [List.lookup, h2]) (by simp [List.lookup]) (by simp [List.lookup, h4]) (by simp [List.lookup, h5]) fs q' u' s2 s3
  have t0 : eval (N + 30) (rtMod mine h) ρ units_go = some (.ok (.bool true)) := by unfold units_go; opens [h1, h2, lt32, i, q, fs, s32 i, s32 fs]
  have t1 : step (N + 29) (rtMod mine h) ρ (.set "c" (.call (.mem (.id "x") "charAt") [.id "i"])) = some (.ok (.next (("c", .fix 16 hi) :: ρ))) := by opens [h1, h2, i, q, u]
  have t2 : eval (N + 27) (rtMod mine h) (("c", .fix 16 hi) :: ρ) (.un "!" (.call (.id "Character.isSurrogate") [.id "c"])) = some (.ok (.bool false)) := by opens [h3, s1]
  have t3 : step (N + 27) (rtMod mine h) (("i", .fix 32 (m + 1)) :: ("c", .fix 16 hi) :: ρ) (.set "i" (.bin "+" (.id "i") (.int 1 ""))) =
    some (.ok (.next (("i", .fix 32 (m + 1 + 1)) :: ("i", .fix 32 (m + 1)) :: ("c", .fix 16 hi) :: ρ))) := by opens [a]
  rw [loop, t0]; simp only [andThen]
  rw [units_body, run]; simp only [t1, andThen]
  rw [run, step]; simp only [t2, andThen]
  rw [show N + 27 = N + 7 + 20 from rfl, b]; simp only [andThen]
  rw [run, t3]; simp only [andThen]
  rw [run]
theorem badString_loop {s : String} (fs : (enc s.toList).length < 2147483648) : ∀ (cs : List Char) (P : Units) (ρ : Env), enc s.toList = P ++ enc cs → ρ.lookup "x" = some (.str s) → ρ.lookup "i" = some (.fix 32 P.length) →
    ρ.lookup "Character.isSurrogate" = none → ρ.lookup "Character.isHighSurrogate" = none → ρ.lookup "Character.isLowSurrogate" = none →
    ∃ ρ', (∀ n, cs.length + 30 ≤ n → loop n (rtMod mine h) ρ (.bin "<" (.id "i") (.call (.mem (.id "x") "length") [])) [.set "c" (.call (.mem (.id "x") "charAt") [.id "i"]),
        .ifS (.un "!" (.call (.id "Character.isSurrogate") [.id "c"])) []
          [.ifS (.un "!" (.call (.id "Character.isHighSurrogate") [.id "c"])) [.ret (.id "true")] [], .set "i" (.bin "+" (.id "i") (.int 1 "")),
            .ifS (.bin "==" (.id "i") (.call (.mem (.id "x") "length") [])) [.ret (.id "true")] [],
            .ifS (.un "!" (.call (.id "Character.isLowSurrogate") [.call (.mem (.id "x") "charAt") [.id "i"]])) [.ret (.id "true")] []],
        .set "i" (.bin "+" (.id "i") (.int 1 ""))] = some (.ok (.next ρ'))) ∧ ρ'.lookup "false" = ρ.lookup "false"
  | [], P, ρ, hs, h1, h2, _, _, _ => ⟨ρ, fun n hn => by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have l : (enc s.toList).length = P.length := by rw [hs]; simp [enc]
      have i : P.length < 2147483648 := by omega
      runs [loop, h1, h2, lt32, l, i, s32 i], rfl⟩
  | c :: cs, P, ρ, hs, h1, h2, h3, h4, h5 => by
    have hv := char_valid c
    rw [enc_cons] at hs
    have l : (enc s.toList).length = P.length + ((encCP c.val.toNat).length + (enc cs).length) := by rw [hs, List.length_append, List.length_append]
    generalize c.val.toNat = k at hv hs l
    unfold encCP at hs l
    by_cases b : k < 65536
    · rw [ite_eq_left b] at hs l
      simp only [List.length_cons, List.length_nil] at l
      have u : (enc s.toList)[P.length]! = k := by rw [hs]; exact mid P k _
      have i : P.length < 2147483648 := by omega
      have q : P.length < (enc s.toList).length := by omega
      have a : P.length + 1 < 4294967296 := by omega
      have u : (enc s.toList)[P.length]'q = k := by rw [← getElem!_pos]; exact u
      have ns := is_sur (k := k) (decide_eq_false (by omega))
      obtain ⟨ρ', e, l1⟩ := badString_loop fs cs (P ++ [k]) (("i", .fix 32 (P.length + 1)) :: ("c", .fix 16 k) :: ρ) (by rw [hs]; simp) (by simp [List.lookup, h1]) (by simp [List.lookup]) (by simp [List.lookup, h3]) (by simp [List.lookup, h4]) (by simp [List.lookup, h5])
      refine ⟨ρ', fun n hn => ?_, by rw [l1]; simp [List.lookup]⟩
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [show n + ((c :: cs).length + 30) = n + cs.length + 30 + 1 by simp; omega, loop, ← e (n + cs.length + 30) (by omega)]
      opens [h1, h2, h3, lt32, i, q, fs, s32 i, s32 fs, u, ns, add32 a]
    · rw [ite_eq_right b] at hs l
      simp only [List.length_cons, List.length_nil] at l
      generalize e1 : 55296 + (k - 65536) / 1024 = hi at hs
      generalize e2 : 56320 + (k - 65536) % 1024 = lo at hs
      have hs' : enc s.toList = (P ++ [hi]) ++ lo :: enc cs := by rw [hs]; simp
      have u : (enc s.toList)[P.length]! = hi := by rw [hs]; exact mid P hi _
      have u' : (enc s.toList)[P.length + 1]! = lo := by have := mid (P ++ [hi]) lo (enc cs); rw [← hs'] at this; simpa using this
      have i : P.length < 2147483648 := by omega
      have i' : P.length + 1 < 2147483648 := by omega
      have q : P.length < (enc s.toList).length := by omega
      have q' : P.length + 1 < (enc s.toList).length := by omega
      have u : (enc s.toList)[P.length]'q = hi := by rw [← getElem!_pos]; exact u
      have u' : (enc s.toList)[P.length + 1]'q' = lo := by rw [← getElem!_pos]; exact u'
      have q'' : ¬ P.length + 1 = (enc s.toList).length := by omega
      have a : P.length + 1 < 4294967296 := by omega
      have a' : P.length + 1 + 1 < 4294967296 := by omega
      have s1 := is_sur (k := hi) (decide_eq_true (by omega))
      obtain ⟨ρ', e, l1⟩ := badString_loop fs cs (P ++ [hi, lo]) (("i", .fix 32 (P.length + 1 + 1)) :: ("i", .fix 32 (P.length + 1)) :: ("c", .fix 16 hi) :: ρ) (by rw [hs]; simp) (by simp [List.lookup, h1]) (by simp [List.lookup]) (by simp [List.lookup, h3]) (by simp [List.lookup, h4]) (by simp [List.lookup, h5])
      refine ⟨ρ', fun n hn => ?_, by rw [l1]; simp [List.lookup]⟩
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [show n + ((c :: cs).length + 30) = n + cs.length + 30 + 1 by simp; omega, ← e (n + cs.length + 30) (by omega)]
      exact pair_step (mine := mine) (h := h) (n + cs.length) h1 h2 h3 h4 h5 fs q' u u' (by omega) (by omega)
theorem badString_is {s : String} (fs : (enc s.toList).length < 2147483648) : Returns (rtMod mine h) "badString" [.str s] (.bool false) := ⟨s.toList.length + 50, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 50 _) hn)
  obtain ⟨ρ', e, l⟩ := badString_loop (mine := mine) (h := h) fs s.toList [] [("i", .fix 32 0), ("x", .str s)] (by simp) (by simp [List.lookup]) (by simp [List.lookup]) (by simp [List.lookup]) (by simp [List.lookup]) (by simp [List.lookup])
  have e := e (n + 45) (by omega)
  rw [rtMod] at e
  have l : ρ'.lookup "false" = none := l.trans (by simp [List.lookup])
  runs [at_badString, e, l]⟩

/-! ## Checks -/

theorem badString_null : Returns (rtMod mine h) "badString" [.nil] (.bool true) := ⟨20, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  runs [at_badString]⟩
theorem badNat_is (i : Int) : Returns (rtMod mine h) "badNat" [.int i] (.bool (decide (i < 0))) := ⟨20, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  runs [at_badNat, sign_lt]⟩
theorem badNat_null : Returns (rtMod mine h) "badNat" [.nil] (.bool true) := ⟨20, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  runs [at_badNat]⟩
theorem badChar_is {c : Nat} (hc : c < 2 ^ 32) : Returns (rtMod mine h) "badChar" [.fix 32 c] (.bool !(decide c.isValidChar)) := ⟨40, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have a := isChar_calls (mine := mine) (h := h) c (n + 32) (by omega)
  have b := isChar_calls (mine := mine) (h := h) c (n + 33) (by omega)
  rw [rtMod, Model.Runtime.isChar_is hc] at a b
  runs1 [at_badChar, at_isChar, a, b]⟩
theorem badChar_null : Returns (rtMod mine h) "badChar" [.nil] (.bool true) := ⟨20, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  runs [at_badChar]⟩

/-! ## Functions that are given a check -/

/-- What the check `k` answers on `vs`. -/
def Says (h : Nat → List Val → Option Val) (k : Nat) : List Val → List Bool → Prop
  | [], [] => True | v :: vs, b :: bs => h k [v] = some (.bool b) ∧ Says h k vs bs | _, _ => False
theorem says {k : Nat} : ∀ {vs us : List Val} {bs : List Bool}, vs.mapM (fun v => h k [v]) = some us → bools? us = some bs → Says h k vs bs
  | [], _, _, h1, h2 => by cases h1; cases h2; trivial
  | v :: vs, us, bs, h1, h2 => by
    rw [List.mapM_cons] at h1
    obtain ⟨u, e1, h1⟩ := Option.bind_eq_some_iff.1 h1
    obtain ⟨us', e2, h1⟩ := Option.bind_eq_some_iff.1 h1
    cases h1
    obtain ⟨b, rfl⟩ : ∃ b, u = .bool b := by cases u <;> first | exact ⟨_, rfl⟩ | cases h2
    obtain ⟨bs', e3, rfl⟩ := Option.map_eq_some_iff.1 (show (bools? us').map (b :: ·) = _ from h2)
    exact ⟨e1, says e2 e3⟩
/-- How a loop ends that returns `true` at the first that is bad. -/
def Ends (c : Ctl) (b : Bool) : Prop := (b = true ∧ c = .ret (.bool true)) ∨ (b = false ∧ ∃ ρ', c = .next ρ' ∧ ρ'.lookup "false" = none)
theorem badArray_loop {k : Nat} {xs : List Val} (fx : xs.length < 2147483648) : ∀ (vs us : List Val) (bs : List Bool) (ρ : Env), xs = us ++ vs → Says h k vs bs → ρ.lookup "xs" = some (.tup xs) → ρ.lookup "i" = some (.fix 32 us.length) → ρ.lookup "bad" = some (.fn k) →
    ρ.lookup "true" = none → ρ.lookup "false" = none →
    ∃ c, (∀ n, vs.length + 20 ≤ n → loop n (rtMod mine h) ρ (.bin "<" (.id "i") (.call (.mem (.id "xs") "size") [])) [.ifS (.call (.id "bad") [.call (.mem (.id "xs") "get") [.id "i"]]) [.ret (.id "true")] [], .set "i" (.bin "+" (.id "i") (.int 1 ""))] = some (.ok c)) ∧ Ends c (bs.any id)
  | [], us, [], ρ, hx, _, h1, h2, _, _, h5 => ⟨.next ρ, fun n hn => by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have l : xs.length = us.length := by rw [hx]; simp
      have i : us.length < 2147483648 := by omega
      runs [loop, h1, h2, lt32, l, i, s32 i], .inr ⟨rfl, ρ, rfl, h5⟩⟩
  | v :: vs, us, b :: bs, ρ, hx, hs, h1, h2, h3, h4, h5 => by
    have l : xs.length = us.length + (vs.length + 1) := by rw [hx]; simp
    have i : us.length < 2147483648 := by omega
    have q : us.length < xs.length := by omega
    have g : xs[us.length]? = some v := by rw [hx]; simp
    have g : xs[us.length]'q = v := by rw [List.getElem?_eq_getElem q] at g; exact Option.some.inj g
    have a : us.length + 1 < 4294967296 := by omega
    have e0 := hs.1
    cases b
    · obtain ⟨c, e, l1⟩ := badArray_loop fx vs (us ++ [v]) bs (("i", .fix 32 (us.length + 1)) :: ρ) (by rw [hx]; simp) hs.2 (by simp [List.lookup, h1]) (by simp [List.lookup]) (by simp [List.lookup, h3]) (by simp [List.lookup, h4]) (by simp [List.lookup, h5])
      refine ⟨c, fun n hn => ?_, by simpa using l1⟩
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [show n + ((v :: vs).length + 20) = n + vs.length + 20 + 1 by simp; omega, loop, ← e (n + vs.length + 20) (by omega)]
      runs [h1, h2, h3, lt32, i, q, fx, s32 i, s32 fx, g, e0, add32 a]
    · refine ⟨_, fun n hn => ?_, .inl ⟨by simp, rfl⟩⟩
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [show n + ((v :: vs).length + 20) = n + vs.length + 20 + 1 by simp; omega, loop]
      runs [h1, h2, h3, h4, lt32, i, q, fx, s32 i, s32 fx, g, e0]
theorem badArray_is {k : Nat} {xs : List Val} {bs : List Bool} (fx : xs.length < 2147483648) (hs : Says h k xs bs) : Returns (rtMod mine h) "badArray" [.tup xs, .fn k] (.bool (bs.any id)) := ⟨xs.length + 40, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 40 _) hn)
  obtain ⟨c, e, l⟩ := badArray_loop (mine := mine) fx xs [] bs [("i", .fix 32 0), ("xs", .tup xs), ("bad", .fn k)] (by simp) hs (by simp [List.lookup]) (by simp [List.lookup]) (by simp [List.lookup]) (by simp [List.lookup]) (by simp [List.lookup])
  have e := e (n + 35) (by omega)
  rw [rtMod] at e
  rcases l with ⟨l, rfl⟩ | ⟨l, ρ', rfl, l'⟩ <;> rw [l]
  · runs [at_badArray, e]
  · runs [at_badArray, e, l']⟩
theorem badArray_null {k : Nat} : Returns (rtMod mine h) "badArray" [.nil, .fn k] (.bool true) := ⟨20, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  runs [at_badArray]⟩
theorem badList_loop {k : Nat} : ∀ (vs : List Val) (bs : List Bool) (ρ : Env), Says h k vs bs → ρ.lookup "l" = some (ofItems vs) → ρ.lookup "bad" = some (.fn k) → ρ.lookup "true" = none → ρ.lookup "false" = none →
    ∃ c, (∀ n, vs.length + 20 ≤ n → loop n (rtMod mine h) ρ (.un "!" (.isNull (.id "l"))) [.ifS (.call (.id "bad") [.mem (.id "l") "head"]) [.ret (.id "true")] [], .set "l" (.mem (.id "l") "tail")] = some (.ok c)) ∧ Ends c (bs.any id)
  | [], [], ρ, _, h1, _, _, h5 => ⟨.next ρ, fun n hn => by obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn; runs [loop, h1, ofItems], .inr ⟨rfl, ρ, rfl, h5⟩⟩
  | v :: vs, b :: bs, ρ, hs, h1, h3, h4, h5 => by
    rw [ofItems_cons] at h1
    have e0 := hs.1
    cases b
    · obtain ⟨c, e, l1⟩ := badList_loop vs bs (("l", ofItems vs) :: ρ) hs.2 (by simp [List.lookup]) (by simp [List.lookup, h3]) (by simp [List.lookup, h4]) (by simp [List.lookup, h5])
      refine ⟨c, fun n hn => ?_, by simpa using l1⟩
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [show n + ((v :: vs).length + 20) = n + vs.length + 20 + 1 by simp; omega, loop, ← e (n + vs.length + 20) (by omega)]
      runs [h1, h3, e0]
    · refine ⟨_, fun n hn => ?_, .inl ⟨by simp, rfl⟩⟩
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [show n + ((v :: vs).length + 20) = n + vs.length + 20 + 1 by simp; omega, loop]
      runs [h1, h3, h4, e0]
theorem badList_is {k : Nat} {vs : List Val} {bs : List Bool} (hs : Says h k vs bs) : Returns (rtMod mine h) "badList" [ofItems vs, .fn k] (.bool (bs.any id)) := ⟨vs.length + 40, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 40 _) hn)
  obtain ⟨c, e, l⟩ := badList_loop (mine := mine) vs bs [("l", ofItems vs), ("bad", .fn k)] hs (by simp [List.lookup]) (by simp [List.lookup]) (by simp [List.lookup]) (by simp [List.lookup])
  have e := e (n + 37) (by omega)
  rw [rtMod] at e
  rcases l with ⟨l, rfl⟩ | ⟨l, ρ', rfl, l'⟩ <;> rw [l]
  · runs [at_badList, e]
  · runs [at_badList, e, l']⟩
theorem hostResult_is {k : Nat} {v p : Val} (hv : h k [v] = some (.bool false)) : Returns (rtMod mine h) "hostResult" [v, .fn k, p] v := ⟨20, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  runs [at_hostResult, hv]⟩

/-! ## All of them -/

/-- The name in Rt.java of a method that generated code calls. -/
def own (f : String) : Option String := ((rt.map (·.name)).find? fun g => "Rt." ++ g == f)
theorem own_eq {f g} (e : own f = some g) : f = "Rt." ++ g := (eq_of_beq (List.find?_some (p := fun g => "Rt." ++ g == f) e)).symm
theorem items_is {l vs} (e : items l = some vs) : l = ofItems vs := Model.Runtime.ofItems_of e
theorem nat_fits {i : Int} (hi : 0 ≤ i) (f : Fits (.int i)) : bitLength i.toNat < 2147483648 := by
  rw [show i.toNat = i.natAbs by omega]; exact f
/-- What the model says that a function of Rt.java gives, the function that was read from Rt.java returns, where Java has room for it. -/
theorem fn_returns {f g : String} {vs : List Val} {v : Val} (e : Model.fn f vs = some v) (hg : own f = some g)
    (fs : ∀ u ∈ vs, Fits u) (fv : Fits v) : Returns (rtMod mine h) g vs v := by
  have hf := own_eq hg; subst hf; clear hg
  have known : ∀ {x : String}, "Rt." ++ g = "Rt." ++ x → g = x := fun e => (String.append_right_inj _).1 e
  have never : ∀ {x : String}, "Rt." ++ g = x → x.toList.take 3 ≠ ['R', 't', '.'] → False := fun e h => h (by rw [← e, String.toList_append]; rfl)
  unfold Model.fn at e
  split at e
  case h_1 hf | h_2 hf | h_3 hf | h_4 hf => exact (never hf (by decide)).elim
  case h_5 a b hf =>
    obtain rfl := known (x := "natSub") hf
    cases e; exact natSub_is a b
  case h_6 a b hf =>
    obtain rfl := known (x := "natDiv") hf
    split at e <;> cases e
    rename_i p
    exact natDiv_is p.1 p.2 (nat_fits p.1 (fs _ (.head _))) (nat_fits p.2 (fs _ (.tail _ (.head _))))
  case h_7 a b hf =>
    obtain rfl := known (x := "natMod") hf
    split at e <;> cases e
    rename_i p
    exact natMod_is p.1 p.2 (nat_fits p.1 (fs _ (.head _))) (nat_fits p.2 (fs _ (.tail _ (.head _))))
  case h_8 a b hf =>
    obtain rfl := known (x := "intDiv") hf
    cases e; exact intDiv_is a b
  case h_9 a b hf =>
    obtain rfl := known (x := "intMod") hf
    cases e; exact intMod_is a b
  case h_10 a hf =>
    obtain rfl := known (x := "intToNat") hf
    cases e; exact intToNat_is a
  case h_11 k hf =>
    obtain rfl := known (x := "ofU64") hf
    cases e; exact ofU64_is (fs (.fix 64 k) (.head _))
  case h_12 i hf =>
    obtain rfl := known (x := "charOfNat") hf
    split at e <;> cases e
    rename_i p
    exact charOfNat_is p (nat_fits p (fs _ (.head _)))
  case h_13 a b hf =>
    obtain rfl := known (x := "strLt") hf
    cases e; exact strLt_is (fs (.str a) (.head _)) (fs (.str b) (.tail _ (.head _)))
  case h_14 s hf =>
    obtain rfl := known (x := "chars") hf
    cases e; exact chars_is (fs (.str s) (.head _))
  case h_15 l hf =>
    obtain rfl := known (x := "string") hf
    obtain ⟨vs, h1, e⟩ := Option.bind_eq_some_iff.1 e; obtain ⟨ns, h2, rfl⟩ := Option.map_eq_some_iff.1 e; rw [items_is h1]; exact string_is h2
  case h_16 hf =>
    obtain rfl := known (x := "empty") hf
    cases e; exact empty_is
  case h_17 xs i v hf =>
    obtain rfl := known (x := "set") hf
    split at e <;> cases e; exact set_is v ‹_› (fs (.tup xs) (.head _))
  case h_18 xs v hf =>
    obtain rfl := known (x := "push") hf
    cases e; exact push_is v (by have : (xs ++ [v]).length < 2147483648 := fv; simpa using this)
  case h_19 xs ys hf =>
    obtain rfl := known (x := "append") hf
    cases e; exact append_is (by have : (xs ++ ys).length < 2147483648 := fv; simpa using this)
  case h_20 xs i j hf =>
    obtain rfl := known (x := "slice") hf
    split at e <;> cases e
    rename_i p
    exact slice_is p (nat_fits p.1 (fs _ (.tail _ (.head _)))) (nat_fits p.2 (fs _ (.tail _ (.tail _ (.head _))))) (fs (.tup xs) (.head _))
  case h_21 l hf =>
    obtain rfl := known (x := "array") hf
    obtain ⟨vs, h1, rfl⟩ := Option.map_eq_some_iff.1 e; rw [items_is h1]; exact array_is fv
  case h_22 xs hf =>
    obtain rfl := known (x := "listOf") hf
    cases e; exact listOf_is (fs (.tup xs) (.head _))
  case h_23 l hf =>
    obtain rfl := known (x := "reverse") hf
    obtain ⟨vs, h1, rfl⟩ := Option.map_eq_some_iff.1 e; rw [items_is h1]; exact reverse_is vs
  case h_24 l r hf =>
    obtain rfl := known (x := "reverseOnto") hf
    obtain ⟨vs, h1, rfl⟩ := Option.map_eq_some_iff.1 e; rw [items_is h1]; exact ⟨_, reverseOnto_calls vs r⟩
  case h_25 xs hf =>
    obtain rfl := known (x := "Array.copyOf") hf
    cases e; exact copyOf_is (fs (.tup xs) (.head _))
  case h_26 v hf =>
    obtain rfl := known (x := "badNat") hf
    split at e <;> cases e
    · exact badNat_null
    · exact badNat_is _
  case h_27 v hf =>
    obtain rfl := known (x := "badChar") hf
    split at e <;> cases e
    · exact badChar_null
    · rename_i c; exact badChar_is (fs (.fix 32 c) (.head _))
  case h_28 v hf =>
    obtain rfl := known (x := "badString") hf
    split at e <;> cases e
    · exact badString_null
    · rename_i s; exact badString_is (fs (.str s) (.head _))
  all_goals (cases e; done)

/-- How a function that is given the check `k` is called with `v`; `p` is a text for an error. -/
def args (g : String) (v : Val) (k : Nat) (p : Val) : List Val := if g = "hostResult" then [v, .fn k, p] else [v, .fn k]
theorem heads_is : ∀ {v : Val}, (heads v).2 = true → v = ofItems (heads v).1 := by
  intro v; fun_induction heads v with
  | case1 => intro _; rfl
  | case2 a t ih => intro e; exact congrArg (cons a) (ih e)
  | case3 => intro e; cases e
/-- And those that are given a check. -/
theorem given_returns {f g : String} {k : Nat} {v w : Val} {vs us : List Val} (p : Val)
    (hp : Model.parts f v = some vs) (hu : vs.mapM (fun v => h k [v]) = some us) (hw : Model.whole f v us = some w) (hg : own f = some g) (fv : Fits v) : Returns (rtMod mine h) g (args g v k p) w := by
  have hf := own_eq hg; subst hf; clear hg
  have known : ∀ {x : String}, "Rt." ++ g = "Rt." ++ x → g = x := fun e => (String.append_right_inj _).1 e
  obtain ⟨bs, hb, hw⟩ := Option.bind_eq_some_iff.1 hw
  have hs := says hu hb
  unfold Model.parts at hp
  split at hp
  case h_1 v' _ _ hf hw =>
    obtain rfl := known (x := "hostResult") hf
    cases hp
    replace hw : (if bs.any id then none else some v') = some w := hw
    split at hw <;> cases hw
    rename_i hn
    match bs, hs, hn with
    | [b], hs, hn => cases b; exact hostResult_is hs.1; simp at hn
  case h_2 vs' hf hw =>
    obtain rfl := known (x := "badArray") hf
    cases hp
    cases (show some (Val.bool (bs.any id)) = some w from hw)
    exact badArray_is fv hs
  case h_3 hf hw =>
    obtain rfl := known (x := "badArray") hf
    cases hp
    cases (show some (Val.bool true) = some w from hw)
    exact badArray_null
  case h_4 v' _ _ hf hw =>
    obtain rfl := known (x := "badList") hf
    cases hp
    replace hw : (if (heads v').2 then some (Val.bool (bs.any id)) else none) = some w := hw
    split at hw <;> cases hw
    rename_i he
    have := badList_is (mine := mine) hs
    rw [← heads_is he] at this
    exact this
  case h_5 => cases hp
end Leanto.Backend.Java.Rt
