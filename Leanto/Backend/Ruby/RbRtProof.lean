import Leanto.Backend.Ruby.RbRt
import Leanto.Backend.Ruby.RbRuntime
/-!
# What the model says of rt.rb is what rt.rb does

RbModel.lean says what each function of rt.rb gives (`fn`, `parts`). Here, where it has a value, a call of the function that was read
from rt.rb returns that value. `Kinds`: what is taken of the question whether a value is of a class.
-/
namespace Leanto.Backend.Ruby.Rt
open Leanto.Backend.Dyn (Val Env clsVal)
open Leanto.Backend.Dyn.Rt
open Leanto.Backend.Ruby.Model (ofItems items)
open Correctness.Runtime.Ruby

/-- Ruby's own values are of Ruby's own classes, and an object of its class. -/
structure Kinds (is : Val → String → Bool) : Prop where
  int : ∀ i, is (.int i) "::Integer" = true
  str : ∀ s, is (.str s) "::String" = true
  tup : ∀ vs, is (.tup vs) "::Array" = true
  cons : ∀ fs, is (.data "Rt::Cons" fs) "Rt::Cons" = true
variable {is : Val → String → Bool} {h : Nat → List Val → Option Val}

/-! ## Where the names are -/

theorem at_nat : rt.find? (·.name == "nat") = some (rb_rt_function "nat") := by rfl
theorem at_int : rt.find? (·.name == "int") = some (rb_rt_function "int") := by rfl
theorem at_bool : rt.find? (·.name == "bool") = some (rb_rt_function "bool") := by rfl
theorem at_is : rt.find? (·.name == "is") = some (rb_rt_function "is") := by rfl
theorem at_optional : rt.find? (·.name == "optional") = some (rb_rt_function "optional") := by rfl
theorem at_one_of : rt.find? (·.name == "one_of") = some (rb_rt_function "one_of") := by rfl
theorem at_unsigned : rt.find? (·.name == "unsigned") = some (rb_rt_function "unsigned") := by rfl
theorem at_char : rt.find? (·.name == "char") = some (rb_rt_function "char") := by rfl
theorem at_string : rt.find? (·.name == "string") = some (rb_rt_function "string") := by rfl
theorem at_pair : rt.find? (·.name == "pair") = some (rb_rt_function "pair") := by rfl
theorem at_array_of : rt.find? (·.name == "array_of") = some (rb_rt_function "array_of") := by rfl
theorem at_all : rt.find? (·.name == "all") = some (rb_rt_function "all") := by rfl
theorem at_nats : rt.find? (·.name == "nats") = some (rb_rt_function "nats") := by rfl
theorem at_list_of : rt.find? (·.name == "list_of") = some (rb_rt_function "list_of") := by rfl
theorem at_nat_sub : rt.find? (·.name == "nat_sub") = some (rb_rt_function "nat_sub") := by rfl
theorem at_nat_div : rt.find? (·.name == "nat_div") = some (rb_rt_function "nat_div") := by rfl
theorem at_nat_mod : rt.find? (·.name == "nat_mod") = some (rb_rt_function "nat_mod") := by rfl
theorem at_int_div : rt.find? (·.name == "int_div") = some (rb_rt_function "int_div") := by rfl
theorem at_int_mod : rt.find? (·.name == "int_mod") = some (rb_rt_function "int_mod") := by rfl
theorem at_int_to_nat : rt.find? (·.name == "int_to_nat") = some (rb_rt_function "int_to_nat") := by rfl
theorem at_chars : rt.find? (·.name == "chars") = some (rb_rt_function "chars") := by rfl
theorem at_str : rt.find? (·.name == "str") = some (rb_rt_function "str") := by rfl
theorem at_char_of_nat : rt.find? (·.name == "char_of_nat") = some (rb_rt_function "char_of_nat") := by rfl
theorem at_arr_set : rt.find? (·.name == "arr_set") = some (rb_rt_function "arr_set") := by rfl
theorem at_arr_slice : rt.find? (·.name == "arr_slice") = some (rb_rt_function "arr_slice") := by rfl
theorem at_array : rt.find? (·.name == "array") = some (rb_rt_function "array") := by rfl
theorem at_list : rt.find? (·.name == "list") = some (rb_rt_function "list") := by rfl
theorem at_reverse : rt.find? (·.name == "reverse") = some (rb_rt_function "reverse") := by rfl
theorem at_reverse_onto : rt.find? (·.name == "reverse_onto") = some (rb_rt_function "reverse_onto") := by rfl
theorem no_refuse : rt.find? (·.name == "refuse") = none := by rfl
theorem new_cons (a b : Val) : new "Rt::Cons" [a, b] = some (.data "Rt::Cons" [("head", a), ("tail", b)]) := by rfl
attribute [local irreducible] rt

/-- What running code asks for: each form of it, one step of fuel at a time. -/
macro "runs" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| simp [call, vars, run, step, eval, evals, apply, andThen, ok, rtMod, List.lookup, Model.global, binop, Model.binop,
  field, method, Model.unop, Dyn.isNil, Model.index, new_cons, setIn, pushIn, no_refuse, clsVal, Model.cls?, $ts,*])
/-- `runs` of one call, where what it calls is known: that isn't opened. -/
macro "runs1" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (rw [call]; simp [vars, run, step, eval, evals, apply, andThen, ok, rtMod, List.lookup, Model.global, binop, Model.binop,
  field, method, Model.unop, Dyn.isNil, Model.index, new_cons, setIn, pushIn, no_refuse, clsVal, Model.cls?, $ts,*]))

/-! ## Numbers -/

theorem nat_sub (a b : Int) : Returns (rtMod is h) "nat_sub" [.int a, .int b] (.int (rb_nat_sub a b)) := ⟨20, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  by_cases e : b < a <;> runs [at_nat_sub, rb_nat_sub, e]⟩
theorem nat_div (a b : Int) : Returns (rtMod is h) "nat_div" [.int a, .int b] (.int (rb_nat_div a b)) := ⟨20, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  by_cases e : b = 0 <;> runs [at_nat_div, rb_nat_div, e]⟩
theorem nat_mod (a b : Int) : Returns (rtMod is h) "nat_mod" [.int a, .int b] (.int (rb_nat_mod a b)) := ⟨20, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  by_cases e : b = 0 <;> runs [at_nat_mod, rb_nat_mod, e]⟩
theorem int_div (a b : Int) : Returns (rtMod is h) "int_div" [.int a, .int b] (.int (rb_int_div a b)) := ⟨20, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  by_cases e : b = 0
  · runs [at_int_div, rb_int_div, e]
  · by_cases e' : b * HostRbFloorDiv a b ≤ a <;> runs [at_int_div, rb_int_div, e, e']⟩
theorem int_mod (a b : Int) : Returns (rtMod is h) "int_mod" [.int a, .int b] (.int (rb_int_mod a b)) := ⟨20, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  by_cases e : b = 0
  · runs [at_int_mod, rb_int_mod, e]
  · have e' : ¬ HostRbAbs b = 0 := by unfold HostRbAbs; split <;> omega
    runs [at_int_mod, rb_int_mod, e, e']⟩
theorem int_to_nat (a : Int) : Returns (rtMod is h) "int_to_nat" [.int a] (.int (if a < 0 then 0 else a)) := ⟨20, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  by_cases e : a < 0 <;> runs [at_int_to_nat, e]⟩
theorem char_of_nat_calls (i : Int) (n : Nat) (hn : 20 ≤ n) : call n (rtMod is h) "char_of_nat" [.int i] = some (.ok (.int (if i < 0xD800 ∨ (0xDFFF < i ∧ i ≤ 0x10FFFF) then i else 0))) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  by_cases a : i < 55296 <;> by_cases b : 57343 < i <;> by_cases c : i ≤ 1114111 <;> runs [at_char_of_nat, a, b, c]

/-! ## Lists -/

theorem ofItems_cons (v vs r) : ofItems (v :: vs) r = .data "Rt::Cons" [("head", v), ("tail", ofItems vs r)] := rfl
/-- What a loop leaves: `x` has the value `v`, and the variables that aren't in `ys` have what they had. -/
def Left (ρ ρ' : Env) (ys : List String) (x : String) (v : Val) : Prop := ρ'.lookup x = some v ∧ ∀ y, y ∉ ys → ρ'.lookup y = ρ.lookup y
theorem look_ne {x y : String} {v : Val} {ρ : Env} (h : y ≠ x) : List.lookup y ((x, v) :: ρ) = ρ.lookup y := by
  rw [List.lookup, beq_eq_false_iff_ne.2 h]

/-- `until l.nil?; r << l.head; l = l.tail; end` -/
theorem array_loop : ∀ (vs r : List Val) (ρ : Env), ρ.lookup "l" = some (ofItems vs) → ρ.lookup "r" = some (.tup r) →
    ∃ ρ', (∀ n, vs.length + 15 ≤ n → loop n (rtMod is h) ρ (.un "!" (.isNull (.id "l"))) [.push "r" (.mem (.id "l") "head"), .set "l" (.mem (.id "l") "tail")] = some (.ok (.next ρ'))) ∧
      Left ρ ρ' ["l", "r"] "r" (.tup (r ++ vs))
  | [], r, ρ, h1, h2 => ⟨ρ, fun n hn => by obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn; runs [loop, h1, ofItems], by simp [h2], fun _ _ => rfl⟩
  | v :: vs, r, ρ, h1, h2 => by
    rw [ofItems_cons] at h1
    obtain ⟨ρ', e, l1, l2⟩ := array_loop vs (r ++ [v]) (("l", ofItems vs) :: ("r", .tup (r ++ [v])) :: ρ) (by simp [List.lookup]) (by simp [List.lookup])
    refine ⟨ρ', fun n hn => ?_, by simpa using l1, fun y hy => ?_⟩
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [show n + ((v :: vs).length + 15) = n + vs.length + 15 + 1 by simp; omega, loop, ← e (n + vs.length + 15) (by omega)]
      runs [h1, h2]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
      rw [l2 y (by simp [hy]), look_ne hy.1, look_ne hy.2]
theorem array_calls (vs : List Val) (n : Nat) (hn : vs.length + 30 ≤ n) : call n (rtMod is h) "array" [ofItems vs] = some (.ok (.tup vs)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 30 _) hn)
  obtain ⟨ρ', e, l1, l2⟩ := array_loop (is := is) (h := h) vs [] [("r", .tup []), ("l", ofItems vs)] (by simp [List.lookup]) (by simp [List.lookup])
  have e := e (n + 26) (by omega)
  simp only [rtMod] at e
  simp only [List.nil_append] at l1
  runs [at_array, e, l1]
theorem str {vs : List Val} {ns : List Nat} (hs : Model.chars? vs = some ns) : Returns (rtMod is h) "str" [ofItems vs] (.str (String.ofList (ns.map Char.ofNat))) := ⟨vs.length + 60, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 60 _) hn)
  have a := array_calls (is := is) (h := h) vs (n + 54) (by omega)
  rw [rtMod] at a
  runs1 [at_str, at_array, a, hs]⟩

/-- `until l.nil?; rest = Cons.new(l.head, rest); l = l.tail; end` -/
theorem onto_loop : ∀ (vs : List Val) (r : Val) (ρ : Env), ρ.lookup "l" = some (ofItems vs) → ρ.lookup "rest" = some r →
    ∃ ρ', (∀ n, vs.length + 15 ≤ n → loop n (rtMod is h) ρ (.un "!" (.isNull (.id "l"))) [.set "rest" (.new "Rt::Cons" [.mem (.id "l") "head", .id "rest"]), .set "l" (.mem (.id "l") "tail")] = some (.ok (.next ρ'))) ∧
      ρ'.lookup "rest" = some (ofItems vs.reverse r)
  | [], r, ρ, h1, h2 => ⟨ρ, fun n hn => by obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn; runs [loop, h1, ofItems], by simp [h2, ofItems]⟩
  | v :: vs, r, ρ, h1, h2 => by
    rw [ofItems_cons] at h1
    obtain ⟨ρ', e, l1⟩ := onto_loop vs (Model.cons v r) (("l", ofItems vs) :: ("rest", Model.cons v r) :: ρ) (by simp [List.lookup]) (by simp [List.lookup])
    refine ⟨ρ', fun n hn => ?_, by rw [l1, List.reverse_cons]; simp [ofItems]⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [show n + ((v :: vs).length + 15) = n + vs.length + 15 + 1 by simp; omega, loop, ← e (n + vs.length + 15) (by omega)]
    runs [h1, h2, Model.cons]
theorem reverse_onto_calls (vs : List Val) (r : Val) (n : Nat) (hn : vs.length + 30 ≤ n) : call n (rtMod is h) "reverse_onto" [ofItems vs, r] = some (.ok (ofItems vs.reverse r)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 30 _) hn)
  obtain ⟨ρ', e, l1⟩ := onto_loop (is := is) (h := h) vs r [("l", ofItems vs), ("rest", r)] (by simp [List.lookup]) (by simp [List.lookup])
  have e := e (n + 27) (by omega)
  rw [rtMod] at e
  runs [at_reverse_onto, e, l1]
theorem reverse (vs : List Val) : Returns (rtMod is h) "reverse" [ofItems vs] (ofItems vs.reverse) := ⟨vs.length + 60, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 60 _) hn)
  have a := reverse_onto_calls (is := is) (h := h) vs .nil (n + 55) (by omega)
  rw [rtMod] at a
  runs1 [at_reverse, at_reverse_onto, a]⟩

/-- `r = Cons.new(xs[i], r) while (i -= 1) >= 0`, where `k` are left. -/
theorem list_loop (xs : List Val) : ∀ (k : Nat) (r : Val) (ρ : Env), k ≤ xs.length → ρ.lookup "xs" = some (.tup xs) → ρ.lookup "i" = some (.int ((k : Int) - 1)) → ρ.lookup "r" = some r →
    ∃ ρ', (∀ n, k + 15 ≤ n → loop n (rtMod is h) ρ (.bin ">=" (.id "i") (.int 0)) [.set "r" (.new "Rt::Cons" [.idx (.id "xs") (.id "i"), .id "r"]), .set "i" (.bin "-" (.id "i") (.int 1))] = some (.ok (.next ρ'))) ∧
      ρ'.lookup "r" = some (ofItems (xs.take k) r)
  | 0, r, ρ, _, h1, h2, h3 => ⟨ρ, fun n hn => by obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn; runs [loop, h2], by simp [h3, ofItems]⟩
  | k + 1, r, ρ, hk, h1, h2, h3 => by
    rw [show ((k + 1 : Nat) : Int) - 1 = k by omega] at h2
    have hx : xs[k]? = some xs[k] := List.getElem?_eq_getElem (by omega)
    obtain ⟨ρ', e, l1⟩ := list_loop xs k (Model.cons xs[k] r) (("i", .int ((k : Int) - 1)) :: ("r", Model.cons xs[k] r) :: ρ) (by omega) (by simp [List.lookup, h1]) (by simp [List.lookup]) (by simp [List.lookup])
    refine ⟨ρ', fun n hn => ?_, by rw [l1, List.take_succ_eq_append_getElem (show k < xs.length by omega)]; simp only [ofItems, List.foldr_append]; rfl⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [show n + (k + 1 + 15) = n + k + 15 + 1 by omega, loop, ← e (n + k + 15) (by omega)]
    runs [h1, h2, h3, hx, Model.cons]
theorem list_calls (xs : List Val) (n : Nat) (hn : xs.length + 30 ≤ n) : call n (rtMod is h) "list" [.tup xs] = some (.ok (ofItems xs)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 30 _) hn)
  obtain ⟨ρ', e, l1⟩ := list_loop (is := is) (h := h) xs xs.length .nil [("i", .int ((xs.length : Int) - 1)), ("i", .int xs.length), ("r", .nil), ("xs", .tup xs)] (Nat.le_refl _) (by simp [List.lookup]) (by simp [List.lookup]) (by simp [List.lookup])
  have e := e (n + 24) (by omega)
  rw [rtMod] at e
  rw [List.take_length] at l1
  runs [at_list, e, l1]
theorem chars (s : String) : Returns (rtMod is h) "chars" [.str s] (ofItems (s.toList.map fun c => .int c.toNat)) := ⟨s.toList.length + 60, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 60 _) hn)
  have a := list_calls (is := is) (h := h) (s.toList.map fun c => .int c.toNat) (n + 55) (by simp at hn ⊢; omega)
  rw [rtMod] at a
  runs1 [at_chars, at_list, a]⟩

/-! ## Arrays -/

theorem arr_set {xs : List Val} {i : Int} (v : Val) (hi : 0 ≤ i ∧ i.toNat < xs.length) : Returns (rtMod is h) "arr_set" [.tup xs, .int i, v] (.tup (xs.set i.toNat v)) := ⟨20, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  runs [at_arr_set, hi]⟩
theorem arr_slice {xs : List Val} {a b : Int} (hi : 0 ≤ a ∧ 0 ≤ b) : Returns (rtMod is h) "arr_slice" [.tup xs, .int a, .int b] (.tup ((xs.drop a.toNat).take (b.toNat - a.toNat))) := ⟨30, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e := Model.Runtime.arr_slice (is := is) (xs := xs) (a := a) (b := b) (v := .tup ((xs.drop a.toNat).take (b.toNat - a.toNat))) (by simp [Model.fn, hi])
  rw [← Option.some.inj e]; clear e
  unfold Model.Runtime.rt_arr_slice
  by_cases c : (xs.length : Int) < b
  · by_cases d : (xs.length : Int) ≤ a
    · runs [at_arr_slice, c, d]
    · have x1 : a.toNat ≤ xs.length := by omega
      have x2 : a ≤ xs.length := by omega
      runs [at_arr_slice, c, d, slice, hi, x1, x2]
  · by_cases d : b ≤ a
    · runs [at_arr_slice, c, d]
    · have x1 : a.toNat ≤ xs.length := by omega
      have x2 : a ≤ b := by omega
      runs [at_arr_slice, c, d, slice, hi, x1, x2]⟩

/-! ## Checks -/

theorem nat_check (K : Kinds is) {v : Val} (hv : Model.isNat v = true) (p : Val) : Returns (rtMod is h) "nat" [v, p] v := ⟨20, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  cases v <;> simp [Model.isNat] at hv
  runs [at_nat, K.int, hv]⟩
theorem int_check (K : Kinds is) (i : Int) (p : Val) : Returns (rtMod is h) "int" [.int i, p] (.int i) := ⟨20, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  runs [at_int, K.int]⟩
theorem bool_check (b : Bool) (p : Val) : Returns (rtMod is h) "bool" [.bool b, p] (.bool b) := ⟨20, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  cases b <;> runs [at_bool]⟩
theorem string_check (K : Kinds is) (s : String) (p : Val) : Returns (rtMod is h) "string" [.str s, p] (.str s) := ⟨30, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  runs [at_string, K.str]⟩
theorem char_check (K : Kinds is) {i : Int} (hi : 0 ≤ i ∧ i.toNat.isValidChar) (p : Val) : Returns (rtMod is h) "char" [.int i, p] (.int i) := ⟨60, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have a := char_of_nat_calls (is := is) (h := h) i (n + 52) (by omega)
  have c : (if i < 0xD800 ∨ (0xDFFF < i ∧ i ≤ 0x10FFFF) then i else 0) = i := by have := hi.2; unfold Nat.isValidChar at this; rw [ite_eq_left_iff]; omega
  rw [rtMod, c] at a
  runs1 [at_char, at_char_of_nat, K.int, hi.1, a]⟩
theorem unsigned_check (K : Kinds is) {i w : Int} (hi : 0 ≤ i ∧ 0 ≤ w ∧ i.toNat < 2 ^ w.toNat) (p : Val) : Returns (rtMod is h) "unsigned" [.int i, .int w, p] (.int i) := ⟨30, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have c : (Model.Runtime.HostRbBitLength i.toNat : Int) ≤ w := by have := (Model.Runtime.bits_le _ _).2 hi.2.2; omega
  runs [at_unsigned, K.int, hi.1, c]⟩
theorem is_calls {v : Val} {c : String} (hv : is v c = true) (p : Val) (n : Nat) (hn : 20 ≤ n) : call n (rtMod is h) "is" [v, clsVal c, p] = some (.ok v) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  runs [at_is, hv]
theorem optional_check {v : Val} {c : String} (hv : (Dyn.isNil v || is v c) = true) (p : Val) : Returns (rtMod is h) "optional" [v, clsVal c, p] v := ⟨20, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  cases v <;> simp [Dyn.isNil] at hv <;> runs [at_optional, hv]⟩
theorem one_of_check {s : String} {vs : List Val} {ss : List String} (h1 : Model.syms? vs = some ss) (h2 : ss.contains s = true) (p : Val) : Returns (rtMod is h) "one_of" [.sym s, .tup vs, p] (.sym s) := ⟨20, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  runs1 [at_one_of, h1]
  simp at h2; simp [h2]⟩
section
attribute [-simp] List.all_eq_true
theorem all_check (K : Kinds is) {vs : List Val} {c : String} (hv : vs.all (is · c) = true) (p : Val) : Returns (rtMod is h) "all" [.tup vs, clsVal c, p] (.tup vs) := ⟨30, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hv : (vs.all fun x => is x c) = true := hv
  runs1 [at_all, K.tup, hv]⟩
theorem ints_of : ∀ {vs : List Val}, vs.all Model.isNat = true → ∃ is : List Int, vs = is.map Val.int ∧ ints? vs = some is ∧ ∀ i ∈ is, 0 ≤ i
  | [], _ => ⟨[], rfl, rfl, nofun⟩
  | v :: vs, e => by
    simp only [List.all_cons, Bool.and_eq_true] at e
    obtain ⟨is, rfl, e', e''⟩ := ints_of e.2
    cases v <;> simp [Model.isNat] at e
    rename_i i
    exact ⟨i :: is, rfl, by rw [ints?, e']; rfl, fun j hj => by rcases List.mem_cons.1 hj with rfl | hj; exact e.1; exact e'' j hj⟩
theorem nats_check (K : Kinds is) {vs : List Val} (hv : vs.all Model.isNat = true) (p : Val) : Returns (rtMod is h) "nats" [.tup vs, p] (.tup vs) := ⟨40, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨js, rfl, e, pos⟩ := ints_of hv
  have a : ∀ js : List Int, (js.all ((fun x => is x "::Integer") ∘ Val.int)) = true := fun js => List.all_eq_true.2 fun i _ => K.int i
  cases js with
  | nil => runs1 [at_nats, K.tup]
  | cons j js =>
    obtain ⟨m, hm⟩ : ∃ m, (j :: js).min? = some m := ⟨_, rfl⟩
    have hm' := pos _ (List.min?_eq_some_iff.1 hm).1
    simp only [List.map_cons] at e
    runs1 [at_nats, K.tup, K.int, a, e, hm, hm']⟩

end

/-! ## Functions that are given a block -/

theorem pair_check (K : Kinds is) {k : Nat} {vs : List Val} {u : Val} (hl : vs.length = 2) (hu : h k [.tup vs] = some u) (p : Val) : Returns (rtMod is h) "pair" [.tup vs, p, .fn k] (.tup vs) := ⟨30, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  runs [at_pair, K.tup, hl, hu]⟩
theorem each_block {k : Nat} : ∀ (vs us : List Val) (ρ : Env), ρ.lookup "&" = some (.fn k) → vs.mapM (fun v => h k [v]) = some us →
    ∃ ρ', (∀ n, vs.length + 15 ≤ n → each n (rtMod is h) ρ "each" vs [.run (.call (.id "&") [.id "each"])] = some (.ok (.next ρ'))) ∧ ∀ y, y ≠ "each" → ρ'.lookup y = ρ.lookup y
  | [], _, ρ, h1, _ => ⟨ρ, fun n hn => by obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn; runs [each], fun _ _ => rfl⟩
  | v :: vs, us, ρ, h1, h2 => by
    rw [List.mapM_cons] at h2
    obtain ⟨u, e1, h2⟩ := Option.bind_eq_some_iff.1 h2
    obtain ⟨us', e2, _⟩ := Option.bind_eq_some_iff.1 h2
    obtain ⟨ρ', e, l⟩ := each_block vs us' (("each", v) :: ρ) (by simp [List.lookup, h1]) e2
    refine ⟨ρ', fun n hn => ?_, fun y hy => by rw [l y hy, look_ne hy]⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [show n + ((v :: vs).length + 15) = n + vs.length + 15 + 1 by simp; omega, each, ← e (n + vs.length + 15) (by omega)]
    runs [h1, e1]
theorem array_of_check (K : Kinds is) {k : Nat} {vs us : List Val} (hu : vs.mapM (fun v => h k [v]) = some us) (p : Val) : Returns (rtMod is h) "array_of" [.tup vs, p, .fn k] (.tup vs) := ⟨vs.length + 60, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 60 _) hn)
  obtain ⟨ρ', e, l⟩ := each_block (is := is) (h := h) vs us [("x", .tup vs), ("place", p), ("&", .fn k)] (by simp [List.lookup]) hu
  have a := is_calls (h := h) (K.tup vs) p (n + 55) (by omega)
  have e := e (n + 57) (by omega)
  have l1 : ρ'.lookup "x" = some (.tup vs) := (l "x" (by decide)).trans (by simp [List.lookup])
  rw [rtMod] at a e
  rw [clsVal] at a
  runs1 [at_array_of, at_is, a, e, l1]⟩
theorem list_of_loop (K : Kinds is) {k : Nat} {p : Val} : ∀ (vs us : List Val) (ρ : Env), ρ.lookup "l" = some (ofItems vs) → ρ.lookup "&" = some (.fn k) → ρ.lookup "is" = none → ρ.lookup "place" = some p →
    vs.mapM (fun v => h k [v]) = some us →
    ∃ ρ', (∀ n, vs.length + 40 ≤ n → loop n (rtMod is h) ρ (.un "!" (.isNull (.id "l"))) [.run (.call (.id "is") [.id "l", .cls "Rt::Cons", .id "place"]), .run (.call (.id "&") [.mem (.id "l") "head"]), .set "l" (.mem (.id "l") "tail")] = some (.ok (.next ρ'))) ∧
      ∀ y, y ≠ "l" → ρ'.lookup y = ρ.lookup y
  | [], _, ρ, h1, _, _, _, _ => ⟨ρ, fun n hn => by obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn; runs [loop, h1, ofItems], fun _ _ => rfl⟩
  | v :: vs, us, ρ, h1, h2, h3, h4, hu => by
    rw [ofItems_cons] at h1
    rw [List.mapM_cons] at hu
    obtain ⟨u, e1, hu⟩ := Option.bind_eq_some_iff.1 hu
    obtain ⟨us', e2, _⟩ := Option.bind_eq_some_iff.1 hu
    obtain ⟨ρ', e, l⟩ := list_of_loop K (p := p) vs us' (("l", ofItems vs) :: ρ) (by simp [List.lookup]) (by simp [List.lookup, h2]) (by simp [List.lookup, h3]) (by simp [List.lookup, h4]) e2
    refine ⟨ρ', fun n hn => ?_, fun y hy => by rw [l y hy, look_ne hy]⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have a := is_calls (h := h) (K.cons [("head", v), ("tail", ofItems vs)]) p (n + vs.length + 36) (by omega)
    rw [show n + ((v :: vs).length + 40) = n + vs.length + 40 + 1 by simp; omega, loop, ← e (n + vs.length + 40) (by omega)]
    rw [rtMod, clsVal] at a
    simp [vars, run, step, eval, evals, apply, andThen, ok, rtMod, List.lookup, Model.global, binop, Model.binop,
  field, method, Model.unop, Dyn.isNil, Model.index, new_cons, setIn, pushIn, no_refuse, clsVal, Model.cls?, at_is, h1, h2, h3, h4, a, e1]
theorem list_of_check (K : Kinds is) {k : Nat} {vs us : List Val} (hu : vs.mapM (fun v => h k [v]) = some us) (p : Val) : Returns (rtMod is h) "list_of" [ofItems vs, p, .fn k] (ofItems vs) := ⟨vs.length + 60, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 60 _) hn)
  obtain ⟨ρ', e, l⟩ := list_of_loop (h := h) K (p := p) vs us [("l", ofItems vs), ("x", ofItems vs), ("place", p), ("&", .fn k)] (by simp [List.lookup]) (by simp [List.lookup]) (by simp [List.lookup]) (by simp [List.lookup]) hu
  have e := e (n + 56) (by omega)
  have l1 : ρ'.lookup "x" = some (ofItems vs) := (l "x" (by decide)).trans (by simp [List.lookup])
  rw [rtMod] at e
  runs1 [at_list_of, e, l1]⟩

/-! ## All of them -/

/-- The name in rt.rb of a function that generated code calls. -/
def own (f : String) : Option String := ((rt.map (·.name)).find? fun g => "Rt." ++ g == f)
theorem own_eq {f g} (e : own f = some g) : f = "Rt." ++ g := (eq_of_beq (List.find?_some (p := fun g => "Rt." ++ g == f) e)).symm
theorem items_is {l vs} (e : items l = some vs) : l = ofItems vs := Model.Runtime.ofItems_of e
theorem passed {b : Bool} {v w : Val} (e : Model.pass b v = some w) : b = true ∧ v = w := by unfold Model.pass at e; split at e <;> cases e; exact ⟨‹_›, rfl⟩
theorem cls_is {v : Val} {c} (e : Model.cls? v = some c) : v = clsVal c := by unfold Model.cls? at e; split at e <;> cases e; rfl
/-- What the model says that a function of rt.rb gives, the function that was read from rt.rb returns. -/
theorem fn_returns (K : Kinds is) {f g : String} {vs : List Val} {v : Val} (e : Model.fn is f vs = some v) (hg : own f = some g) : Returns (rtMod is h) g vs v := by
  have hf := own_eq hg; subst hf; clear hg
  have known : ∀ {x : String}, "Rt." ++ g = "Rt." ++ x → g = x := fun e => (String.append_right_inj _).1 e
  unfold Model.fn at e
  split at e
  case h_1 a b hf =>
    obtain rfl := known (x := "nat_sub") hf
    cases e; exact nat_sub a b
  case h_2 a b hf =>
    obtain rfl := known (x := "nat_div") hf
    cases e; exact nat_div a b
  case h_3 a b hf =>
    obtain rfl := known (x := "nat_mod") hf
    cases e; exact nat_mod a b
  case h_4 a b hf =>
    obtain rfl := known (x := "int_div") hf
    cases e; exact int_div a b
  case h_5 a b hf =>
    obtain rfl := known (x := "int_mod") hf
    cases e; exact int_mod a b
  case h_6 a hf =>
    obtain rfl := known (x := "int_to_nat") hf
    cases e; exact int_to_nat a
  case h_7 s hf =>
    obtain rfl := known (x := "chars") hf
    cases e; exact chars s
  case h_8 l hf =>
    obtain rfl := known (x := "str") hf
    obtain ⟨vs, h1, e⟩ := Option.bind_eq_some_iff.1 e; obtain ⟨ns, h2, rfl⟩ := Option.map_eq_some_iff.1 e; rw [items_is h1]; exact str h2
  case h_9 a hf =>
    obtain rfl := known (x := "char_of_nat") hf
    split at e <;> cases e
    rename_i ha
    refine ⟨20, fun n hn => ?_⟩
    rw [char_of_nat_calls _ _ hn, rb_char_of_nat, HostRbChr, HostRbNulChar]
    congr 3; split <;> split <;> omega
  case h_10 xs i v hf =>
    obtain rfl := known (x := "arr_set") hf
    split at e <;> cases e; exact arr_set v ‹_›
  case h_11 xs i j hf =>
    obtain rfl := known (x := "arr_slice") hf
    split at e <;> cases e; exact arr_slice ‹_›
  case h_12 l hf =>
    obtain rfl := known (x := "array") hf
    obtain ⟨vs, h1, rfl⟩ := Option.map_eq_some_iff.1 e; rw [items_is h1]; exact ⟨_, array_calls vs⟩
  case h_13 xs hf =>
    obtain rfl := known (x := "list") hf
    cases e; exact ⟨_, list_calls xs⟩
  case h_14 l hf =>
    obtain rfl := known (x := "reverse") hf
    obtain ⟨vs, h1, rfl⟩ := Option.map_eq_some_iff.1 e; rw [items_is h1]; exact reverse vs
  case h_15 l r hf =>
    obtain rfl := known (x := "reverse_onto") hf
    obtain ⟨vs, h1, rfl⟩ := Option.map_eq_some_iff.1 e; rw [items_is h1]; exact ⟨_, reverse_onto_calls vs r⟩
  case h_16 v p hf =>
    obtain rfl := known (x := "nat") hf
    obtain ⟨hv, rfl⟩ := passed e; exact nat_check K hv _
  case h_17 v p hf =>
    obtain rfl := known (x := "int") hf
    obtain ⟨hv, rfl⟩ := passed e; cases v <;> first | (cases hv; done) | exact int_check K _ _
  case h_18 v p hf =>
    obtain rfl := known (x := "bool") hf
    obtain ⟨hv, rfl⟩ := passed e; cases v <;> first | (cases hv; done) | exact bool_check _ _
  case h_19 v p hf =>
    obtain rfl := known (x := "string") hf
    obtain ⟨hv, rfl⟩ := passed e; cases v <;> first | (cases hv; done) | exact string_check K _ _
  case h_20 v p hf =>
    obtain rfl := known (x := "char") hf
    obtain ⟨hv, rfl⟩ := passed e; cases v <;> first | (cases hv; done) | exact char_check K (of_decide_eq_true hv) _
  case h_21 v w p hf =>
    obtain rfl := known (x := "unsigned") hf
    obtain ⟨hv, rfl⟩ := passed e; cases v <;> first | (cases hv; done) | exact unsigned_check K (of_decide_eq_true hv) _
  case h_22 v c p hf =>
    obtain rfl := known (x := "is") hf
    obtain ⟨c, hc, e⟩ := Option.bind_eq_some_iff.1 e; obtain ⟨hv, rfl⟩ := passed e; rw [cls_is hc]; exact ⟨_, is_calls hv _⟩
  case h_23 v c p hf =>
    obtain rfl := known (x := "optional") hf
    obtain ⟨c, hc, e⟩ := Option.bind_eq_some_iff.1 e; obtain ⟨hv, rfl⟩ := passed e; rw [cls_is hc]; exact optional_check hv _
  case h_24 v vs p hf =>
    obtain rfl := known (x := "one_of") hf
    obtain ⟨ss, hs, e⟩ := Option.bind_eq_some_iff.1 e; obtain ⟨hv, rfl⟩ := passed e; cases v <;> first | (cases hv; done) | exact one_of_check hs hv _
  case h_25 v p hf =>
    obtain rfl := known (x := "nats") hf
    obtain ⟨hv, rfl⟩ := passed e; cases v <;> first | (cases hv; done) | exact nats_check K hv _
  case h_26 v c p hf =>
    obtain rfl := known (x := "all") hf
    obtain ⟨c, hc, e⟩ := Option.bind_eq_some_iff.1 e; obtain ⟨hv, rfl⟩ := passed e; rw [cls_is hc]; cases v <;> first | (cases hv; done) | exact all_check K hv _
  all_goals (cases e; done)
/-- And those that are given a block, which the host's function `k` is here. -/
theorem given_returns (K : Kinds is) {f g : String} {k : Nat} {v : Val} {vs us : List Val} (p : Val)
    (hp : Model.parts f v = some vs) (hu : vs.mapM (fun v => h k [v]) = some us) (hg : own f = some g) : Returns (rtMod is h) g [v, p, .fn k] v := by
  have hf := own_eq hg; subst hf; clear hg
  have known : ∀ {x : String}, "Rt." ++ g = "Rt." ++ x → g = x := fun e => (String.append_right_inj _).1 e
  unfold Model.parts at hp
  split at hp
  case h_1 vs' hf =>
    obtain rfl := known (x := "pair") hf
    split at hp <;> cases hp
    rw [List.mapM_cons] at hu
    obtain ⟨u, h1, _⟩ := Option.bind_eq_some_iff.1 hu
    exact pair_check K ‹_› h1 p
  case h_2 vs' hf => obtain rfl := known (x := "array_of") hf; cases hp; exact array_of_check K hu p
  case h_3 v' hf => obtain rfl := known (x := "list_of") hf; rw [items_is hp]; exact list_of_check K hu p
  -- (`tap` isn't rt.rb's)
  case h_4 hf => exact absurd (congrArg String.toList hf) (by simp)
  case h_5 => cases hp
end Leanto.Backend.Ruby.Rt
