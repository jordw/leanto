import Leanto.Backend.Python.PyRt
import Leanto.Backend.Python.PyRuntime
/-!
# What the model says of rt.py is what rt.py does

PyModel.lean says what each function of rt.py gives (`fn`, `parts`, `whole`). Here, where it has a value, a call of the function that
was read from rt.py returns that value.
-/
namespace Leanto.Backend.Python.Rt
open Leanto.Backend.Dyn (Val Env)
open Leanto.Backend.Dyn.Rt
open Leanto.Backend.Python.Model (ofItems items)
open Correctness.Runtime.Python
variable {h : Nat → List Val → Option Val}

/-! ## Where the names are -/

theorem at_nat_sub : rt.find? (·.name == "nat_sub") = some (rt_function "nat_sub") := by rfl
theorem at_nat_div : rt.find? (·.name == "nat_div") = some (rt_function "nat_div") := by rfl
theorem at_nat_mod : rt.find? (·.name == "nat_mod") = some (rt_function "nat_mod") := by rfl
theorem at_int_div : rt.find? (·.name == "int_div") = some (rt_function "int_div") := by rfl
theorem at_int_mod : rt.find? (·.name == "int_mod") = some (rt_function "int_mod") := by rfl
theorem at_int_to_nat : rt.find? (·.name == "int_to_nat") = some (rt_function "int_to_nat") := by rfl
theorem at_nat_repr : rt.find? (·.name == "nat_repr") = some (rt_function "nat_repr") := by rfl
theorem at_chars : rt.find? (·.name == "chars") = some (rt_function "chars") := by rfl
theorem at_string : rt.find? (·.name == "string") = some (rt_function "string") := by rfl
theorem at_char_of_nat : rt.find? (·.name == "char_of_nat") = some (rt_function "char_of_nat") := by rfl
theorem at_arr_set : rt.find? (·.name == "arr_set") = some (rt_function "arr_set") := by rfl
theorem at_push : rt.find? (·.name == "push") = some (rt_function "push") := by rfl
theorem at_array : rt.find? (·.name == "array") = some (rt_function "array") := by rfl
theorem at_list_of : rt.find? (·.name == "list_of") = some (rt_function "list_of") := by rfl
theorem at_reverse : rt.find? (·.name == "reverse") = some (rt_function "reverse") := by rfl
theorem at_reverse_onto : rt.find? (·.name == "reverse_onto") = some (rt_function "reverse_onto") := by rfl
theorem at_untyped : rt.find? (·.name == "untyped") = some (rt_function "untyped") := by rfl
theorem at_bad_str : rt.find? (·.name == "bad_str") = some (rt_function "bad_str") := by rfl
theorem at_bad_char : rt.find? (·.name == "bad_char") = some (rt_function "bad_char") := by rfl
theorem at_bad_nats : rt.find? (·.name == "bad_nats") = some (rt_function "bad_nats") := by rfl
theorem at_bad_types : rt.find? (·.name == "bad_types") = some (rt_function "bad_types") := by rfl
theorem at_bad_array : rt.find? (·.name == "bad_array") = some (rt_function "bad_array") := by rfl
theorem at_bad_list : rt.find? (·.name == "bad_list") = some (rt_function "bad_list") := by rfl
theorem at_host_result : rt.find? (·.name == "host_result") = some (rt_function "host_result") := by rfl
/-- Python's own functions aren't among them. -/
theorem no_type : rt.find? (·.name == "type") = none := by rfl
theorem no_len : rt.find? (·.name == "len") = none := by rfl
theorem no_abs : rt.find? (·.name == "abs") = none := by rfl
theorem no_min : rt.find? (·.name == "min") = none := by rfl
theorem no_divmod : rt.find? (·.name == "divmod") = none := by rfl
theorem no_str : rt.find? (·.name == "str") = none := by rfl
theorem no_ord : rt.find? (·.name == "ord") = none := by rfl
theorem no_chr : rt.find? (·.name == "chr") = none := by rfl
theorem no_tuple : rt.find? (·.name == "tuple") = none := by rfl
theorem no_list : rt.find? (·.name == "list") = none := by rfl
theorem no_set : rt.find? (·.name == "set") = none := by rfl
theorem no_reversed : rt.find? (·.name == "reversed") = none := by rfl
theorem no_any : rt.find? (·.name == "any") = none := by rfl
attribute [local irreducible] rt

/-- What running code asks for: each form of it, one step of fuel at a time. -/
macro "runs" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| simp [call, vars, run, step, eval, evals, apply, andThen, ok, rtMod, List.lookup, global, binop, pow, atMost, Model.binop,
  builtin, method, Model.unop, Dyn.isNil, pyLib, Model.index, no_type, no_len, no_abs, no_min, no_divmod, no_str, no_ord, no_chr, no_tuple, no_list, no_set, no_reversed, no_any, $ts,*])

/-- `runs` of one call, where what it calls is known: that isn't opened. -/
macro "runs1" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (rw [call]; simp [vars, run, step, eval, evals, apply, andThen, ok, rtMod, List.lookup, global, binop, pow, atMost, Model.binop,
  builtin, method, Model.unop, Dyn.isNil, pyLib, Model.index, no_type, no_len, no_abs, no_min, no_divmod, no_str, no_ord, no_chr, no_tuple, no_list, no_set, no_reversed, no_any, $ts,*]))

/-! ## Numbers -/

theorem nat_sub (a b : Int) : Returns h "nat_sub" [.int a, .int b] (.int (rt_nat_sub a b)) := ⟨20, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  by_cases e : b < a <;> runs [at_nat_sub, rt_nat_sub, e]⟩
theorem nat_div (a b : Int) : Returns h "nat_div" [.int a, .int b] (.int (rt_nat_div a b)) := ⟨20, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  by_cases e : b = 0 <;> runs [at_nat_div, rt_nat_div, e]⟩
theorem nat_mod (a b : Int) : Returns h "nat_mod" [.int a, .int b] (.int (rt_nat_mod a b)) := ⟨20, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  by_cases e : b = 0 <;> runs [at_nat_mod, rt_nat_mod, e]⟩
theorem int_div (a b : Int) : Returns h "int_div" [.int a, .int b] (.int (rt_int_div a b)) := ⟨20, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  by_cases e : b = 0
  · runs [at_int_div, rt_int_div, e]
  · by_cases e' : b * HostPyFloorDiv a b ≤ a <;> runs [at_int_div, rt_int_div, e, e']⟩
theorem int_mod (a b : Int) : Returns h "int_mod" [.int a, .int b] (.int (rt_int_mod a b)) := ⟨20, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  by_cases e : b = 0
  · runs [at_int_mod, rt_int_mod, e]
  · have : HostPyAbs b ≠ 0 := by unfold HostPyAbs; split <;> omega
    runs [at_int_mod, rt_int_mod, e, this]⟩
theorem int_to_nat (a : Int) : Returns h "int_to_nat" [.int a] (.int (if a > 0 then a else 0)) := ⟨20, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  by_cases e : 0 < a <;> runs [at_int_to_nat, e]⟩
theorem char_of_nat_calls (a : Int) (n : Nat) : call (n + 20) (rtMod h) "char_of_nat" [.int a] = some (.ok (.int (if a < 0xD800 ∨ 0xDFFF < a ∧ a ≤ 0x10FFFF then a else 0))) := by
  by_cases e : a < 0xD800
  · runs [at_char_of_nat, e]
  · by_cases e1 : 0xDFFF < a
    · by_cases e2 : a ≤ 0x10FFFF <;> runs [at_char_of_nat, e, e1, e2]
    · runs [at_char_of_nat, e, e1]

/-! ## Lists -/

/-- What a loop leaves: `x` has the value `v`, and the variables that aren't in `ys` have what they had. -/
def Left (ρ ρ' : Env) (ys : List String) (x : String) (v : Val) : Prop := ρ'.lookup x = some v ∧ ∀ y, y ∉ ys → ρ'.lookup y = ρ.lookup y
theorem look_ne {x y : String} {v : Val} {ρ : Env} (h : y ≠ x) : List.lookup y ((x, v) :: ρ) = ρ.lookup y := by
  rw [List.lookup, beq_eq_false_iff_ne.2 h]
theorem ofItems_cons (v vs r) : ofItems (v :: vs) r = .tup [v, ofItems vs r] := rfl

/-- `while l is not None: r.append(l[0]); l = l[1]` -/
theorem array_loop : ∀ (vs r : List Val) (ρ : Env), ρ.lookup "l" = some (ofItems vs) → ρ.lookup "r" = some (holding "list" r) →
    ∃ ρ', (∀ n, vs.length + 15 ≤ n → loop n (rtMod h) ρ (.un "!" (.isNull (.id "l"))) [.push "r" (.idx (.id "l") (.int 0)), .set "l" (.idx (.id "l") (.int 1))] = some (.ok (.next ρ'))) ∧
      Left ρ ρ' ["l", "r"] "r" (holding "list" (r ++ vs))
  | [], r, ρ, h1, h2 => ⟨ρ, fun n hn => by obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn; runs [loop, h1, ofItems], by simp [h2], fun _ _ => rfl⟩
  | v :: vs, r, ρ, h1, h2 => by
    rw [ofItems_cons] at h1
    obtain ⟨ρ', e, l1, l2⟩ := array_loop vs (r ++ [v]) (("l", ofItems vs) :: ("r", holding "list" (r ++ [v])) :: ρ) (by simp [List.lookup]) (by simp [List.lookup])
    refine ⟨ρ', fun n hn => ?_, by simpa using l1, fun y hy => ?_⟩
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [show n + ((v :: vs).length + 15) = n + vs.length + 15 + 1 by simp; omega, loop, ← e (n + vs.length + 15) (by omega)]
      runs [h1, h2, holding, pushIn]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
      rw [l2 y (by simp [hy]), look_ne hy.1, look_ne hy.2]
theorem array_calls (vs : List Val) (n : Nat) (hn : vs.length + 30 ≤ n) : call n (rtMod h) "array" [ofItems vs] = some (.ok (.tup vs)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 30 _) hn)
  obtain ⟨ρ', e, l1, l2⟩ := array_loop (h := h) vs [] [("r", holding "list" []), ("l", ofItems vs)] (by simp [List.lookup]) (by simp [List.lookup])
  have l3 : ρ'.lookup "tuple" = none := (l2 "tuple" (by simp)).trans (by simp [List.lookup])
  have e := e (n + 26) (by omega)
  simp only [rtMod, holding] at e
  simp only [List.nil_append, holding] at l1
  runs [at_array, e, l1, l3, iter, holding]

/-- `while l is not None: x = (l[0], x); l = l[1]` -/
theorem onto_loop {x : String} (hx : x ≠ "l") : ∀ (vs : List Val) (r : Val) (ρ : Env), ρ.lookup "l" = some (ofItems vs) → ρ.lookup x = some r →
    ∃ ρ', (∀ n, vs.length + 15 ≤ n → loop n (rtMod h) ρ (.un "!" (.isNull (.id "l"))) [.set x (.tup [.idx (.id "l") (.int 0), .id x]), .set "l" (.idx (.id "l") (.int 1))] = some (.ok (.next ρ'))) ∧
      Left ρ ρ' ["l", x] x (ofItems vs.reverse r)
  | [], r, ρ, h1, h2 => ⟨ρ, fun n hn => by obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn; runs [loop, h1, ofItems], by simp [h2, ofItems], fun _ _ => rfl⟩
  | v :: vs, r, ρ, h1, h2 => by
    rw [ofItems_cons] at h1
    have hx' : ("l" == x) = false := beq_eq_false_iff_ne.2 (Ne.symm hx)
    obtain ⟨ρ', e, l1, l2⟩ := onto_loop hx vs (.tup [v, r]) (("l", ofItems vs) :: (x, .tup [v, r]) :: ρ) (by simp [List.lookup]) (by rw [look_ne hx]; simp [List.lookup])
    refine ⟨ρ', fun n hn => ?_, by rw [l1, List.reverse_cons]; simp [ofItems], fun y hy => ?_⟩
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [show n + ((v :: vs).length + 15) = n + vs.length + 15 + 1 by simp; omega, loop, ← e (n + vs.length + 15) (by omega)]
      runs [h1, h2, hx']
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
      rw [l2 y (by simp [hy]), look_ne hy.1, look_ne hy.2]
theorem reverse (vs : List Val) : Returns h "reverse" [ofItems vs] (ofItems vs.reverse) := ⟨vs.length + 30, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 30 _) hn)
  obtain ⟨ρ', e, l1, l2⟩ := onto_loop (h := h) (x := "r") (by decide) vs .nil [("r", .nil), ("l", ofItems vs)] (by simp [List.lookup]) (by simp [List.lookup])
  have e := e (n + 26) (by omega)
  rw [rtMod] at e
  runs [at_reverse, e, l1]⟩
theorem reverse_onto (vs : List Val) (r : Val) : Returns h "reverse_onto" [ofItems vs, r] (ofItems vs.reverse r) := ⟨vs.length + 30, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 30 _) hn)
  obtain ⟨ρ', e, l1, l2⟩ := onto_loop (h := h) (x := "rest") (by decide) vs r [("l", ofItems vs), ("rest", r)] (by simp [List.lookup]) (by simp [List.lookup])
  have e := e (n + 27) (by omega)
  rw [rtMod] at e
  runs [at_reverse_onto, e, l1]⟩

/-- Of values that are written out, the first, which isn't `*xs`. -/
theorem evals_cons {n M ρ e es v vs} (he : ∀ x, e ≠ .un "*" x) (h1 : eval n M ρ e = some (.ok v)) (h2 : evals n M ρ es = some (.ok vs)) : evals (n + 1) M ρ (e :: es) = some (.ok (v :: vs)) := by
  rw [evals]
  · rw [h1]; simp only [andThen, h2]
  · exact fun x => he x
/-- `for y in …: r = (q, r)`, where `q` gives `f` of `y` in all of the environments `P` -/
theorem cons_each {M : Mod} {y : String} {q : Check.Code.X} {f : Val → Val} {P : Env → Prop} (hq : ∀ x, q ≠ .un "*" x) (hy : y ≠ "r") (hP : ∀ (ρ : Env) (u v), P ρ → P (("r", u) :: (y, v) :: ρ)) (vs : List Val) :
    ∀ (r : Val) (ρ : Env), (∀ v ∈ vs, ∀ (σ : Env), P σ → ∀ n, 5 ≤ n → eval n M ((y, v) :: σ) q = some (.ok (f v))) → P ρ → ρ.lookup "r" = some r →
    ∃ ρ', (∀ n, vs.length + 15 ≤ n → each n M ρ y vs [.set "r" (.tup [q, .id "r"])] = some (.ok (.next ρ'))) ∧ ρ'.lookup "r" = some (ofItems (vs.reverse.map f) r) := by
  induction vs with
  | nil => exact fun r ρ _ _ h2 => ⟨ρ, fun n hn => by obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn; rfl, h2⟩
  | cons v vs ih =>
    intro r ρ H p h2
    have hy' : ("r" == y) = false := beq_eq_false_iff_ne.2 (Ne.symm hy)
    obtain ⟨ρ', e, l1⟩ := ih (.tup [f v, r]) (("r", .tup [f v, r]) :: (y, v) :: ρ) (fun u hu => H u (.tail _ hu)) (hP _ _ _ p) (by simp [List.lookup])
    refine ⟨ρ', fun n hn => ?_, by rw [l1]; simp [ofItems]⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have h1 := evals_cons hq (H v (.head _) ρ p (n + vs.length + 11) (by omega)) (show evals (n + vs.length + 11) M ((y, v) :: ρ) [.id "r"] = some (.ok [r]) by runs [h2, hy'])
    rw [show n + ((v :: vs).length + 15) = n + vs.length + 15 + 1 by simp; omega, each, ← e (n + vs.length + 15) (by omega)]
    rw [run, step, eval, h1]; rfl
theorem chars (s : String) : Returns h "chars" [.str s] (ofItems (s.toList.map fun c => .int c.toNat)) := ⟨s.toList.length + 40, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 40 _) hn)
  obtain ⟨ρ', e, l1⟩ := cons_each (M := rtMod h) (y := "c") (q := .call (.id "ord") [.id "c"]) (f := fun v => match v with | .str s => .int (s.toList.headD 'a').toNat | v => v)
    (P := fun σ => σ.lookup "ord" = none) nofun (by decide) (fun _ _ _ h => by simpa [List.lookup] using h) (s.toList.map fun c => .str (String.singleton c)).reverse .nil [("r", .nil), ("s", .str s)]
    (fun v hv σ hσ n hn => by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
      simp only [List.mem_reverse, List.mem_map] at hv; obtain ⟨c, _, rfl⟩ := hv
      runs [hσ])
    (by simp [List.lookup]) (by simp [List.lookup])
  simp only [List.length_reverse, List.length_map] at e
  have e := e (n + 36) (by omega)
  rw [rtMod] at e
  rw [List.reverse_reverse, List.map_map] at l1
  runs [at_chars, e, l1, iter, holding]; simp [Function.comp_def]⟩
theorem list_of (vs : List Val) : Returns h "list_of" [.tup vs] (ofItems vs) := ⟨vs.length + 40, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 40 _) hn)
  obtain ⟨ρ', e, l1⟩ := cons_each (M := rtMod h) (y := "x") (q := .id "x") (f := id) (P := fun _ => True) nofun (by decide) (fun _ _ _ _ => trivial) vs.reverse .nil [("r", .nil), ("xs", .tup vs)]
    (fun v hv σ hσ n hn => by obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn; runs []) trivial (by simp [List.lookup])
  simp only [List.length_reverse] at e
  have e := e (n + 36) (by omega)
  rw [rtMod] at e
  rw [List.reverse_reverse, List.map_id] at l1
  runs [at_list_of, e, l1, iter, holding]⟩
theorem push (vs : List Val) (v : Val) : Returns h "push" [.tup vs, v] (.tup (vs ++ [v])) := ⟨20, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  runs [at_push, iter]⟩
theorem arr_set {vs : List Val} {i : Int} (v : Val) (hi : 0 ≤ i ∧ i.toNat < vs.length) : Returns h "arr_set" [.tup vs, .int i, v] (.tup (vs.set i.toNat v)) := ⟨20, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  runs [at_arr_set, iter, holding, setIn, hi]⟩
theorem untyped (v : Val) : Returns h "untyped" [v] v := ⟨20, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  runs [at_untyped]⟩

/-! ## Strings -/

theorem string {vs : List Val} {ns : List Nat} (hs : Model.chars? vs = some ns) : Returns h "string" [ofItems vs] (.str (String.ofList (ns.map Char.ofNat))) := ⟨vs.length + 60, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 60 _) hn)
  have m : ∀ (vs : List Val) (ns : List Nat) (ρ : Env), ρ.lookup "chr" = none → Model.chars? vs = some ns → ∀ n, vs.length + 5 ≤ n →
      maps n ⟨rt, pyLib, h⟩ ρ "chr" vs = some (.ok (ns.map fun n => .str (String.singleton (Char.ofNat n)))) := by
    intro vs
    induction vs with
    | nil => intro ns ρ _ e n hn; obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn; cases e; rfl
    | cons v vs ih =>
      intro ns ρ hρ e n hn
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
      cases v <;> try (cases e; done)
      rename_i i
      simp only [Model.chars?] at e
      split at e <;> try (cases e; done)
      rename_i hi
      obtain ⟨ms, e', rfl⟩ := Option.map_eq_some_iff.1 e
      rw [show n + ((Val.int i :: vs).length + 5) = n + vs.length + 5 + 1 by simp; omega, maps, ih ms ρ hρ e' (n + vs.length + 5) (by omega)]
      runs [hρ, hi]
  have j : ∀ ns : List Nat, Model.strs? (ns.map fun n => Val.str (String.singleton (Char.ofNat n))) = some (ns.map fun n => String.singleton (Char.ofNat n)) := by
    intro ns; induction ns with | nil => rfl | cons n ns ih => simp [Model.strs?, ih]
  have k : ∀ ns : List Nat, String.join (ns.map fun n => String.singleton (Char.ofNat n)) = String.ofList (ns.map Char.ofNat) := by
    intro ns; apply String.toList_inj.1; induction ns with | nil => rfl | cons n ns ih => simp_all [String.join_cons]
  have a := array_calls (h := h) vs (n + 52) (by omega)
  have b := m vs ns [("l", ofItems vs)] (by simp [List.lookup]) hs (n + 54) (by omega)
  rw [rtMod] at a
  runs1 [at_string, at_array, a, b, iter, holding, j, k]⟩

/-! ## Checks -/

theorem bad_str (v : Val) : Returns h "bad_str" [v] (.bool !(v matches .str _)) := ⟨30, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  cases v with
  | str s => by_cases e : s.toList.all (·.toNat < 128) = true <;> runs [at_bad_str, Model.typeIs, e]
  | _ => runs [at_bad_str, Model.typeIs]⟩
theorem bad_char (v : Val) : Returns h "bad_char" [v] (.bool !(match v with | .int i => decide (0 ≤ i ∧ i.toNat.isValidChar) | _ => false)) := ⟨40, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  cases v with
  | int i =>
    have c := char_of_nat_calls (h := h) i (n + 13)
    rw [rtMod] at c
    by_cases e : i < 0
    · runs [at_bad_char, Model.typeIs, e]
    · runs1 [at_bad_char, at_char_of_nat, Model.typeIs, e, c]
      rw [Bool.eq_iff_iff]; simp; omega
  | _ => runs [at_bad_char, Model.typeIs]⟩
/-- The classes of values, as names. -/
theorem types_in (t : String) (v : Val) : (match typeOf v with | .str s => decide (s = t) | _ => false) = Model.typeIs v t := by
  cases v with
  | data u fs =>
    simp only [typeOf, Model.typeIs]
    by_cases e : ["int", "bool", "str", "tuple"].contains u = true
    · rw [ite_eq_left e]; by_cases h : u = t
      · subst h; simp only [e]; simp
      · simp [h]
    · rw [ite_eq_right e]; by_cases h : u = t
      · subst h; simp only [Bool.not_eq_true] at e; simp only [e]; simp
      · simp [h]
  | _ => first | rfl | (simp only [typeOf, Model.typeIs]; rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, beq_iff_eq]; exact eq_comm)
theorem tuple_is (vs : List Val) : Model.typeIs (.tup vs) "tuple" = true := rfl
theorem maps_type (vs : List Val) (ρ : Env) (hρ : ρ.lookup "type" = none) : ∀ n, vs.length + 5 ≤ n → maps n ⟨rt, pyLib, h⟩ ρ "type" vs = some (.ok (vs.map typeOf)) := by
  induction vs with
  | nil => intro n hn; obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn; rfl
  | cons v vs ih =>
    intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [show n + ((v :: vs).length + 5) = n + vs.length + 5 + 1 by simp; omega, maps, ih (n + vs.length + 5) (by omega)]
    runs [hρ]
theorem bad_types_calls (v : Val) (t : String) (n : Nat) (hn : (match v with | .tup vs => vs.length | _ => 0) + 40 ≤ n) :
    call n (rtMod h) "bad_types" [v, .str t] = some (.ok (.bool !(match v with | .tup vs => vs.all (Model.typeIs · t) | _ => false))) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 40 _) hn)
  cases v with
  | tup vs =>
    have m := maps_type (h := h) vs [("xs", .tup vs), ("x", .tup vs), ("types", .tup [.str t])] (by simp [List.lookup]) (n + 30) (by dsimp only at hn; omega)
    have a : vs.all ((fun v => match v with | .str s => decide (s = t) | _ => false) ∘ typeOf) = vs.all (Model.typeIs · t) := by
      congr 1; funext v; exact types_in t v
    runs1 [at_bad_types, tuple_is, m, iter, holding, Model.strs?]
    exact a
  | _ => runs [at_bad_types, Model.typeIs]
theorem ints_of : ∀ {vs : List Val}, vs.all (Model.typeIs · "int") = true → ∃ is : List Int, vs = is.map Val.int ∧ ints? vs = some is
  | [], _ => ⟨[], rfl, rfl⟩
  | v :: vs, e => by
    simp only [List.all_cons, Bool.and_eq_true] at e
    obtain ⟨is, rfl, e'⟩ := ints_of e.2
    cases v <;> simp [Model.typeIs] at e
    · rename_i i; exact ⟨i :: is, rfl, by rw [ints?, e']; rfl⟩
theorem bad_nats (v : Val) : Returns h "bad_nats" [v] (.bool !(match v with | .tup vs => vs.all Model.isNat | _ => false)) := ⟨(match v with | .tup vs => vs.length | _ => 0) + 70, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 70 _) hn)
  have c := bad_types_calls (h := h) v "int" (n + 64) (by omega)
  rw [rtMod] at c
  cases v with
  | tup vs =>
    by_cases a : vs.all (Model.typeIs · "int") = true
    · simp only [a] at c
      obtain ⟨is, rfl, e⟩ := ints_of a
      cases is with
      | nil => simp only [List.map_nil] at c; runs1 [at_bad_nats, at_bad_types, c]
      | cons i is =>
        obtain ⟨m, hm⟩ : ∃ m, (i :: is).min? = some m := ⟨_, rfl⟩
        have hm' := List.min?_eq_some_iff.1 hm
        have k : (!((i :: is).map Val.int).all Model.isNat) = decide (m < 0) := by
          rw [Bool.eq_iff_iff]
          simp only [Bool.not_eq_true', List.all_eq_false, decide_eq_true_eq, List.mem_map]
          constructor
          · rintro ⟨_, ⟨x, hx, rfl⟩, h⟩; have := hm'.2 x hx; simp [Model.isNat] at h; omega
          · exact fun h => ⟨_, ⟨m, hm'.1, rfl⟩, by simp [Model.isNat]; omega⟩
        simp only [List.map_cons] at c e k
        runs1 [at_bad_nats, at_bad_types, c, e, hm]
        rw [← k]; simp
    · have k : vs.all Model.isNat = false := by
        rw [Bool.not_eq_true, List.all_eq_false] at a; obtain ⟨x, hx, h⟩ := a
        exact List.all_eq_false.2 ⟨x, hx, fun h' => h (by cases x <;> simp_all [Model.isNat, Model.typeIs])⟩
      simp only [Bool.not_eq_true] at a
      simp only [a] at c
      runs1 [at_bad_nats, at_bad_types, c, k]
  | _ => runs1 [at_bad_nats, at_bad_types, c]⟩

/-! ## Functions that are given a check -/

theorem maps_host {k : Nat} {g : String} {ρ : Env} (hρ : ρ.lookup g = some (.fn k)) (vs us : List Val) (hu : vs.mapM (fun v => h k [v]) = some us) :
    ∀ n, vs.length + 5 ≤ n → maps n ⟨rt, pyLib, h⟩ ρ g vs = some (.ok us) := by
  induction vs generalizing us with
  | nil => intro n hn; obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn; cases hu; rfl
  | cons v vs ih =>
    intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [List.mapM_cons] at hu
    obtain ⟨u, h1, hu⟩ := Option.bind_eq_some_iff.1 hu
    obtain ⟨us', h2, hu⟩ := Option.bind_eq_some_iff.1 hu
    cases hu
    rw [show n + ((v :: vs).length + 5) = n + vs.length + 5 + 1 by simp; omega, maps, ih us' h2 (n + vs.length + 5) (by omega)]
    runs [hρ, h1]
theorem bad_array {k : Nat} {v w : Val} {vs us : List Val} (hp : Model.parts "rt.bad_array" v = some vs) (hu : vs.mapM (fun v => h k [v]) = some us) (hw : Model.whole "rt.bad_array" v us = some w) :
    Returns h "bad_array" [v, .fn k] w := ⟨vs.length + 40, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 40 _) hn)
  obtain ⟨bs, hb, hw⟩ := Option.bind_eq_some_iff.1 hw
  cases v with
  | tup vs' =>
    cases hp; cases hw
    have m := maps_host (h := h) (g := "bad") (ρ := [("xs", .tup vs), ("x", .tup vs), ("bad", .fn k)]) (by simp [List.lookup]) vs us hu (n + 32) (by omega)
    runs1 [at_bad_array, Model.typeIs, m, iter, holding, hb]
  | _ => cases hp; cases hu; cases hb; cases hw; runs [at_bad_array, Model.typeIs]⟩
theorem host_result {k : Nat} {v w : Val} {u : Val} (want : Val) (hu : h k [v] = some u) (hw : Model.whole "rt.host_result" v [u] = some w) : Returns h "host_result" [v, .fn k, want] w := ⟨20, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨bs, hb, hw⟩ := Option.bind_eq_some_iff.1 hw
  cases u <;> try (cases hb; done)
  rename_i b; cases hb
  cases b <;> cases hw
  runs [at_host_result, hu]⟩
/-- What `while x is not None` in `bad_list` repeats. -/
def cells : List St := (rt_function "bad_list").body.head?.elim [] fun | .whileS _ b => b | _ => []
/-- No variable has one of these names. -/
def Bare (ρ : Env) : Prop := ρ.lookup "len" = none ∧ ρ.lookup "True" = none ∧ ρ.lookup "False" = none
theorem bad_list_loop {k : Nat} : ∀ (v : Val) (us : List Val) (bs : List Bool) (ρ : Env), ρ.lookup "x" = some v → ρ.lookup "bad" = some (.fn k) → Bare ρ →
    (Model.heads v).1.mapM (fun v => h k [v]) = some us → Model.bools? us = some bs →
    ∀ n, (Model.heads v).1.length + 25 ≤ n → ∃ ρ', loop n ⟨rt, pyLib, h⟩ ρ (.un "!" (.isNull (.id "x"))) cells =
      some (.ok (if bs.any id || !(Model.heads v).2 then .ret (.bool true) else .next ρ')) ∧ Bare ρ' := by
  intro v
  fun_induction Model.heads v with
  | case1 =>
    intro us bs ρ h1 h2 h3 hu hb n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    cases hu; cases hb
    exact ⟨ρ, by rw [show n + (([] : List Val).length + 25) = n + 24 + 1 by simp, loop]; runs [h1], h3⟩
  | case2 a t ih =>
    intro us bs ρ h1 h2 h3 hu hb n hn
    rw [List.mapM_cons] at hu
    obtain ⟨u, e1, hu⟩ := Option.bind_eq_some_iff.1 hu
    obtain ⟨us', e2, hu⟩ := Option.bind_eq_some_iff.1 hu
    have hu : u :: us' = us := Option.some.inj hu
    subst hu
    obtain ⟨b, rfl⟩ : ∃ b, u = .bool b := by cases u <;> first | exact ⟨_, rfl⟩ | cases hb
    obtain ⟨bs', e3, hb⟩ := Option.map_eq_some_iff.1 (show (Model.bools? us').map (b :: ·) = some bs from hb)
    subst hb
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    obtain ⟨ρ', e, h4⟩ := ih us' bs' (("x", t) :: ("cell", .tup [a, t]) :: ρ) (by simp [List.lookup]) (by simp [List.lookup, h2]) (by simpa [Bare, List.lookup] using h3) e2 e3 (n + (Model.heads t).1.length + 25) (by omega)
    refine ⟨ρ', ?_, h4⟩
    rw [show n + ((a :: (Model.heads t).1).length + 25) = n + (Model.heads t).1.length + 25 + 1 by simp; omega, loop]
    cases b
    · simp only [List.any_cons, id, Bool.false_or]; rw [← e]
      simp only [cells, List.head?, Option.elim]
      runs [h1, h2, h3.1, e1, tuple_is]
    · simp only [cells, List.head?, Option.elim]
      runs [h1, h2, h3.1, h3.2.1, e1, tuple_is]
  | case3 x h1' h2' =>
    intro us bs ρ h1 h2 h3 hu hb n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    cases hu; cases hb
    refine ⟨ρ, ?_, h3⟩
    rw [show n + (([] : List Val).length + 25) = n + 24 + 1 by simp, loop]
    simp only [cells, List.head?, Option.elim]
    cases x with
    | nil => exact absurd rfl h1'
    | tup vs =>
      have : ((vs.length : Int) = 2) = False := eq_false fun e => by
        match vs, e with
        | [a, b], _ => exact h2' a b rfl
        | [], e => simp at e
        | [_], e => simp at e
        | _ :: _ :: _ :: _, e => simp at e; omega
      runs [h1, h3.1, h3.2.1, tuple_is, this]
    | _ => runs [h1, h3.2.1, Model.typeIs]
theorem bad_list {k : Nat} {v w : Val} {vs us : List Val} (hp : Model.parts "rt.bad_list" v = some vs) (hu : vs.mapM (fun v => h k [v]) = some us) (hw : Model.whole "rt.bad_list" v us = some w) :
    Returns h "bad_list" [v, .fn k] w := ⟨vs.length + 60, fun n hn => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 60 _) hn)
  obtain ⟨bs, hb, hw⟩ := Option.bind_eq_some_iff.1 hw
  cases hp; cases hw
  obtain ⟨ρ', e⟩ := bad_list_loop (h := h) v us bs [("x", v), ("bad", .fn k)] (by simp [List.lookup]) (by simp [List.lookup]) (by simp [Bare, List.lookup]) hu hb (n + 57) (by omega)
  obtain ⟨e, h4⟩ := e
  simp only [cells, List.head?, Option.elim] at e
  rw [rtMod, call, at_bad_list]
  simp only [vars, run, step, List.length_cons, List.length_nil, ite_true, List.zip_cons_cons, List.zip_nil_right, e]
  cases hc : (bs.any id || !(Model.heads v).2) <;> simp [andThen, eval, ok, global, h4.2.2]⟩

/-! ## Numbers as text -/

open Model.Runtime (digits rjust_ok toDigits_split halves)
theorem writable_small {n : Nat} (e : writable n = false) : 100 ≤ n := by
  simp only [writable, decide_eq_false_iff_not] at e
  exact Nat.le_trans (Nat.pow_le_pow_right (n := 10) (by decide) (show 2 ≤ maxDigits by decide)) (Nat.not_lt.1 e)
attribute [local irreducible] writable maxDigits
theorem nat_repr_calls : ∀ (m n : Nat), n < m → ∀ k, m * 30 ≤ k → call k (rtMod h) "nat_repr" [.int n] = some (.ok (.str (Nat.repr n)))
  | 0, _, hm, _, _ => absurd hm (Nat.not_lt_zero _)
  | m + 1, n, hm, k, hk => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (show 30 ≤ (m + 1) * 30 by omega) hk)
    cases e : writable n with
    | true => runs [at_nat_repr, e]
    | false =>
      have big := writable_small e
      obtain ⟨h1, h2, h3, h4, h5⟩ := halves big rfl
      have a := fun j (hj : m * 30 ≤ j) => nat_repr_calls m (n / 10 ^ (Model.Runtime.HostPyBitLength n * 3 / 20)) (by omega) j hj
      have b := fun j (hj : m * 30 ≤ j) => nat_repr_calls m (n % 10 ^ (Model.Runtime.HostPyBitLength n * 3 / 20)) (by omega) j hj
      generalize hH : Model.Runtime.HostPyBitLength n * 3 / 20 = H at h1 h2 h3 h4 h5 a b
      have b1 : 0 < n := by omega
      have f1 : HostPyFloorDiv (((n.log2 : Int) + 1) * 3) 20 = (H : Int) := by
        rw [← hH, Model.Runtime.HostPyBitLength, HostPyFloorDiv, Int.fdiv_eq_ediv_of_nonneg _ (by decide)]; omega
      have f0 : (10 : Int) ^ H = ((10 ^ H : Nat) : Int) := by simp
      have f2 : Int.fdiv (n : Int) ((10 : Int) ^ H) = ((n / 10 ^ H : Nat) : Int) := by rw [f0, Int.fdiv_eq_ediv_of_nonneg _ (Int.natCast_nonneg _), Int.natCast_ediv]
      have f3 : Int.fmod (n : Int) ((10 : Int) ^ H) = ((n % 10 ^ H : Nat) : Int) := by rw [f0, Int.fmod_eq_emod_of_nonneg _ (Int.natCast_nonneg _), Int.natCast_emod]
      have f4 : ((10 : Int) ^ H = 0) = False := eq_false fun e => by have := Nat.pow_pos (n := H) (show 0 < 10 by decide); omega
      have r1 : Nat.repr n = Nat.repr (n / 10 ^ H) ++ (String.ofList (List.replicate (H - (Nat.repr (n % 10 ^ H)).toList.length) '0') ++ Nat.repr (n % 10 ^ H)) := by
        have t : ∀ n, (Nat.repr n).toList = Nat.toDigits 10 n := fun n => by simp [Nat.repr]
        apply String.toList_inj.1
        have := rjust_ok H (n % 10 ^ H) h1 h2
        unfold Model.Runtime.rjust at this
        simp only [String.toList_append, String.toList_ofList, t]
        rw [this, ← toDigits_split h3 _ _ h2, Nat.mul_comm, Nat.div_add_mod]
      generalize n / 10 ^ H = A at *
      generalize n % 10 ^ H = B at *
      rw [rtMod] at a b
      have a := a (k + 20) (by omega)
      have b := b (k + 19) (by omega)
      runs1 [at_nat_repr, e, b1, f1, f2, f3, f4, a, b, r1]
      rfl
theorem nat_repr (n : Nat) : Returns h "nat_repr" [.int n] (.str (Nat.repr n)) := ⟨(n + 1) * 30, nat_repr_calls (n + 1) n (Nat.lt_succ_self n)⟩

/-! ## All of them -/

/-- The name in rt.py of a function that generated code calls. -/
def own (f : String) : Option String := ((rt.map (·.name)).find? fun g => "rt." ++ g == f)
theorem own_eq {f g} (e : own f = some g) : f = "rt." ++ g := (eq_of_beq (List.find?_some (p := fun g => "rt." ++ g == f) e)).symm
theorem items_is {l vs} (e : items l = some vs) : l = ofItems vs := Model.Runtime.ofItems_of e
/-- What the model says that a function of rt.py gives, the function that was read from rt.py returns. -/
theorem fn_returns {f g : String} {vs : List Val} {v : Val} (e : Model.fn f vs = some v) (hg : own f = some g) : Returns h g vs v := by
  have hf := own_eq hg; subst hf; clear hg
  have known : ∀ {x : String}, "rt." ++ g = "rt." ++ x → g = x := fun e => (String.append_right_inj _).1 e
  unfold Model.fn at e
  split at e
  case h_1 a b hf => obtain rfl := known (x := "nat_sub") hf; cases e; exact nat_sub a b
  case h_2 a b hf => obtain rfl := known (x := "nat_div") hf; cases e; exact nat_div a b
  case h_3 a b hf => obtain rfl := known (x := "nat_mod") hf; cases e; exact nat_mod a b
  case h_4 a b hf => obtain rfl := known (x := "int_div") hf; cases e; exact int_div a b
  case h_5 a b hf => obtain rfl := known (x := "int_mod") hf; cases e; exact int_mod a b
  case h_6 a hf => obtain rfl := known (x := "int_to_nat") hf; cases e; exact int_to_nat a
  case h_7 a hf =>
    obtain rfl := known (x := "nat_repr") hf
    split at e <;> cases e
    rename_i ha
    have := nat_repr (h := h) a.toNat
    rwa [Int.toNat_of_nonneg ha] at this
  case h_8 s hf => obtain rfl := known (x := "chars") hf; cases e; exact chars s
  case h_9 l hf =>
    obtain rfl := known (x := "string") hf
    obtain ⟨vs, h1, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨ns, h2, rfl⟩ := Option.map_eq_some_iff.1 e
    rw [items_is h1]; exact string h2
  case h_10 a hf =>
    obtain rfl := known (x := "char_of_nat") hf
    split at e <;> cases e
    rename_i ha
    refine ⟨20, fun n hn => ?_⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [char_of_nat_calls, rt_char_of_nat, HostPyChr, HostPyNulChar]
    congr 3; split <;> split <;> omega
  case h_11 xs i v hf => obtain rfl := known (x := "arr_set") hf; split at e <;> cases e; exact arr_set v ‹_›
  case h_12 xs v hf => obtain rfl := known (x := "push") hf; cases e; exact push xs v
  case h_13 l hf =>
    obtain rfl := known (x := "array") hf
    obtain ⟨vs, h1, rfl⟩ := Option.map_eq_some_iff.1 e
    rw [items_is h1]; exact ⟨_, array_calls vs⟩
  case h_14 xs hf => obtain rfl := known (x := "list_of") hf; cases e; exact list_of xs
  case h_15 l hf =>
    obtain rfl := known (x := "reverse") hf
    obtain ⟨vs, h1, rfl⟩ := Option.map_eq_some_iff.1 e
    rw [items_is h1]; exact reverse vs
  case h_16 l r hf =>
    obtain rfl := known (x := "reverse_onto") hf
    obtain ⟨vs, h1, rfl⟩ := Option.map_eq_some_iff.1 e
    rw [items_is h1]; exact reverse_onto vs r
  case h_17 v hf => obtain rfl := known (x := "bad_str") hf; cases e; exact bad_str v
  case h_18 v hf => obtain rfl := known (x := "bad_char") hf; cases e; exact bad_char v
  case h_19 v hf => obtain rfl := known (x := "bad_nats") hf; cases e; exact bad_nats v
  case h_20 v t hf => obtain rfl := known (x := "bad_types") hf; cases e; refine ⟨(match v with | .tup vs => vs.length | _ => 0) + 40, fun n hn => (bad_types_calls v t n hn).trans ?_⟩; cases v <;> rfl
  case h_21 v hf => obtain rfl := known (x := "untyped") hf; cases e; exact untyped v
  all_goals first
    | (cases e; done)
    | (rename_i hf; exact absurd (congrArg (·.toList.take 3) hf) (by simp [String.toList_append]))
/-- And those that are given a check, which the host's function `k` is here. -/
theorem given_returns {f g : String} {k : Nat} {v w : Val} {vs us : List Val} (rest : List Val) (hr : rest.length = if f = "rt.host_result" then 1 else 0)
    (hp : Model.parts f v = some vs) (hu : vs.mapM (fun v => h k [v]) = some us) (hw : Model.whole f v us = some w) (hg : own f = some g) (no : f ≠ "rt.bad_map") : Returns h g (v :: .fn k :: rest) w := by
  have hf := own_eq hg; subst hf; clear hg
  have known : ∀ {x : String}, "rt." ++ g = "rt." ++ x → g = x := fun e => (String.append_right_inj _).1 e
  have cases3 : "rt." ++ g = "rt.host_result" ∨ "rt." ++ g = "rt.bad_array" ∨ "rt." ++ g = "rt.bad_list" := by
    unfold Model.parts at hp; split at hp <;> first | (exact .inl ‹_›) | (exact .inr (.inl ‹_›)) | (exact .inr (.inr ‹_›)) | (exact absurd ‹_› no) | cases hp
  rcases cases3 with e | e | e
  · obtain rfl := known (x := "host_result") e
    match rest, hr with
    | [want], _ =>
      cases hp
      rw [List.mapM_cons] at hu
      obtain ⟨u, h1, hu⟩ := Option.bind_eq_some_iff.1 hu
      cases hu; exact host_result want h1 hw
  · obtain rfl := known (x := "bad_array") e
    match rest, hr with | [], _ => exact bad_array hp hu hw
  · obtain rfl := known (x := "bad_list") e
    match rest, hr with | [], _ => exact bad_list hp hu hw
end Leanto.Backend.Python.Rt
