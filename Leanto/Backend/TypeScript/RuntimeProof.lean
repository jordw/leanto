import Leanto.Backend.TypeScript.Runtime
import Leanto.Backend.TypeScript.ModelStep
/-!
# The functions of rt.ts give what the model of generated code says

`jop` (Leanto/Verification/JS.lean) says what an operation gives, and is proved to agree with Lean. Here, the code in
rt.ts gives the same. TS.lean has the arithmetic.
-/
namespace Leanto.Backend.TypeScript
open Correctness.Runtime

/-- rt.ts as a module: it imports nothing. `h`: the host's functions, which it calls when it is given one. -/
abbrev rtModule (h : Nat → List Val → Option Val) : Module := ⟨rt, [], h, []⟩
variable {h : Nat → List Val → Option Val}

/-! ## Operators -/

theorem num_op {o a b r} (ho : o ≠ "===" ∧ o ≠ "!==") (h : (if o = "+" then some (a + b) else if o = "-" then some (a - b) else if o = "*" then some (a * b) else none) = some r)
    (hs : safe r = true) : binop o (.num a) (.num b) = .ok (.num r) := by
  unfold binop; rw [ite_eq_right ho.1, ite_eq_right ho.2]
  dsimp only
  split at h
  · cases h; simp [*, number]
  · split at h
    · cases h; simp [*, number]
    · split at h
      · cases h; simp [*, number]
      · cases h
macro "safely" : tactic => `(tactic| (simp only [safe, decide_eq_true_eq, maxLen] at *; omega))

/-- An operator at values that are known, by what is known of them. -/
macro "op_value" : tactic => `(tactic| first
  | (refine num_op (by decide) rfl ?_; safely)
  | (simp only [binop, strictEq, Res.bind, String.reduceEq, reduceIte, *]; rfl)
  | rfl
  | (simp [binop, strictEq, Res.bind, *]; done)
  | (simp [binop, strictEq, Res.bind, *]; omega))
theorem ev_len {M ρ x u} (hx : List.lookup x ρ = some (.str u)) : Evals M ρ (.mem (.id x) "length") (.num u.length) :=
  ev_mem (ev_id hx) (by simp only [member, length, ite_true]; split; exact gives_ok; exact .inr rfl)
theorem ev_size {M ρ x xs} (hx : List.lookup x ρ = some (.arr xs)) : Evals M ρ (.mem (.id x) "length") (.num xs.length) :=
  ev_mem (ev_id hx) (by simp only [member, length, ite_true]; split; exact gives_ok; exact .inr rfl)
/-- The value of an expression, a part at a time; of `c ? a : b`, the side that the hypotheses choose. -/
syntax "ev" : tactic
syntax "evs" : tactic
macro_rules | `(tactic| ev) => `(tactic| first
  | exact ev_id rfl | exact ev_big | exact ev_num rfl | exact ev_str | exact ev_bool | exact ev_null | assumption
  | exact ev_len rfl | exact ev_size rfl
  | (apply ev_bang; ev)
  | (refine ev_condT ?_ ?_; (· ev); (· ev))
  | (refine ev_condF ?_ ?_; (· ev); (· ev))
  | (apply ev_neg; ev)
  | (refine ev_andT ?_ ?_; (· ev); (· ev))
  | (refine ev_andF ?_; ev)
  | (refine ev_orT ?_; ev)
  | (refine ev_orF ?_ ?_; (· ev); (· ev))
  | (apply ev_mem; (· ev); (· exact gives_ok))
  | (apply ev_static rfl; (· evs); (· exact gives_eq rfl))
  | (apply ev_global rfl; (· evs); (· first | exact gives_eq (ite_eq_left (by safely)) | exact gives_eq rfl))
  | (apply ev_op; (· ev); (· ev); (· op_value); (· decide); (· decide)))
macro_rules | `(tactic| evs) => `(tactic| first
  | exact evs_nil
  | (apply evs_cons; (· ev); (· evs)))
/-- The run of some statements that return. -/
syntax "steps" : tactic
macro_rules | `(tactic| steps) => `(tactic| first
  | (apply runs_ret; ev)
  | (refine runs_ifT ?_ ?_; (· ev); (· steps))
  | (refine runs_ifF ?_ ?_; (· ev); (· steps))
  | (apply runs_const; (· ev); (· steps)))
/-- Into a call of a function of rt.ts. -/
macro "enter" : tactic => `(tactic| (refine calls rfl rfl rfl ?_; dsimp only [List.zip, List.zipWith]))
macro "run_rt" : tactic => `(tactic| (enter; steps))
theorem calls_eq {M f vs v w} (h : Calls M f vs v) (e : v = w) : Calls M f vs w := e ▸ h

/-! ## Numbers -/

theorem natSub_rt (a b : Int) : Calls (rtModule h) "natSub" [.big a, .big b] (.big (TS.natSub a b)) := by
  by_cases h : b < a <;> simp only [TS.natSub, gt_iff_lt, h, ite_true, ite_false] <;> run_rt
theorem natDiv_rt (a b : Int) : Calls (rtModule h) "natDiv" [.big a, .big b] (.big (TS.natDiv a b)) := by
  by_cases h : b = 0 <;> simp only [TS.natDiv, h, ite_true, ite_false] <;> run_rt
theorem natMod_rt (a b : Int) : Calls (rtModule h) "natMod" [.big a, .big b] (.big (TS.natMod a b)) := by
  by_cases h : b = 0 <;> simp only [TS.natMod, h, ite_true, ite_false] <;> run_rt
theorem intToNat_rt (a : Int) : Calls (rtModule h) "intToNat" [.big a] (.big (TS.intToNat a)) := by
  by_cases h : a < 0 <;> simp only [TS.intToNat, h, ite_true, ite_false] <;> run_rt
theorem intDiv_rt (a b : Int) : Calls (rtModule h) "intDiv" [.big a, .big b] (.big (TS.intDiv a b)) := by
  by_cases h : b = 0 <;> by_cases h1 : 0 ≤ a.tmod b <;> by_cases h2 : 0 < b <;>
    simp only [TS.intDiv, h, h1, h2, ite_true, ite_false] <;> run_rt
theorem intMod_rt (a b : Int) : Calls (rtModule h) "intMod" [.big a, .big b] (.big (TS.intMod a b)) := by
  by_cases h : b = 0 <;> by_cases h1 : 0 ≤ a.tmod b <;> by_cases h2 : 0 < b <;>
    simp only [TS.intMod, h, h1, h2, ite_true, ite_false] <;> run_rt

theorem safe_of {i : Int} (h : 0 ≤ i) (h' : i < 4294967296) : safe i = true := by safely
theorem mod_safe (a : Int) (k : Nat) (hk : (2 : Int) ^ k ≤ 4294967296) : safe (a % 2 ^ k) = true :=
  have hp : (0 : Int) < 2 ^ k := by exact_mod_cast Nat.two_pow_pos k
  safe_of (Int.emod_nonneg _ (by omega)) (by have := Int.emod_lt_of_pos a hp; omega)
macro "u_of" : tactic => `(tactic| (
  enter; apply runs_ret; apply ev_global rfl; (· evs); (· exact gives_eq (ite_eq_left (mod_safe _ _ (by decide))))))
theorem uOfNat8_rt (a : Int) : Calls (rtModule h) "uOfNat8" [.big a] (.num (a % 2 ^ 8)) := by u_of
theorem uOfNat16_rt (a : Int) : Calls (rtModule h) "uOfNat16" [.big a] (.num (a % 2 ^ 16)) := by u_of
theorem uOfNat32_rt (a : Int) : Calls (rtModule h) "uOfNat32" [.big a] (.num (a % 2 ^ 32)) := by u_of
theorem uOfNat64_rt (a : Int) : Calls (rtModule h) "uOfNat64" [.big a] (.big (a % 2 ^ 64)) := by run_rt
theorem uAdd64_rt (a b : Int) : Calls (rtModule h) "uAdd64" [.big a, .big b] (.big ((a + b) % 2 ^ 64)) := by run_rt
theorem uSub64_rt (a b : Int) : Calls (rtModule h) "uSub64" [.big a, .big b] (.big ((a - b) % 2 ^ 64)) := by run_rt
theorem uMul64_rt (a b : Int) : Calls (rtModule h) "uMul64" [.big a, .big b] (.big (a * b % 2 ^ 64)) := by run_rt

theorem toU32_toI32 (i : Int) : toU32 (toI32 i) = toU32 i := by unfold toI32; split <;> unfold toU32 at * <;> omega
theorem toU32_nat {n : Nat} (h : n < 4294967296) : toU32 n = n := by unfold toU32; omega
/-- `& 0xff` and the like keep the low bits; `>>> 0` keeps 32 of them. -/
theorem mask (i : Int) (k : Nat) (hk : k < 32) : toI32 (toU32 i &&& toU32 ((2 ^ k - 1 : Nat) : Int) : Nat) = i % 2 ^ k := by
  have h2 : 2 ^ k ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (by omega)
  have hp := Nat.two_pow_pos k
  rw [toU32_nat (by omega), Nat.and_two_pow_sub_one_eq_mod]
  have hd : (2 ^ k) ∣ 4294967296 := by rw [show 4294967296 = 2 ^ 32 by decide]; exact Nat.pow_dvd_pow 2 (by omega)
  have h3 : ((toU32 i % 2 ^ k : Nat) : Int) = i % 2 ^ k := by
    unfold toU32
    have : ((i % 4294967296).toNat : Int) = i % 4294967296 := Int.toNat_of_nonneg (by omega)
    push_cast [this]
    rw [show ((2 : Int) ^ k) = ((2 ^ k : Nat) : Int) by push_cast; rfl]
    exact Int.emod_emod_of_dvd i (Int.natCast_dvd_natCast.mpr hd)
  rw [← h3]
  have h4 := Nat.mod_lt (toU32 i) hp
  unfold toI32; rw [toU32_nat (by omega), ite_eq_left (by omega)]
theorem shift0 (i : Int) : ((toU32 i >>> (toU32 0 % 32) : Nat) : Int) = i % 2 ^ 32 := by
  show (((i % 4294967296).toNat >>> 0 : Nat) : Int) = i % 4294967296
  rw [Nat.shiftRight_zero]; omega
theorem uAdd8_rt {a b : Nat} (ha : a < 4294967296) (hb : b < 4294967296) : Calls (rtModule h) "uAdd8" [.num a, .num b] (.num (((a : Int) + b) % 2 ^ 8)) :=
  calls_eq (by run_rt) (congrArg _ (mask _ 8 (by decide)))
theorem uAdd16_rt {a b : Nat} (ha : a < 4294967296) (hb : b < 4294967296) : Calls (rtModule h) "uAdd16" [.num a, .num b] (.num (((a : Int) + b) % 2 ^ 16)) :=
  calls_eq (by run_rt) (congrArg _ (mask _ 16 (by decide)))
theorem uAdd32_rt {a b : Nat} (ha : a < 4294967296) (hb : b < 4294967296) : Calls (rtModule h) "uAdd32" [.num a, .num b] (.num (((a : Int) + b) % 2 ^ 32)) :=
  calls_eq (by run_rt) (congrArg _ (shift0 _))
theorem uSub8_rt {a b : Nat} (ha : a < 4294967296) (hb : b < 4294967296) : Calls (rtModule h) "uSub8" [.num a, .num b] (.num (((a : Int) - b) % 2 ^ 8)) :=
  calls_eq (by run_rt) (congrArg _ (mask _ 8 (by decide)))
theorem uSub16_rt {a b : Nat} (ha : a < 4294967296) (hb : b < 4294967296) : Calls (rtModule h) "uSub16" [.num a, .num b] (.num (((a : Int) - b) % 2 ^ 16)) :=
  calls_eq (by run_rt) (congrArg _ (mask _ 16 (by decide)))
theorem uSub32_rt {a b : Nat} (ha : a < 4294967296) (hb : b < 4294967296) : Calls (rtModule h) "uSub32" [.num a, .num b] (.num (((a : Int) - b) % 2 ^ 32)) :=
  calls_eq (by run_rt) (congrArg _ (shift0 _))
theorem uMul8_rt (a b : Int) : Calls (rtModule h) "uMul8" [.num a, .num b] (.num (a * b % 2 ^ 8)) :=
  calls_eq (by run_rt) (congrArg _ (by rw [toU32_toI32]; exact mask _ 8 (by decide)))
theorem uMul16_rt (a b : Int) : Calls (rtModule h) "uMul16" [.num a, .num b] (.num (a * b % 2 ^ 16)) :=
  calls_eq (by run_rt) (congrArg _ (by rw [toU32_toI32]; exact mask _ 16 (by decide)))
theorem uMul32_rt (a b : Int) : Calls (rtModule h) "uMul32" [.num a, .num b] (.num (a * b % 2 ^ 32)) :=
  calls_eq (by run_rt) (congrArg _ (by rw [toU32_toI32]; exact shift0 _))
theorem xor_num {a b : Nat} (ha : a < 4294967296) (hb : b < 4294967296) :
    ((toU32 (toI32 (toU32 a ^^^ toU32 b : Nat)) >>> (toU32 0 % 32) : Nat) : Int) = (a ^^^ b : Nat) := by
  have := Nat.xor_lt_two_pow (n := 32) ha hb
  rw [toU32_toI32, toU32_nat ha, toU32_nat hb, toU32_nat this]; rfl
theorem uXor8_rt {a b : Nat} (ha : a < 4294967296) (hb : b < 4294967296) : Calls (rtModule h) "uXor8" [.num a, .num b] (.num (a ^^^ b : Nat)) :=
  calls_eq (by run_rt) (congrArg _ (xor_num ha hb))
theorem uXor16_rt {a b : Nat} (ha : a < 4294967296) (hb : b < 4294967296) : Calls (rtModule h) "uXor16" [.num a, .num b] (.num (a ^^^ b : Nat)) :=
  calls_eq (by run_rt) (congrArg _ (xor_num ha hb))
theorem uXor32_rt {a b : Nat} (ha : a < 4294967296) (hb : b < 4294967296) : Calls (rtModule h) "uXor32" [.num a, .num b] (.num (a ^^^ b : Nat)) :=
  calls_eq (by run_rt) (congrArg _ (xor_num ha hb))
theorem big_bits {o : String} {a b : Nat} {r : Nat} (h : (if o = "^" then some (a ^^^ b) else if o = "&" then some (a &&& b) else if o = ">>" then some (a >>> b) else none) = some r) :
    binop o (.big a) (.big b) = .ok (.big r) := by
  split at h
  · subst_vars; cases h; simp [binop, show ¬ ((a : Int) < 0 ∨ (b : Int) < 0) by omega]
  · split at h
    · subst_vars; cases h; simp [binop, show ¬ ((a : Int) < 0 ∨ (b : Int) < 0) by omega]
    · split at h
      · subst_vars; cases h; simp [binop, show ¬ ((a : Int) < 0 ∨ (b : Int) < 0) by omega]
      · cases h
theorem uXor64_rt (a b : Nat) : Calls (rtModule h) "uXor64" [.big a, .big b] (.big (a ^^^ b : Nat)) := by
  enter; exact runs_ret (ev_op (ev_id rfl) (ev_id rfl) (big_bits rfl) (by decide) (by decide))
theorem uShr64_rt (a b : Nat) : Calls (rtModule h) "uShr64" [.big a, .big b] (.big (a >>> (b % 64) : Nat)) := by
  enter
  refine runs_ret (ev_op (ev_id rfl) (ev_op (ev_id rfl) ev_big (big_bits (b := 63) rfl) (by decide) (by decide)) (big_bits ?_) (by decide) (by decide))
  rw [show 63 = 2 ^ 6 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]; rfl
theorem shr_num {a b : Nat} (k : Nat) (hk : k < 6) (ha : a < 4294967296) :
    ((toU32 a >>> (toU32 (toI32 (toU32 b &&& toU32 ((2 ^ k - 1 : Nat) : Int) : Nat)) % 32) : Nat) : Int) = (a >>> (b % 2 ^ k) : Nat) := by
  rw [mask _ k (by omega), toU32_nat ha]
  have h2 : 2 ^ k ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) (by omega)
  have h3 := Nat.mod_lt b (Nat.two_pow_pos k)
  rw [show ((b : Int) % 2 ^ k) = ((b % 2 ^ k : Nat) : Int) by push_cast; rfl, toU32_nat (by omega), Nat.mod_eq_of_lt (show b % 2 ^ k < 32 by omega)]
theorem uShr8_rt {a : Nat} (b : Nat) (ha : a < 4294967296) : Calls (rtModule h) "uShr8" [.num a, .num b] (.num (a >>> (b % 8) : Nat)) :=
  calls_eq (by run_rt) (congrArg _ (shr_num 3 (by decide) ha))
theorem uShr16_rt {a : Nat} (b : Nat) (ha : a < 4294967296) : Calls (rtModule h) "uShr16" [.num a, .num b] (.num (a >>> (b % 16) : Nat)) :=
  calls_eq (by run_rt) (congrArg _ (shr_num 4 (by decide) ha))
theorem uShr32_rt {a : Nat} (b : Nat) (ha : a < 4294967296) : Calls (rtModule h) "uShr32" [.num a, .num b] (.num (a >>> (b % 32) : Nat)) :=
  calls_eq (by run_rt) (congrArg _ (shr_num 5 (by decide) ha))

theorem big_lt {a b : Int} : binop "<" (.big a) (.big b) = .ok (.bool (decide (a < b))) := by simp [binop]
theorem big_gt {a b : Int} : binop ">" (.big a) (.big b) = .ok (.bool (decide (b < a))) := by simp [binop]
theorem charOfNat_rt (a : Nat) : Calls (rtModule h) "charOfNat" [.big a]
    (.num (if (a : Int) < 0xD800 ∨ (0xDFFF < (a : Int) ∧ (a : Int) < 0x110000) then a else 0 : Nat)) := by
  enter
  have lt := fun (k : Nat) (t : Bool) (ht : decide (a < k) = t) => ev_op (M := rtModule h) (ρ := [("n", .big a)]) (r := .bool t)
    (ev_id (x := "n") rfl) (ev_big (k := k)) (by rw [big_lt, ← ht]; simp) (by decide) (by decide)
  have gt := fun (k : Nat) (t : Bool) (ht : decide (k < a) = t) => ev_op (M := rtModule h) (ρ := [("n", .big a)]) (r := .bool t)
    (ev_id (x := "n") rfl) (ev_big (k := k)) (by rw [big_gt, ← ht]; simp) (by decide) (by decide)
  have num : a < 0x110000 → Evals (rtModule h) [("n", .big a)] (.call (.id "Number") [.id "n"]) (.num a) := fun ha =>
    ev_global rfl (evs_cons (ev_id rfl) evs_nil) (gives_eq (by simp only [global, ite_true]; exact ite_eq_left (by safely)))
  refine runs_ret ?_
  by_cases h1 : a < 0xD800
  · rw [ite_eq_left (by omega)]
    exact ev_condT (ev_orT (lt 0xD800 _ (decide_eq_true h1))) (num (by omega))
  · by_cases h2 : 0xDFFF < a
    · by_cases h3 : a < 0x110000
      · rw [ite_eq_left (by omega)]
        exact ev_condT (ev_orF (lt 0xD800 _ (decide_eq_false h1)) (ev_andT (gt 0xDFFF _ (decide_eq_true h2)) (lt 0x110000 _ (decide_eq_true h3)))) (num h3)
      · rw [ite_eq_right (by omega)]
        exact ev_condF (ev_orF (lt 0xD800 _ (decide_eq_false h1)) (ev_andT (gt 0xDFFF _ (decide_eq_true h2)) (lt 0x110000 _ (decide_eq_false h3)))) (ev_num rfl)
    · rw [ite_eq_right (by omega)]
      exact ev_condF (ev_orF (lt 0xD800 _ (decide_eq_false h1)) (ev_andF (gt 0xDFFF _ (decide_eq_false h2)))) (ev_num rfl)

/-! ## Strings, arrays and lists -/

/-- A list, as rt.ts holds it. -/
def vlist (vs : List Val) : Val := vs.foldr (fun v t => .obj [("head", v), ("tail", t)]) .null
theorem isNull_cons {M ρ x v vs} (hx : List.lookup x ρ = some (vlist (v :: vs))) : Evals M ρ (.bin "!==" (.id x) .null) (.bool true) :=
  ev_op (ev_id hx) ev_null rfl (by decide) (by decide)
theorem isNull_nil {M ρ x} (hx : List.lookup x ρ = some (vlist [])) : Evals M ρ (.bin "!==" (.id x) .null) (.bool false) :=
  ev_op (ev_id hx) ev_null rfl (by decide) (by decide)

theorem listRevAppend_rt (xs ys : List Val) : Calls (rtModule h) "listRevAppend" [vlist xs, vlist ys] (vlist (xs.reverse ++ ys)) := by
  enter
  induction xs generalizing ys with
  | nil => exact runs_done (isNull_nil rfl) (runs_ret (ev_id rfl))
  | cons x xs ih =>
    refine runs_while (isNull_cons rfl) (r := .next [("xs", vlist xs), ("ys", vlist (x :: ys))]) ?_ (.next ?_)
    · refine runs_set (ev_obj (evf_field (v := x) ?_ (evf_field (v := vlist ys) (ev_id rfl) evf_nil))) (runs_set (w := vlist xs) ?_ runs_nil)
      · exact ev_mem (ev_id rfl) gives_ok
      · exact ev_mem (ev_id rfl) gives_ok
    · simpa [Env.pop] using ih (x :: ys)

theorem arrOfList_rt (xs : List Val) : Calls (rtModule h) "arrOfList" [vlist xs] (.arr xs) := by
  enter
  refine runs_const (ev_arr evs_nil) ?_
  suffices ∀ ys, Runs (rtModule h) [("r", .arr ys), ("l", vlist xs)] _ (.ret (.arr (ys ++ xs))) from this []
  induction xs with
  | nil => intro ys; rw [List.append_nil]; exact runs_done (isNull_nil rfl) (runs_ret (ev_id rfl))
  | cons x xs ih =>
    intro ys
    refine runs_while (isNull_cons rfl) (r := .next [("r", .arr (ys ++ [x])), ("l", vlist xs)]) ?_ (.next ?_)
    · refine runs_push rfl (w := x) ?_ (runs_set (w := vlist xs) ?_ runs_nil)
      · exact ev_mem (ev_id rfl) gives_ok
      · exact ev_mem (ev_id rfl) gives_ok
    · simpa [Env.pop] using ih (ys ++ [x])

/-- Where an array is too long, anything holds of what reads its length. -/
theorem ev_long {M ρ x xs v} (hx : List.lookup x ρ = some (.arr xs)) (hl : ¬ xs.length ≤ maxLen) : Evals M ρ (.mem (.id x) "length") v :=
  ev_mem (ev_id hx) (by simp only [member, length, ite_true, hl, ite_false]; exact .inr rfl)
theorem ev_at {M ρ x xs i} {k : Nat} {v} (hx : List.lookup x ρ = some (.arr xs)) (hi : Evals M ρ i (.num k)) (hk : xs[k]? = some v) :
    Evals M ρ (.idx (.id x) i) v :=
  ev_idx (ev_id hx) hi (by
    simp only [element, Int.toNat_natCast, hk, Int.natCast_nonneg, ite_true, Res.of]; split; exact gives_ok; exact .inr rfl)
theorem pred_num {k : Nat} (hk : k + 1 ≤ maxLen) : binop "-" (.num (k + 1 : Nat)) (.num (1 : Nat)) = .ok (.num k) :=
  num_op (by decide) (by simp) (by safely)
theorem pos_num (k : Nat) : binop ">" (.num (k + 1 : Nat)) (.num (0 : Nat)) = .ok (.bool true) := by simp [binop]

theorem arrToList_rt (xs : List Val) : Calls (rtModule h) "arrToList" [.arr xs] (vlist xs) := by
  enter
  refine runs_let (w := .null) ev_null ?_
  by_cases hl : xs.length ≤ maxLen
  · refine runs_let (ev_size rfl) ?_
    suffices ∀ (k : Nat) ys, k ≤ xs.length → Runs (rtModule h) [("i", .num k), ("r", vlist ys), ("xs", .arr xs)] _ (.ret (vlist (xs.take k ++ ys))) by
      have := this xs.length [] (Nat.le_refl _); rw [List.take_length, List.append_nil] at this; exact this
    intro k
    induction k with
    | zero => intro ys _; exact runs_done (ev_op (ev_id rfl) (ev_num rfl) rfl (by decide) (by decide)) (runs_ret (ev_id rfl))
    | succ k ih =>
      intro ys hk
      have hx : xs[k]? = some xs[k] := List.getElem?_eq_getElem hk
      refine runs_while (ev_op (ev_id rfl) (ev_num rfl) (pos_num k) (by decide) (by decide))
        (r := .next [("i", .num k), ("r", vlist (xs[k] :: ys)), ("xs", .arr xs)]) ?_ (.next ?_)
      · refine runs_set (ev_op (ev_id rfl) (ev_num rfl) (pred_num (by omega)) (by decide) (by decide)) (runs_set (ev_obj
          (evf_field (ev_at rfl (ev_id rfl) hx) (evf_field (ev_id rfl) evf_nil))) runs_nil)
      · have := ih (xs[k] :: ys) (by omega)
        rw [List.take_add_one, hx, List.append_assoc]; exact this
  · exact runs_let_long fun _ => ev_long rfl hl

theorem arrSet_rt (xs : List Val) (i : Nat) (x : Val) (hi : i < xs.length) :
    Calls (rtModule h) "arrSet" [.arr xs, .big i, x] (.arr (xs.set i x)) := by
  enter
  refine runs_const (w := .arr xs) (ev_method rfl (ev_id rfl) evs_nil (gives_eq rfl)) ?_
  by_cases hs : safe i = true
  · exact runs_setAt rfl (ev_global rfl (evs_cons (ev_id rfl) evs_nil) (gives_eq (ite_eq_left hs))) hi (ev_id rfl) (runs_ret (ev_id rfl))
  · refine runs_setAt_long rfl (j := .far) (ev_global rfl (evs_cons (ev_id rfl) evs_nil) (gives_eq ?_)) (ev_id rfl) ?_
    · simp only [global, ite_true]; rw [ite_eq_right hs]; exact ite_eq_left (by safely)
    · exact ite_eq_right (by safely)

theorem units_chars (l : List Char) : TSString.decodeCP (TSString.enc l) = l.map fun c => c.val.toNat := by
  have := TSString.decodeCP_enc l []; simpa [TSString.decodeCP_nil] using this
theorem at0 (c : Char) : method (.str (TSString.encCP c.val.toNat)) "codePointAt" [.num (0 : Nat)] = .ok (.num c.val.toNat) := by
  have h := TSString.codePointAt_encCP c []
  rw [List.append_nil] at h
  have hl : 0 < (TSString.encCP c.val.toNat).length := by rw [TSString.encCP_length]; split <;> decide
  simp only [method, Int.natCast_nonneg, Int.toNat_natCast]
  rw [ite_eq_left (by simpa using hl), h]

theorem strChars_rt (l : List Char) : Calls (rtModule h) "strChars" [.str (TSString.enc l)] (vlist (l.map fun c => .num c.val.toNat)) := by
  enter
  refine runs_let (w := .null) ev_null (runs_const (w := .arr (l.map fun c => .str (TSString.encCP c.val.toNat)))
    (ev_static rfl (evs_cons (ev_id rfl) evs_nil) (gives_eq ?_)) ?_)
  · simp [static, units_chars]
  generalize hcs : (l.map fun c => Val.str (TSString.encCP c.val.toNat)) = cs
  have hn : cs.length = l.length := by simp [← hcs]
  by_cases hl : cs.length ≤ maxLen
  · refine runs_let (ev_size rfl) ?_
    suffices ∀ (k : Nat) ys, k ≤ l.length → Runs (rtModule h) [("i", .num k), ("cs", .arr cs), ("r", vlist ys), ("s", .str (TSString.enc l))] _
        (.ret (vlist ((l.take k).map (fun c => .num c.val.toNat) ++ ys))) by
      have := this l.length [] (Nat.le_refl _); rw [List.take_length, List.append_nil] at this; rw [hn]; exact this
    intro k
    induction k with
    | zero => intro ys _; exact runs_done (ev_op (ev_id rfl) (ev_num rfl) rfl (by decide) (by decide)) (runs_ret (ev_id rfl))
    | succ k ih =>
      intro ys hk
      have hc : cs[k]? = some (.str (TSString.encCP l[k].val.toNat)) := by simp [← hcs, List.getElem?_eq_getElem hk]
      refine runs_while (ev_op (ev_id rfl) (ev_num rfl) (pos_num k) (by decide) (by decide))
        (r := .next [("i", .num k), ("cs", .arr cs), ("r", vlist (.num l[k].val.toNat :: ys)), ("s", .str (TSString.enc l))]) ?_ (.next ?_)
      · refine runs_set (ev_op (ev_id rfl) (ev_num rfl) (pred_num (by omega)) (by decide) (by decide)) (runs_set (ev_obj
          (evf_field (ev_method rfl (ev_at rfl (ev_id rfl) hc) (evs_cons (ev_num rfl) evs_nil) (gives_eq (at0 _)))
            (evf_field (ev_id rfl) evf_nil))) runs_nil)
      · have := ih (.num l[k].val.toNat :: ys) (by omega)
        rw [List.take_add_one, List.getElem?_eq_getElem hk, List.map_append, List.append_assoc]; exact this
  · exact runs_let_long fun _ => ev_long rfl hl

theorem strOfChars_rt (ns : List Nat) (hv : ∀ n ∈ ns, n.isValidChar) :
    Calls (rtModule h) "strOfChars" [vlist (ns.map fun n : Nat => .num n)] (.str (TSString.enc (ns.map Char.ofNat))) := by
  enter
  refine runs_let (w := .str []) ev_str ?_
  suffices ∀ u, Runs (rtModule h) [("r", .str u), ("cs", vlist (ns.map fun n : Nat => .num n))] _ (.ret (.str (u ++ TSString.enc (ns.map Char.ofNat)))) from this []
  induction ns with
  | nil => intro u; exact runs_done (isNull_nil rfl) (runs_ret (by simpa [TSString.enc] using ev_id rfl))
  | cons n ns ih =>
    intro u
    have hn : n.isValidChar := hv n (by simp)
    have hn' : ((0 : Int) ≤ n ∧ (n : Int) ≤ 0x10ffff) := by unfold Nat.isValidChar at hn; omega
    refine runs_while (isNull_cons rfl) (r := .next [("r", .str (u ++ TSString.encCP n)), ("cs", vlist (ns.map fun n : Nat => .num n))]) ?_ (.next ?_)
    · refine runs_set (ev_op (ev_id rfl) (ev_static rfl (evs_cons (ev_mem (ev_id rfl) gives_ok) evs_nil) (w := .str (TSString.encCP n)) (gives_eq ?_))
        rfl (by decide) (by decide)) (runs_set (w := vlist (ns.map fun n : Nat => .num n)) (ev_mem (ev_id rfl) gives_ok) runs_nil)
      simp [static, hn'.2]
    · have := ih (fun n h => hv n (by simp [h])) (u ++ TSString.encCP n)
      rw [List.map_cons (f := Char.ofNat), TSString.enc_cons, TSString.ofNat_val_valid n hn, ← List.append_assoc]; exact this

theorem num_lt (a b : Nat) : binop "<" (.num a) (.num b) = .ok (.bool (decide (a < b))) := by simp [binop]
theorem num_gt (a b : Nat) : binop ">" (.num a) (.num b) = .ok (.bool (decide (b < a))) := by simp [binop]
theorem num_ge (a b : Nat) : binop ">=" (.num a) (.num b) = .ok (.bool (decide (b ≤ a))) := by simp [binop]
theorem num_ne (a b : Nat) : binop "!==" (.num a) (.num b) = .ok (.bool (!decide (a = b))) := by simp [binop, strictEq, Res.bind, Int.ofNat_inj]
theorem num_add {a b : Nat} (h : a + b ≤ maxLen + 2) : binop "+" (.num a) (.num b) = .ok (.num (a + b : Nat)) :=
  num_op (by decide) (by simp) (by safely)
theorem ev_point {M ρ x i u} {k : Nat} (hx : List.lookup x ρ = some (.str u)) (hi : List.lookup i ρ = some (.num k)) (hc : List.lookup x ρ = some (.str u) → callee M ρ (.mem (.id x) "codePointAt") = .method (.id x) "codePointAt")
    (hk : k < u.length) : Evals M ρ (.call (.mem (.id x) "codePointAt") [.id i]) (.num (TSString.codePointAt u k)) :=
  ev_method (hc hx) (ev_id hx) (evs_cons (ev_id hi) evs_nil) (gives_eq (by simp [method, hk]))
theorem ev_step {M ρ i x} {k n : Nat} (hi : List.lookup i ρ = some (.num k)) (hx : List.lookup x ρ = some (.num n)) (hk : k ≤ maxLen) :
    Evals M ρ (.bin "+" (.id i) (.cond (.bin ">" (.id x) (.num 65535 false)) (.num 2 false) (.num 1 false))) (.num (k + (if 0xFFFF < n then 2 else 1) : Nat)) := by
  refine ev_op (ev_id hi) (w := .num (if 0xFFFF < n then 2 else 1 : Nat))
    (ev_cond (ev_op (ev_id hx) (ev_num rfl) (num_gt _ _) (by decide) (by decide)) ?_) (num_add (by split <;> omega)) (by decide) (by decide)
  by_cases h : 65535 < n <;> simp only [h, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true] <;> exact ev_num rfl

theorem strLt_rt (a b : List Nat) : Calls (rtModule h) "strLt" [.str a, .str b] (.bool (TSString.stringLt a b)) := by
  enter
  refine runs_let (ev_num rfl) (runs_let (ev_num rfl) ?_)
  suffices ∀ (n i j : Nat), (a.length - i) + (b.length - j) ≤ n → Runs (rtModule h) [("j", .num j), ("i", .num i), ("a", .str a), ("b", .str b)] _
      (.ret (.bool (TSString.stringLtLoop a b i j))) from this _ 0 0 (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro i j hn
    rw [TSString.stringLtLoop, dite_eq_right (by omega)]
    refine runs_done ?_ (runs_ret ?_)
    · exact ev_andF (ev_op (ev_id rfl) (ev_len rfl) (by rw [num_lt, decide_eq_false (by omega)]) (by decide) (by decide))
    · refine ev_andT (ev_op (ev_id rfl) (ev_len rfl) (by rw [num_ge, decide_eq_true (by omega)]) (by decide) (by decide)) ?_
      exact ev_op (ev_id rfl) (ev_len rfl) (by rw [num_lt]; congr 2; simp; omega) (by decide) (by decide)
  | succ n ih =>
    intro i j hn
    by_cases hi : i < a.length
    case neg =>
      rw [TSString.stringLtLoop, dite_eq_right (by omega)]
      refine runs_done (ev_andF (ev_op (ev_id rfl) (ev_len rfl) (by rw [num_lt, decide_eq_false hi]) (by decide) (by decide))) (runs_ret ?_)
      refine ev_andT (ev_op (ev_id rfl) (ev_len rfl) (by rw [num_ge, decide_eq_true (by omega)]) (by decide) (by decide)) ?_
      exact ev_op (ev_id rfl) (ev_len rfl) (by rw [num_lt]; congr 2; simp; omega) (by decide) (by decide)
    have c1 := fun M : Module => ev_op (M := M) (ρ := [("j", .num j), ("i", .num i), ("a", .str a), ("b", .str b)]) (o := "<") (a := .id "i") (b := .mem (.id "a") "length")
      (r := .bool true) (ev_id rfl) (ev_len rfl) (by rw [num_lt, decide_eq_true hi]) (by decide) (by decide)
    by_cases hj : j < b.length
    case neg =>
      rw [TSString.stringLtLoop, dite_eq_right (by omega)]
      refine runs_done (ev_andT (c1 _) (ev_op (ev_id rfl) (ev_len rfl) (by rw [num_lt, decide_eq_false hj]) (by decide) (by decide))) (runs_ret ?_)
      rw [decide_eq_false (by omega)]
      exact ev_andF (ev_op (ev_id rfl) (ev_len rfl) (by rw [num_ge, decide_eq_false (by omega)]) (by decide) (by decide))
    have long : ∀ {x u} {ρ : Env} {v}, List.lookup x ρ = some (.str u) → ¬ u.length ≤ maxLen → Evals (rtModule h) ρ (.mem (.id x) "length") v :=
      fun hx hl => ev_mem (ev_id hx) (by simp only [member, length, ite_true, hl, ite_false]; exact .inr rfl)
    by_cases ha : a.length ≤ maxLen
    case neg => exact runs_while_long fun _ => ev_and_long fun _ => ev_op_long (by decide) (by decide) (ev_id rfl) fun _ => long rfl ha
    by_cases hb : b.length ≤ maxLen
    case neg => exact runs_while_long fun _ => ev_andT (c1 _) (ev_op_long (by decide) (by decide) (ev_id rfl) fun _ => long rfl hb)
    have c2 := ev_andT (c1 (rtModule h)) (ev_op (o := "<") (a := .id "j") (b := .mem (.id "b") "length") (r := .bool true) (ev_id rfl) (ev_len rfl)
      (by rw [num_lt, decide_eq_true hj]) (by decide) (by decide))
    rw [TSString.stringLtLoop, dite_eq_left ⟨hi, hj⟩]
    dsimp only
    by_cases hx : TSString.codePointAt a i = TSString.codePointAt b j
    · rw [ite_eq_right (by simpa using hx)]
      refine runs_while c2 (r := .next [("y", .num (TSString.codePointAt b j)), ("x", .num (TSString.codePointAt a i)),
        ("j", .num (j + (if 0xFFFF < TSString.codePointAt b j then 2 else 1) : Nat)), ("i", .num (i + (if 0xFFFF < TSString.codePointAt a i then 2 else 1) : Nat)),
        ("a", .str a), ("b", .str b)]) ?_ (.next ?_)
      · refine runs_const (ev_point rfl rfl (fun _ => rfl) hi) (runs_const (ev_point rfl rfl (fun _ => rfl) hj) (runs_ifF
          (ev_op (ev_id rfl) (ev_id rfl) (by rw [num_ne, decide_eq_true hx]; rfl) (by decide) (by decide)) ?_))
        exact runs_set (ev_step rfl rfl (by omega)) (runs_set (ev_step rfl rfl (by omega)) runs_nil)
      · exact ih _ _ (by split <;> split <;> omega)
    · rw [ite_eq_left (by simpa using hx)]
      refine runs_while c2 (r := .ret _) ?_ .ret
      refine runs_const (ev_point rfl rfl (fun _ => rfl) hi) (runs_const (ev_point rfl rfl (fun _ => rfl) hj) (runs_ifT
          (ev_op (ev_id rfl) (ev_id rfl) (by rw [num_ne, decide_eq_false hx]; rfl) (by decide) (by decide)) (runs_ret ?_)))
      exact ev_op (ev_id rfl) (ev_id rfl) (num_lt _ _) (by decide) (by decide)

end Leanto.Backend.TypeScript
