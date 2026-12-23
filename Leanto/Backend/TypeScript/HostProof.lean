import Leanto.Backend.TypeScript.OpProof
import Leanto.Backend.TypeScript.TSTree
import Leanto.Verification.JSOps
/-!
# The checks of what a host's function returns

`rt.hostNat(f(x))`: a value of the type passes the check, and is what the check returns. (Any other value is an error,
not an answer: that is for the host's sake, and nothing here needs it.)
-/
namespace Leanto.Backend.TypeScript
open Correctness.Runtime Leanto.Verification
attribute [local instance] jsLang
variable {h : Nat → List Val → Option Val}

/-- `typeof x === "number"` -/
theorem is_type {M ρ x v} {t : String} (hx : List.lookup x ρ = some v) (ht : v.type = t) (h : t.toList.map (·.toNat) = TSString.enc t.toList) :
    Evals M ρ (.bin "===" (.typeof (.id x)) (.str t)) (.bool true) :=
  ev_op (ev_typeof (ev_id hx)) ev_str (by rw [ht, h]; simp [binop, strictEq, Res.bind]) (by decide) (by decide)
theorem is_num {M ρ x} {n : Nat} (hx : List.lookup x ρ = some (.num n)) : Evals M ρ (.bin "===" (.typeof (.id x)) (.str "number")) (.bool true) :=
  is_type hx rfl (by decide)
theorem big_ge (n : Nat) : binop ">=" (.big n) (.big (0 : Nat)) = .ok (.bool true) := by simp [binop]
theorem hostNat_rt (n : Nat) : Calls (rtModule h) "hostNat" [.big n] (.big n) := by
  enter
  exact runs_ret (ev_condT (ev_andT (is_type rfl rfl (by decide)) (ev_op (ev_id rfl) ev_big (big_ge n) (by decide) (by decide))) (ev_id rfl))
theorem hostInt_rt (i : Int) : Calls (rtModule h) "hostInt" [.big i] (.big i) := by
  enter; exact runs_ret (ev_condT (is_type rfl rfl (by decide)) (ev_id rfl))
theorem hostBool_rt (b : Bool) : Calls (rtModule h) "hostBool" [.bool b] (.bool b) := by
  enter; exact runs_ret (ev_condT (is_type rfl rfl (by decide)) (ev_id rfl))
/-- (`big_lt` is of any two numbers: with 2 ^ 64 in the place of one, a checker that isn't Lean's kernel counted up to it.) -/
theorem hostU64_rt (n : Nat) (hn : n < 2 ^ 64) : Calls (rtModule h) "hostU64" [.big n] (.big n) := by
  enter
  exact runs_ret (ev_condT (ev_andT (ev_andT (is_type rfl rfl (by decide)) (ev_op (ev_id rfl) ev_big (big_ge n) (by decide) (by decide)))
    (ev_op (ev_id rfl) ev_big (by rw [big_lt, decide_eq_true (by omega)]) (by decide) (by decide))) (ev_id rfl))

theorem num_le (a b : Nat) : binop "<=" (.num a) (.num b) = .ok (.bool (decide (a ≤ b))) := by simp [binop]

theorem hostU_rt (max n : Nat) (hn : n ≤ max) : Calls (rtModule h) "hostU" [.num max, .num n] (.num n) := by
  enter
  refine runs_ret (ev_condT (ev_andT (ev_andT (ev_andT (is_num rfl) (ev_static rfl (evs_cons (ev_id rfl) evs_nil) (gives_eq rfl))) ?_) ?_) (ev_id rfl))
  · exact ev_op (ev_id rfl) (ev_num rfl) (by rw [num_ge]; rfl) (by decide) (by decide)
  · exact ev_op (ev_id rfl) (ev_id rfl) (by rw [num_le, decide_eq_true hn]) (by decide) (by decide)
theorem hostU8_rt (n : Nat) (hn : n < 2 ^ 8) : Calls (rtModule h) "hostU8" [.num n] (.num n) := by
  enter; exact runs_ret (ev_own rfl (evs_cons (ev_num rfl) (evs_cons (ev_id rfl) evs_nil)) (hostU_rt 255 n (by omega)))
theorem hostU16_rt (n : Nat) (hn : n < 2 ^ 16) : Calls (rtModule h) "hostU16" [.num n] (.num n) := by
  enter; exact runs_ret (ev_own rfl (evs_cons (ev_num rfl) (evs_cons (ev_id rfl) evs_nil)) (hostU_rt 65535 n (by omega)))
theorem hostU32_rt (n : Nat) (hn : n < 2 ^ 32) : Calls (rtModule h) "hostU32" [.num n] (.num n) := by
  enter; exact runs_ret (ev_own rfl (evs_cons (ev_num rfl) (evs_cons (ev_id rfl) evs_nil)) (hostU_rt 4294967295 n (by omega)))

theorem hostChar_rt (n : Nat) (hn : n.isValidChar) : Calls (rtModule h) "hostChar" [.num n] (.num n) := by
  have hn : n < 55296 ∨ 57343 < n ∧ n < 1114112 := hn
  enter
  refine runs_ret (ev_condT (ev_andT (ev_andT (ev_andT (ev_andT (is_num rfl) (ev_static rfl (evs_cons (ev_id rfl) evs_nil) (gives_eq rfl))) ?_) ?_) ?_) (ev_id rfl))
  · exact ev_op (ev_id rfl) (ev_num rfl) (by rw [num_ge]; rfl) (by decide) (by decide)
  · exact ev_op (ev_id rfl) (ev_num rfl) (by rw [num_le, decide_eq_true (by omega)]) (by decide) (by decide)
  · by_cases h1 : n < 55296
    · exact ev_orT (ev_op (ev_id rfl) (ev_num rfl) (by rw [num_lt, decide_eq_true h1]) (by decide) (by decide))
    · exact ev_orF (ev_op (ev_id rfl) (ev_num rfl) (by rw [num_lt, decide_eq_false h1]) (by decide) (by decide))
        (ev_op (ev_id rfl) (ev_num rfl) (by rw [num_gt, decide_eq_true (by omega)]) (by decide) (by decide))

theorem same_type {u} : binop "!==" (.str ((Val.type (.str u)).toList.map (·.toNat))) (.str (TSString.enc (Val.type (.str u)).toList)) = .ok (.bool false) := by
  rw [show (Val.type (.str u)).toList.map (·.toNat) = TSString.enc (Val.type (.str u)).toList from (by decide : "string".toList.map (·.toNat) = TSString.enc "string".toList)]
  simp [binop, strictEq, Res.bind]
theorem hostStr_rt (l : List Char) : Calls (rtModule h) "hostStr" [.str (TSString.enc l)] (.str (TSString.enc l)) := by
  enter
  refine runs_ifF (ev_op (ev_typeof (ev_id rfl)) ev_str (r := .bool false) same_type (by decide) (by decide)) (runs_let (ev_num rfl) ?_)
  by_cases hl : (TSString.enc l).length ≤ maxLen
  case neg =>
    exact runs_while_long fun _ => ev_op_long (by decide) (by decide) (ev_id rfl) fun _ =>
      ev_mem (ev_id rfl) (by simp only [member, length, ite_true, hl, ite_false]; exact .inr rfl)
  suffices ∀ (b a : List Char), l = a ++ b → Runs (rtModule h) [("i", .num (TSString.enc a).length), ("v", .str (TSString.enc l))] _
      (.ret (.str (TSString.enc l))) from this l [] rfl
  intro b
  induction b with
  | nil =>
    intro a e
    rw [List.append_nil] at e; subst e
    exact runs_done (ev_op (ev_id rfl) (ev_len rfl) (by rw [num_lt, decide_eq_false (Nat.lt_irrefl _)]) (by decide) (by decide)) (runs_ret (ev_id rfl))
  | cons c b ih =>
    intro a e
    have hu : TSString.enc l = TSString.enc a ++ (TSString.encCP c.val.toNat ++ TSString.enc b) := by rw [e, enc_append, TSString.enc_cons]
    have hc : (TSString.encCP c.val.toNat).length = if 0xFFFF < c.val.toNat then 2 else 1 := TSString.encCP_length _
    have hi : (TSString.enc a).length < (TSString.enc l).length := by
      rw [hu, List.length_append, List.length_append, hc]; split <;> omega
    have hp : TSString.codePointAt (TSString.enc l) (TSString.enc a).length = c.val.toNat := by
      rw [hu, TSString.codePointAt_append, TSString.codePointAt_encCP]
    have hv : c.val.toNat < 55296 ∨ 57343 < c.val.toNat ∧ c.val.toNat < 1114112 := c.valid
    refine runs_while (ev_op (ev_id rfl) (ev_len rfl) (by rw [num_lt, decide_eq_true hi]) (by decide) (by decide))
      (r := .next [("c", .num c.val.toNat), ("i", .num ((TSString.enc a).length + (if 0xFFFF < c.val.toNat then 2 else 1) : Nat)), ("v", .str (TSString.enc l))]) ?_ (.next ?_)
    · refine runs_const (w := .num c.val.toNat) (by have := ev_point (M := rtModule h) (x := "v") (i := "i") (ρ := [("i", .num (TSString.enc a).length), ("v", .str (TSString.enc l))]) rfl rfl (fun _ => rfl) hi; rw [hp] at this; exact this) (runs_ifF ?_ (runs_set (ev_step rfl rfl (by omega)) runs_nil))
      by_cases h1 : 55296 ≤ c.val.toNat
      · exact ev_andT (ev_op (ev_id rfl) (ev_num rfl) (by rw [num_ge, decide_eq_true h1]) (by decide) (by decide))
          (ev_op (ev_id rfl) (ev_num rfl) (by rw [num_le, decide_eq_false (by omega)]) (by decide) (by decide))
      · exact ev_andF (ev_op (ev_id rfl) (ev_num rfl) (by rw [num_ge, decide_eq_false h1]) (by decide) (by decide))
    · have := ih (a ++ [c]) (by simp [e])
      rw [enc_append, List.length_append, TSString.enc_cons, List.length_append, hc] at this
      exact this

/-- A check gives back what is of its type. -/
theorem host_same [JHost] {D r c v w u} (hc : hostCheck r = some c) (hr : Rep D r v w) (s : Same w u) : Calls (rtModule h) c [u] u := by
  unfold hostCheck at hc
  split at hc <;> cases hc
  · obtain ⟨n, _, rfl⟩ := Leanto.Verification.ToJS.rep_nat_js hr; cases s; exact hostNat_rt n
  · obtain ⟨n, _, rfl⟩ := Leanto.Verification.ToJS.rep_int_js hr; cases s; exact hostInt_rt n
  · cases hr; cases s; exact hostStr_rt _
  · cases hr; cases s; exact hostChar_rt _ ‹_›
  · obtain ⟨n, _, hn, rfl⟩ := Leanto.Verification.ToJS.rep_u_js hr; cases s; exact hostU8_rt n hn
  · obtain ⟨n, _, hn, rfl⟩ := Leanto.Verification.ToJS.rep_u_js hr; cases s; exact hostU16_rt n hn
  · obtain ⟨n, _, hn, rfl⟩ := Leanto.Verification.ToJS.rep_u_js hr; cases s; exact hostU32_rt n hn
  · obtain ⟨n, _, hn, rfl⟩ := Leanto.Verification.ToJS.rep_u_js hr; cases s; exact hostU64_rt n hn
  · cases hr with | data hd _ _ =>
    simp only [Types.get, ite_true, Option.some.injEq] at hd; subst hd
    simp only [boolDef, build] at s; cases s; exact hostBool_rt _

end Leanto.Backend.TypeScript
