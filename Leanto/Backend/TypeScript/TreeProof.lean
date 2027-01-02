import Leanto.Backend.TypeScript.TSBody
import Leanto.Backend.TypeScript.HostProof
import Leanto.Backend.TypeScript.Agree
import Leanto.Verification.ToJSProof
import Leanto.Verification.JSOps
/-!
# What is written means what the JavaScript tree means

`DEv` (Leanto/Verification/JSDepth.lean) says what an expression of the JavaScript tree gives, where calls give what `K` says. What
`expr` writes gives the same in the model of TypeScript (Model.lean), with rt.ts's own code for the operations (`expr_same`); `okE` says
which code that is proved of. With the general proof of statements that is so of functions, and by how deep their calls go, of all that
a module does (`calls_ok`).
-/
namespace Leanto.Backend.TypeScript
open Check.Code (Fun)
open Leanto.Core Leanto.Verification Correctness.Runtime
attribute [local instance] jsLang

variable {N : List (String × String)} {K : Verification.Calls} {P : JProg} {M : Module} {R : List String} {C : Cx} {c : Ctx}

/-- What `σ` has where the proved tree has `ρ`: the variables, and none of the names `R`. -/
structure Sees (R : List String) (c : Ctx) (ρ : JEnv) (σ : Env) : Prop where
  vars : ∀ {x y t w}, c.vars.lookup x = some (y, t) → c.unset.contains x = false → ρ.lookup x = some w → ∃ v, σ.lookup y = some v ∧ Same w v
  clean : ∀ x ∈ R, σ.lookup x = none

/-! ## Fields -/

/-- The fields' expressions, and what they give. -/
theorem Args.fields {σ xs ws} (h : Args M σ xs ws) : ∃ vs, SameAll ws vs ∧
    ∀ (fs : List String) (acc : List (String × Val)), EvalsF M σ acc (fs.zip xs) ((fs.zip vs).foldl (fun a p => put a p.1 p.2) acc) := by
  induction h with
  | nil => exact ⟨[], .nil, fun fs acc => by simp only [List.zip_nil_right, List.foldl_nil]; exact evf_nil⟩
  | cons s h _ ih =>
    obtain ⟨vs, h1, h2⟩ := ih
    exact ⟨_, .cons s h1, fun fs acc => match fs with
      | [] => by simp only [List.zip_nil_left, List.foldl_nil]; exact evf_nil
      | f :: fs => by simp only [List.zip_cons_cons, List.foldl_cons]; exact evf_field h (h2 fs _)⟩
theorem zip_names {α} : ∀ {fs : List String} {ws : List α}, ((fs.zip ws).map (·.1)).Sublist fs := by
  intro fs
  induction fs with
  | nil => intro ws; simp
  | cons f fs ih => intro ws; cases ws with | nil => simp | cons w ws => simp only [List.zip_cons_cons, List.map_cons]; exact .cons_cons _ ih
theorem put_new {o : List (String × Val)} {f v} (h : f ∉ o.map (·.1)) : put o f v = o ++ [(f, v)] := by
  induction o with
  | nil => rfl
  | cons p o ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [put, ite_eq_right (Ne.symm h.1), ih h.2, List.cons_append]
theorem puts_new {new : List (String × Val)} : ∀ {o : List (String × Val)}, (new.map (·.1)).Nodup → (∀ p ∈ new, p.1 ∉ o.map (·.1)) →
    new.foldl (fun a p => put a p.1 p.2) o = o ++ new := by
  induction new with
  | nil => intro o _ _; simp
  | cons p new ih =>
    intro o hd ho
    simp only [List.map_cons, List.nodup_cons] at hd
    rw [List.foldl_cons, put_new (ho p (by simp)), ih hd.2 fun q hq => ?_]
    · simp
    · simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton, not_or]
      exact ⟨ho q (by simp [hq]), fun e => hd.1 (e ▸ List.mem_map_of_mem hq)⟩
theorem put_old {o : List (String × Val)} {f v} (hd : (o.map (·.1)).Nodup) (h : f ∈ o.map (·.1)) :
    put o f v = o.map fun p => if p.1 = f then (f, v) else p := by
  induction o with
  | nil => simp at h
  | cons p o ih =>
    simp only [List.map_cons, List.nodup_cons] at hd
    simp only [put, List.map_cons]
    by_cases e : p.1 = f
    · simp only [e, ite_true]
      refine congrArg _ (Eq.symm ?_)
      rw [List.map_congr_left (g := id)]
      · simp
      · intro q hq; exact ite_eq_right fun e' => hd.1 (by rw [e, ← e']; exact List.mem_map_of_mem hq)
    · simp only [e, ite_false]
      rw [ih hd.2 (by simpa [Ne.symm e] using h)]
/-- `{ …o, f: v }` is what `override` says. -/
theorem puts_old : ∀ {fs : List String} {ws vs} {o : List (String × J)} {o'}, SameF o o' → SameAll ws vs → Has o fs →
    SameF (override o (fs.zip ws)) ((fs.zip vs).foldl (fun a p => put a p.1 p.2) o') := by
  intro fs
  induction fs with
  | nil => intro ws vs o o' s _ _; simpa [override] using s
  | cons f fs ih =>
    intro ws vs o o' s sw h
    cases ws with
    | nil => cases sw; simpa [override] using s
    | cons w ws =>
      cases sw with | cons s1 sw =>
      obtain ⟨h1, h2, h3⟩ := h
      simp only [List.nodup_cons] at h2
      simp only [List.zip_cons_cons, List.foldl_cons]
      have e : override o ((f, w) :: fs.zip ws) = override (o.map fun p => if p.1 = f then (f, w) else p) (fs.zip ws) := by
        simp only [override, List.map_map]
        refine List.map_congr_left fun p _ => ?_
        simp only [Function.comp, List.lookup]
        by_cases hp : p.1 = f
        · simp only [hp, ite_true, beq_self_eq_true, Option.getD_some]
          rw [lookup_none fun hm => h2.1 (zip_names.subset hm)]; rfl
        · simp only [hp, ite_false, beq_eq_false_iff_ne.2 hp]
      have names : (o.map fun p => if p.1 = f then (f, w) else p).map (·.1) = o.map (·.1) := by
        rw [List.map_map]; refine List.map_congr_left fun p _ => ?_
        simp only [Function.comp]; split <;> simp [*]
      rw [e, put_old (by rw [← s.names]; exact h1) (by rw [← s.names]; exact h3 f (by simp))]
      refine ih ?_ sw ⟨by rw [names]; exact h1, h2.2, fun g hg => by rw [names]; exact h3 g (by simp [hg])⟩
      clear e names h1 h3 ih
      induction o generalizing o' with
      | nil => cases s; exact .nil
      | cons p o ih =>
        cases s with | cons s2 s =>
        simp only [List.map_cons]
        split
        · exact .cons s1 (ih s)
        · exact .cons s2 (ih s)

/-! ## Expressions -/

/-- A call of what is named `n` gives `v`: of the module's function, or of another file's. -/
def Reaches (M : Module) (R : List String) (n : String) (vs : List Val) (v : Val) : Prop :=
  (path n = .id n ∧ n ∈ R ∧ (find M.own n).isSome = true ∧ Calls M n vs v) ∨
  ∃ g m F, path n = .mem (.id g) m ∧ g ∈ R ∧ g ≠ "rt" ∧ find M.own g = none ∧ M.files.lookup g = some F ∧ F.exports.contains m = true ∧
    Calls { M with own := F.own, files := F.files } m vs v
variable [JHost]
/-- What an expression can count on: rt.ts, the host's functions, and calls. `N`: the functions that it can call, with their names; `R`: the names that no variable has. -/
structure World (N : List (String × String)) (K : Verification.Calls) (M : Module) (R : List String) : Prop extends Rt M where
  plain : ∀ x ∈ "rt" :: globals, x ∈ R
  hosts : ∀ {k τ ws vs w}, JHost.host k τ ws = some w → SameAll ws vs → ∃ v, M.host k vs = some v ∧ Same w v
  calls : ∀ {f ws vs w}, K f ws w → (N.lookup f).isSome = true → SameAll ws vs → ∃ v, Same w v ∧ Reaches M R (Cx.name ⟨N⟩ f) vs v
omit [JHost] in
theorem Sees.plain [JHost] {ρ σ} (h : Sees R c ρ σ) (W : World N K M R) : Plain σ := fun x hx => h.clean x (W.plain x hx)
omit [JHost] in
theorem id_value {σ x v} (h : Evals M σ (.id x) v) : σ.lookup x = some v := by
  obtain ⟨n, h⟩ := h
  have h := h 1
  rw [Nat.add_comm, eval] at h
  cases hx : σ.lookup x with
  | none => rw [hx] at h; rcases h with h | h <;> cases h
  | some u => rw [hx] at h; rcases h with h | h <;> cases h; rfl

/-- An expression gives the same, however it is written. -/
def Expr1 (C : Cx) (M : Module) (ρ : Env) (e : JE) (w : J) : Prop :=
  ∃ v, Same w v ∧ Evals M ρ (expr C e) v ∧ (∀ b, w = .bool b → Evals M ρ (negate e (expr C e)) (.bool !b)) ∧ Evals M ρ (named C e) v
omit [JHost] in
theorem Expr1.plain {ρ e w v} (s : Same w v) (h : Evals M ρ (expr C e) v) (hn : negate e (expr C e) = .un "!" (expr C e))
    (hm : named C e = expr C e) : Expr1 C M ρ e w :=
  ⟨v, s, h, fun b hb => by subst hb; cases s; rw [hn]; exact ev_not h, by rw [hm]; exact h⟩
omit [JHost] in
theorem Expr1.lit {ρ e w v} (s : Same w v) (h : Evals M ρ (expr C e) v) (hn : negate e (expr C e) = .un "!" (expr C e))
    (hm : named C e = if needsConst e then .cast "const" (expr C e) else expr C e) : Expr1 C M ρ e w :=
  ⟨v, s, h, fun b hb => by subst hb; cases s; rw [hn]; exact ev_not h, by rw [hm]; split; exact ev_cast h; exact h⟩
omit [JHost] in
theorem Expr1.value {ρ e w} (h : Expr1 C M ρ e w) (T t) : ∃ v, Same w v ∧ Evals M ρ (value C T t e) v := by
  obtain ⟨v, s, h, _, hn⟩ := h
  refine ⟨v, s, ?_⟩
  unfold TypeScript.value; split
  · split; exact ev_cast h; exact h
  · exact hn
omit [JHost] in
theorem ev_isNull {ρ e w v} (s : Same w v) (h : Evals M ρ e v) : Evals M ρ (.bin "===" e (.sym "null")) (.bool w.isNull) ∧ Evals M ρ (.bin "!==" e (.sym "null")) (.bool !w.isNull) :=
  ⟨ev_op h ev_null (by cases s <;> rfl) (by decide) (by decide), ev_op h ev_null (by cases s <;> rfl) (by decide) (by decide)⟩

omit [JHost] in
theorem name_eq {f n} (h : N.lookup f = some n) : Cx.name ⟨N⟩ f = n := by simp only [Cx.name, Names.look_eq, h, Option.getD_some]
omit [JHost] in
theorem call_expr {C : Cx} (hN : C.names = N) {f es σ vs w v} (K : ∀ x ∈ R, σ.lookup x = none) (hv : EvalsAll M σ (exprs C es) vs)
    (s : Same w v) (hc : Reaches M R (Cx.name ⟨N⟩ f) vs v) : Expr1 C M σ (.call f es) w := by
  have e : Cx.name ⟨N⟩ f = C.name f := by unfold Cx.name; rw [hN]
  rw [e] at hc
  rcases hc with ⟨hp, hR, hg, hc⟩ | ⟨g, m, F, hp, hR, hrt, hg, hF, he, hc⟩
  · exact .plain s (by
      simp only [expr, hp]
      exact ev_own (by simp only [callee, K _ hR, hg, ite_true]) hv hc) (by simp only [expr, negate, hp]) (by simp only [named])
  · exact .plain s (by
      simp only [expr, hp]
      exact ev_other (by simp only [callee, K _ hR, hrt, hg, hF, Option.isSome_none, Bool.false_eq_true, ite_false]) hv he hc)
      (by simp only [expr, negate, hp]) (by simp only [named])

mutual
theorem expr_same (W : World N K M R) {C : Cx} (hN : C.names = N) {ρ e w} : DEv K ρ e w → okE C c e = true → ∀ {σ}, Sees R c ρ σ → Expr1 C M σ e w
  | .var (x := x) hx, ok, _, E => by
    simp only [okE, Names.look_eq] at ok
    split at ok
    · rename_i y t hy
      simp only [Bool.and_eq_true, Names.same_eq, beq_iff_eq, Bool.not_eq_true', Names.has_eq] at ok
      obtain ⟨rfl, hu⟩ := ok
      obtain ⟨v, hv, s⟩ := E.vars hy hu hx
      exact .plain s (by simp only [expr]; exact ev_id hv) (by simp only [negate]) (by simp only [named])
    · cases ok
  | .big (i := i) (nat := nat), ok, σ, _ => by
    have hi : (if nat then Lang.nat i.toNat else Lang.int i : J) = .big i := by
      cases nat
      · rfl
      · simp only [okE, Bool.not_true, Bool.false_or, decide_eq_true_eq] at ok
        exact congrArg J.big (Int.toNat_of_nonneg ok)
    rw [hi]
    refine .plain .big ?_ (by simp only [expr]; split <;> simp only [negate]) (by simp only [named])
    simp only [expr]; split
    · have := ev_neg (M := M) (ρ := σ) (ev_big (k := i.natAbs)); rwa [show -((i.natAbs : Nat) : Int) = i by omega] at this
    · have := ev_big (M := M) (ρ := σ) (k := i.natAbs); rwa [show ((i.natAbs : Nat) : Int) = i by omega] at this
  | .num, ok, _, _ => by
    simp only [okE, decide_eq_true_eq] at ok
    exact .plain (.num ok) (by simp only [expr]; split <;> first | exact ev_chr (by safely) | exact ev_num (by safely)) (by simp only [expr, negate]) (by simp only [named])
  | .str, _, _, _ => .plain .str (by simp only [expr]; exact ev_str) (by simp only [expr, negate]) (by simp only [named])
  | .bool, _, _, _ => .plain .bool (by simp only [expr]; exact ev_bool) (by simp only [expr, negate]) (by simp only [named])
  | .null, _, _, _ => .plain .null (by simp only [expr]; exact ev_null) (by simp only [expr, negate]) (by simp only [named])
  | .ncmp (o := o) ha hb, ok, _, E => by
    simp only [okE, Bool.and_eq_true] at ok
    obtain ⟨_, s, ha, _⟩ := expr_same W hN ha ok.1 E; cases s
    obtain ⟨_, s, hb, _⟩ := expr_same W hN hb ok.2 E; cases s
    refine ⟨_, .bool, ?_, fun b h => ?_, ?_⟩
    · simp only [expr]; cases o <;> exact ev_op ha hb (by opposite) (by decide) (by decide)
    · cases h; simp only [expr]
      cases o <;> simp only [negate] <;> exact ev_op ha hb (by opposite) (by decide) (by decide)
    · simp only [named, expr]; cases o <;> exact ev_op ha hb (by opposite) (by decide) (by decide)
  | .not ha, ok, _, E => by
    simp only [okE] at ok
    obtain ⟨_, s, _, hn, _⟩ := expr_same W hN ha ok E
    have := hn _ rfl
    exact ⟨_, .bool, by simp only [expr]; exact this, fun b h => by cases h; simp only [expr, negate]; exact ev_not this,
      by simp only [named, expr]; exact this⟩
  | .andF ha, ok, _, E => by
    simp only [okE, Bool.and_eq_true] at ok
    obtain ⟨_, s, ha, _⟩ := expr_same W hN ha ok.1 E; cases s
    exact .plain .bool (by simp only [expr]; exact ev_andF ha) (by simp only [expr, negate]) (by simp only [named])
  | .andT ha hb, ok, _, E => by
    simp only [okE, Bool.and_eq_true] at ok
    obtain ⟨_, s, ha, _⟩ := expr_same W hN ha ok.1 E; cases s
    obtain ⟨_, s, hb, _⟩ := expr_same W hN hb ok.2 E
    exact .plain s (by simp only [expr]; exact ev_andT ha hb) (by simp only [expr, negate]) (by simp only [named])
  | .orT ha, ok, _, E => by
    simp only [okE, Bool.and_eq_true] at ok
    obtain ⟨_, s, ha, _⟩ := expr_same W hN ha ok.1 E; cases s
    exact .plain .bool (by simp only [expr]; exact ev_orT ha) (by simp only [expr, negate]) (by simp only [named])
  | .orF ha hb, ok, _, E => by
    simp only [okE, Bool.and_eq_true] at ok
    obtain ⟨_, s, ha, _⟩ := expr_same W hN ha ok.1 E; cases s
    obtain ⟨_, s, hb, _⟩ := expr_same W hN hb ok.2 E
    exact .plain s (by simp only [expr]; exact ev_orF ha hb) (by simp only [expr, negate]) (by simp only [named])
  | .cond (t := t) hc h, ok, _, E => by
    simp only [okE, Bool.and_eq_true] at ok
    obtain ⟨_, s, hc, _⟩ := expr_same W hN hc ok.1.1 E; cases s
    obtain ⟨v, s, h, _, hn⟩ := expr_same W hN h (by cases t; exact ok.2; exact ok.1.2) E
    refine ⟨v, s, by simp only [expr]; exact ev_cond hc (by cases t <;> exact h), fun b hb => ?_,
      by simp only [named]; exact ev_cond hc (by cases t <;> exact hn)⟩
    subst hb; cases s
    simp only [expr, negate]; exact ev_not (ev_cond hc (by cases t <;> exact h))
  | .isNull h, ok, _, E => by
    simp only [okE] at ok
    obtain ⟨_, s, h, _⟩ := expr_same W hN h ok E
    obtain ⟨h1, h2⟩ := ev_isNull s h
    exact ⟨_, .bool, by simp only [expr]; exact h1, fun b hb => by cases hb; simp only [expr, negate]; exact h2, by simp only [named, expr]; exact h1⟩
  | .eqs (t := t) (s := n) h, ok, _, E => by
    simp only [okE] at ok
    obtain ⟨_, s, h, _⟩ := expr_same W hN h ok E; cases s
    have h1 := ev_name (n := n) h
    refine ⟨_, .bool, by simp only [expr]; exact h1, fun b hb => ?_, by simp only [named, expr]; exact h1⟩
    cases hb; simp only [expr, negate]
    exact ev_op h ev_str (by simp only [binop, strictEq, Res.bind, enc_eq]; rfl) (by decide) (by decide)
  | .mem h hf, ok, _, E => by
    simp only [okE] at ok
    obtain ⟨_, s, h, _⟩ := expr_same W hN h ok E; cases s with | obj s =>
    obtain ⟨v, hv, s⟩ := s.lookup hf
    exact .plain s (by simp only [expr]; exact ev_mem h (gives_eq (by simp only [member, hv, Res.of]))) (by simp only [expr, negate]) (by simp only [named])
  | .idx (i := i) h hf, ok, _, E => by
    simp only [okE, Bool.and_eq_true] at ok
    obtain ⟨_, s, h, _⟩ := expr_same W hN h ok.1 E; cases s with | @arr _ ys s =>
    obtain ⟨v, hv, s⟩ := s.get hf
    have get : (element (.arr ys) (.num (i : Nat))).Gives v := by
      simp only [element, Int.toNat_natCast, hv, Int.natCast_nonneg, ite_true, Res.of]
      split
      · exact gives_ok
      · exact .inr rfl
    exact .plain s (by simp only [expr]; exact ev_idx h (ev_num ok.2) get) (by simp only [expr, negate]) (by simp only [named])
  | .arr hs, ok, _, E => by
    simp only [okE] at ok
    obtain ⟨vs, s, h⟩ := (exprs_same W hN hs ok E).1.all
    exact .lit (.arr s) (by simp only [expr]; exact ev_arr h) (by simp only [expr, negate]) (by simp only [named])
  | .obj (fs := fs) hs, ok, _, E => by
    simp only [okE, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨vs, s, h⟩ := (exprs_same W hN hs ok.2 E).1.fields
    refine .lit (.obj (SameF.zip s fs)) (by
      simp only [expr]
      have := h fs []
      rw [puts_new (zip_names.nodup ok.1) (fun _ _ => by simp), List.nil_append] at this
      exact ev_obj this) (by simp only [expr, negate]) (by simp only [named])
  | .spread (fs := fs) h hh hs, ok, _, E => by
    simp only [okE, Bool.and_eq_true] at ok
    obtain ⟨_, s0, h0, _⟩ := expr_same W hN h ok.1 E; cases s0 with | obj s0 =>
    obtain ⟨vs, s, h⟩ := (exprs_same W hN hs ok.2 E).1.fields
    refine .lit (.obj (puts_old s0 s hh)) (by simp only [expr]; exact ev_obj (evf_spread h0 (h fs _))) (by simp only [expr, negate]) (by simp only [named])
  | .prim (o := o) hs hw, ok, _, E => by
    simp only [okE, Bool.and_eq_true] at ok
    obtain ⟨ha, hl⟩ := exprs_same W hN hs ok.2 E
    obtain ⟨v, s, h, hn⟩ := op_same W.toRt (E.plain W) ok.1 ha hl hw
    exact ⟨v, s, by simp only [expr]; exact h, by simp only [expr]; exact hn, by simp only [named, expr]; exact h⟩
  | .call (f := f) hs hk, ok, _, E => by
    simp only [okE, Bool.and_eq_true, Names.look_eq, hN] at ok
    obtain ⟨vs, s, hv⟩ := (exprs_same W hN hs ok.2 E).1.all
    obtain ⟨v, s', hc⟩ := W.calls hk ok.1 s
    exact call_expr hN E.clean hv s' hc
  | .host (f := f) (r := r) hf hs hw hr, ok, _, E => by
    simp only [okE, Bool.and_eq_true] at ok
    obtain ⟨vs, s, hv⟩ := (exprs_same W hN hs ok.2 E).1.all
    obtain ⟨v, h, s'⟩ := W.hosts hw s
    obtain ⟨_, s'', hf, _⟩ := expr_same W hN hf ok.1.2 E; cases s''
    cases f with
    | var x =>
      have hx := id_value (by simpa only [expr] using hf)
      have call : Evals M _ (.call (.id x) (exprs C _)) v := ev_host (k := _) (by simp only [callee, hx]) hv h
      cases hc : hostCheck r with
      | none => exact .plain s' (by simp only [expr, hc]; exact call) (by simp only [expr, hc, negate]) (by simp only [named])
      | some c =>
        exact .plain s' (by simp only [expr, hc]; exact ev_rts W.toRt (E.plain W) (evs_cons call evs_nil) (host_same hc hr s'))
          (by simp only [expr, hc, negate]) (by simp only [named])
    | _ => simp at ok
theorem exprs_same (W : World N K M R) {C : Cx} (hN : C.names = N) {ρ es ws} : DEvs K ρ es ws → okEs C c es = true → ∀ {σ}, Sees R c ρ σ →
    Args M σ (exprs C es) ws ∧ es.length = (exprs C es).length
  | .nil, _, _, _ => ⟨by simp only [exprs]; exact .nil, by simp only [exprs, List.length_nil]⟩
  | .cons h hs, ok, _, E => by
    simp only [okEs, Bool.and_eq_true] at ok
    obtain ⟨v, s, h, _⟩ := expr_same W hN h ok.1 E
    obtain ⟨ha, hl⟩ := exprs_same W hN hs ok.2 E
    exact ⟨by simp only [exprs]; exact .cons s h ha, by simp only [exprs, List.length_cons, hl]⟩
end

/-! ## Functions -/

/-- What writes the expressions does what the general proof asks. -/
theorem proved_good (W : World N K M R) {C : Cx} (hN : C.names = N) (T) : Body.Good (tsSide R M) K (proved C T) := by
  intro c t e x ρ σ hs h w he
  unfold proved at h; split at h
  · rename_i ok; cases h
    have h := expr_same W hN he ok ⟨fun hy hu hx => hs.vars _ _ _ _ hy hu hx, hs.reserved⟩
    obtain ⟨v, s, h1, _, h2⟩ := h
    refine ⟨nofun, v, h1, ?_, s⟩
    unfold written1 value; dsimp only; split
    · split; exact ev_cast h1; exact h1
    · exact h2
  · cases h
omit [JHost] in
theorem start_ok : Body.Base (tsSide R M) (start R) where
  w := trivial
  free l x := by
    have : (start R).free l x ∉ l := by
      show (if Names.has l x then _ else x) ∉ l
      split
      · exact Tree.freeFrom_ok _ _ _ _
      · rename_i h; simpa [Names.has_eq] using h
    exact ⟨this, fun k h => this (k _ h)⟩
  keeps _ h := h
  vars := rfl
  plain := ⟨rfl, rfl, rfl⟩
omit [JHost] in
theorem loops : Body.Loops (tsSide R M) fun σ b P => ∃ v, P v ∧ TypeScript.Runs M σ [.loop b] (.ret v) where
  done h := by
    obtain ⟨e, h, q⟩ := h
    cases e with
    | ret v => obtain ⟨_, ⟨⟩, p⟩ := q; exact ⟨v, p, runs_loop h.runs .ret⟩
    | next | cont => obtain ⟨_, ⟨⟩, _⟩ := q
    | brk => exact q.elim
  again h := by
    obtain ⟨e, h, q⟩ := h
    cases e with
    | ret => obtain ⟨_, h | h, _⟩ := q <;> cases h
    | brk => exact q.elim
    | next => obtain ⟨_, h' | h', q⟩ := q <;> cases h'; obtain ⟨v, p, g⟩ := q _ Flow.Body.Left.pop; exact ⟨v, p, runs_loop h.runs (.next g)⟩
    | cont => obtain ⟨_, h' | h', q⟩ := q <;> cases h'; obtain ⟨v, p, g⟩ := q _ Flow.Body.Left.pop; exact ⟨v, p, runs_loop h.runs (.cont g)⟩
omit [JHost] in
theorem look_reverse {α} : ∀ {l : List (String × α)}, (l.map (·.1)).Nodup → ∀ y, l.lookup y = l.reverse.lookup y
  | [], _, _ => rfl
  | (x, a) :: l, h, y => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
    rw [List.reverse_cons, Tree.lookup_append, ← look_reverse h2 y]
    by_cases e : y = x
    · subst e; rw [Tree.look_cons_eq, Tree.look_none h1, Tree.look_cons_eq]; rfl
    · rw [Tree.look_cons_ne e, Tree.look_cons_ne e]; simp
omit [JHost] in
theorem sames : ∀ {ps : List String} {ws : List J} {vs : List Val}, ps.length = ws.length → SameAll ws vs → Body.Sames (tsSide R M) (ps.map fun _ => .nat) ws vs
  | [], [], _, _, .nil => .nil
  | _ :: _, _ :: _, _, h, .cons s hs => .cons s (sames (Nat.succ.inj h) hs)
/-- A function that `funcOf` writes gives what the function of the proved tree gives. (Its parameters' types don't matter to the proof.) -/
theorem func_ok (W : World N K M R) {T f fn g ws vs w} (h : funcOf ⟨N⟩ (proved ⟨N⟩ T) R (fn.params.map fun _ => .nat) f fn = some g) (hn : fn.params.Nodup) (hv : SameAll ws vs) (hr : DRuns K fn ws w) :
    g.args.length = vs.length ∧ ∃ v, Same w v ∧ Runs M (g.args.zip vs) g.body (.ret v) := by
  obtain ⟨⟨ps, b⟩, hb, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨h1, h2, _, h4⟩ := Body.fn_at loops (write_ok (proved_good W rfl T) .nat 100000) (fun _ => rfl) start_ok hb hn (sames hr.1 hv) hr
  have h4 := h4 (ps.zip vs) (look_reverse (by rw [List.map_fst_zip (by omega)]; exact h2))
  have hp : (ps.map fun p => (p, "")).map (·.1) = ps := by rw [List.map_map]; exact List.map_id _
  simp only [Fun.args, hp]
  refine ⟨h1, ?_⟩
  split at h4 <;> rename_i hl <;> simp only [hl, ite_true, Bool.false_eq_true, ite_false]
  · obtain ⟨v, p, h⟩ := h4; exact ⟨v, p, h⟩
  · obtain ⟨e, h, q⟩ := h4
    cases e with
    | ret v => obtain ⟨_, e | ⟨_, e⟩, p⟩ := q <;> cases e; exact ⟨v, p, h.runs⟩
    | next σ' => obtain ⟨_, e | ⟨_, e⟩, p⟩ := q <;> cases e; cases p
    | cont => obtain ⟨_, e | ⟨_, e⟩, _⟩ := q <;> cases e
    | brk => exact q.elim

/-! ## A module -/

/-- `M` is the module that is written of the program `P`; `R`: the names that no variable has. `N`: the functions that this
is said of, with their names there. They call no others. A function of another file, `g.m`, is one whose calls give there what
they give in the program. -/
structure Written (N : List (String × String)) (P : JProg) (M : Module) (R : List String) : Prop extends Rt M where
  plain : ∀ x ∈ "rt" :: globals, x ∈ R
  hosts : ∀ {k τ ws vs w}, JHost.host k τ ws = some w → SameAll ws vs → ∃ v, M.host k vs = some v ∧ Same w v
  fns : ∀ {f n fn}, N.lookup f = some n → P.lookup f = some fn → (∃ g g',
    n ∈ R ∧ path n = .id n ∧ fn.params.Nodup ∧ funcOf ⟨N⟩ (proved ⟨N⟩ fun _ => some "") R (fn.params.map fun _ => .nat) f fn = some g' ∧
    find M.own n = some g ∧ Fun.agrees g' g = true ∧ Fun.ok M g = true) ∨
    ∃ g m F, path n = .mem (.id g) m ∧ g ∈ R ∧ g ≠ "rt" ∧ find M.own g = none ∧ M.files.lookup g = some F ∧ F.exports.contains m = true ∧
      ∀ {d ws vs w}, Depth P d f ws w → SameAll ws vs → ∃ v, Same w v ∧ Calls { M with own := F.own, files := F.files } m vs v
/-- Calls that go `d` deep give in the module what they give in the program. -/
theorem calls_ok (W : Written N P M R) : ∀ d, World N (Depth P d) M R
  | 0 => ⟨W.toRt, W.plain, W.hosts, fun h => h.elim⟩
  | d + 1 => ⟨W.toRt, W.plain, W.hosts, fun {f ws vs w} h hn s => by
    obtain ⟨fn, hf, hr⟩ := id h
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hn
    rw [name_eq hn]
    rcases W.fns hn hf with ⟨g, g', hR, hp, hd, hw, hg, ha, hok⟩ | ⟨g, m, F, h1, h2, h3, h4, h5, h6, h7⟩
    · obtain ⟨hl, v, s', r⟩ := func_ok (calls_ok W d) hw hd s hr
      simp only [Fun.agrees, Bool.and_eq_true, decide_eq_true_eq] at ha
      have hp' : g'.args = g.args := ha.1.2
      exact ⟨v, s', .inl ⟨hp, hR, by rw [hg]; rfl, calls hg (hp' ▸ hl) hok (hp' ▸ r.agrees ha.2)⟩⟩
    · obtain ⟨v, s', h⟩ := h7 h s
      exact ⟨v, s', .inr ⟨g, m, F, h1, h2, h3, h4, h5, h6, h⟩⟩⟩

/-- A call of a function of the written module gives what the JavaScript tree gives. -/
theorem calls_same (W : Written N P M R) {f d ws vs w} (hn : (N.lookup f).isSome = true) (hp : path (Cx.name ⟨N⟩ f) = .id (Cx.name ⟨N⟩ f))
    (h : Depth P d f ws w) (s : SameAll ws vs) : ∃ v, Same w v ∧ Calls M (Cx.name ⟨N⟩ f) vs v := by
  obtain ⟨v, s, h⟩ := (calls_ok W d).calls h hn s
  rcases h with ⟨_, _, _, h⟩ | ⟨_, _, _, h, _⟩
  · exact ⟨v, s, h⟩
  · rw [hp] at h; cases h
/-- From Lean to TypeScript: what `f` gives in the core language, a call of it in the written module gives. -/
theorem core_to_ts [Oracle] {C : ToJS.Cfg} {Q : Prog} (hT : C.TypesOK) (hh : ToJS.HostOK C.D) (hJ : ToJS.toJS C Q = some P) (W : Written N P M R)
    {f n ps b ts r xs ws vs v} (hn : N.lookup f = some n) (hp : path n = .id n) (hf : Q.lookup f = some (ps, b)) (hS : C.sig f = some (ts, r)) (hr : RepL C.D ts xs ws)
    (s : SameAll ws vs) (hv : Ev Q (ps.zip xs) b v) : ∃ w u, Rep C.D r v w ∧ Same w u ∧ Calls M n vs u := by
  have := ToJS.jsOK
  obtain ⟨fn, w, a, b, c, d⟩ := ToJS.toJS_ok hT hh hJ hf hS hr hv
  obtain ⟨m, h⟩ := Deep.call a (Tree.runs_deep b c)
  obtain ⟨u, s, h⟩ := calls_same W (by rw [hn]; rfl) (by rw [name_eq hn]; exact hp) (h m (Nat.le_refl _)) s
  exact ⟨w, u, d, s, by rwa [name_eq hn] at h⟩

end Leanto.Backend.TypeScript
