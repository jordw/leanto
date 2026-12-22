import Leanto.Backend.TypeScript.TSTree
import Leanto.Backend.TypeScript.RuntimeProof
import Leanto.Verification.ToJSProof
import Leanto.Verification.JSOps
/-!
# The syntax tree means what the JavaScript tree means

`JEv` and `JSs` (Leanto/Verification/JS.lean) say what the JavaScript tree gives, and are proved to agree with Lean. The
tree that `expr` and `stmts` write gives the same in the model of TypeScript (Model.lean), with rt.ts's own code for the
operations. So far for numbers, booleans, variables, `if` and calls: `okE` and `okS` say which code that is.
-/
namespace Leanto.Backend.TypeScript
open Leanto.Core Leanto.Verification Correctness.Runtime
attribute [local instance] jsLang

/-- A value of the one model as the other has it. -/
inductive Same : J → Val → Prop where
  | big {i} : Same (.big i) (.big i)
  | num {n : Nat} : Same (.num n) (.num n)
  | bool {b} : Same (.bool b) (.bool b)
  | null : Same .null .null
  | undef : Same .undef .undef
inductive SameAll : List J → List Val → Prop where
  | nil : SameAll [] []
  | cons {w ws v vs} : Same w v → SameAll ws vs → SameAll (w :: ws) (v :: vs)
/-- The same variables, with the same values. -/
inductive SameEnv : JEnv → Env → Prop where
  | nil : SameEnv [] []
  | cons {x w v ρ ρ'} : Same w v → SameEnv ρ ρ' → SameEnv ((x, w) :: ρ) ((x, v) :: ρ')

theorem SameEnv.lookup {ρ ρ' x w} (h : SameEnv ρ ρ') (hx : ρ.lookup x = some w) : ∃ v, ρ'.lookup x = some v ∧ Same w v := by
  induction h with
  | nil => simp at hx
  | @cons y w' v ρ ρ' hs _ ih =>
    simp only [List.lookup] at hx ⊢
    split at hx
    · cases hx; exact ⟨v, rfl, hs⟩
    · exact ih hx
theorem SameEnv.none {ρ ρ'} {x : String} (h : SameEnv ρ ρ') (hx : ρ.lookup x = none) : ρ'.lookup x = none := by
  induction h with
  | nil => rfl
  | @cons y w' v ρ ρ' hs _ ih =>
    simp only [List.lookup] at hx ⊢
    split at hx
    · cases hx
    · exact ih hx

theorem SameEnv.length {ρ ρ'} (h : SameEnv ρ ρ') : ρ.length = ρ'.length := by induction h <;> simp_all
theorem SameEnv.drop {ρ ρ'} (h : SameEnv ρ ρ') (n : Nat) : SameEnv (ρ.drop n) (ρ'.drop n) := by
  induction h generalizing n with
  | nil => simpa using SameEnv.nil
  | cons s h ih => cases n with | zero => exact .cons s h | succ n => exact ih n
theorem SameEnv.pop {ρ ρ' σ σ'} (h : SameEnv ρ ρ') (h' : SameEnv σ σ') : SameEnv (Verification.pop ρ σ) (ρ'.pop σ') := by
  unfold Verification.pop Env.pop; rw [h.length, h'.length]; exact h'.drop _
theorem SameEnv.set {ρ ρ' w v} (x : String) (h : SameEnv ρ ρ') (s : Same w v) : SameEnv (JEnv.set ρ x w) (ρ'.set x v) := by
  induction h with
  | nil => exact .nil
  | cons s' h ih => unfold JEnv.set Env.set; split; exact .cons s h; exact .cons s' ih

/-- None of the variables has a name in `R`: `rt`, and those of the module's functions. -/
def Clean (R : List String) (ρ : Env) : Prop := ∀ p ∈ ρ, p.1 ∉ R
theorem Clean.none {R ρ x} (h : Clean R ρ) (hx : x ∈ R) : ρ.lookup x = none := by
  induction ρ with
  | nil => rfl
  | cons p ρ ih =>
    have : (x == p.1) = false := by simp only [beq_eq_false_iff_ne]; rintro rfl; exact h p (by simp) hx
    obtain ⟨y, v⟩ := p
    simp only [List.lookup, this]; exact ih fun q hq => h q (by simp [hq])
theorem Clean.cons {R ρ x v} (h : Clean R ρ) (hx : x ∉ R) : Clean R ((x, v) :: ρ) := by
  intro p hp; rcases List.mem_cons.1 hp with rfl | hp; exact hx; exact h p hp
theorem Clean.pop {R ρ σ} (h : Clean R σ) : Clean R (Env.pop ρ σ) := fun p hp => h p (List.mem_of_mem_drop hp)
theorem Clean.set {R ρ x v} (h : Clean R ρ) : Clean R (ρ.set x v) := by
  induction ρ with
  | nil => exact h
  | cons p ρ ih =>
    obtain ⟨y, w⟩ := p
    have hy : y ∉ R := h (y, w) (by simp)
    have h' : Clean R ρ := fun q hq => h q (by simp [hq])
    unfold Env.set; split
    · exact h'.cons hy
    · exact (ih h').cons hy

/-! ## Operations -/

theorem not_lt (a b : Int) : decide (b ≤ a) = !decide (a < b) := by rw [← decide_not]; simp [Int.not_lt]
theorem not_le (a b : Int) : decide (b < a) = !decide (a ≤ b) := by rw [← decide_not]; simp [Int.not_le]


/-- The operations proved so far. -/
def okOp : Op → Bool
  | .natAdd | .intAdd | .natMul | .intMul | .intSub | .natSub | .natDiv | .natMod | .intDiv | .intMod
  | .natLt | .intLt | .natLe | .intLe | .natEq | .intEq | .intToNat => true
  | _ => false

/-- A module that imports rt.ts. -/
structure Rt (M : Module) : Prop where
  rt : M.rt = rt

theorem ev_rt1 {M ρ f a v w} (hM : Rt M) (hr : ρ.lookup "rt" = none) (h : Evals M ρ a v) (hc : Calls rtModule f [v] w) :
    Evals M ρ (.call (.mem (.id "rt") f) [a]) w := ev_rt hr (evs_cons h evs_nil) (by rw [hM.rt]; exact hc)
theorem ev_rt2 {M ρ f a b v v' w} (hM : Rt M) (hr : ρ.lookup "rt" = none) (h : Evals M ρ a v) (h' : Evals M ρ b v') (hc : Calls rtModule f [v, v'] w) :
    Evals M ρ (.call (.mem (.id "rt") f) [a, b]) w := ev_rt hr (evs_cons h (evs_cons h' evs_nil)) (by rw [hM.rt]; exact hc)

/-- `es` are written as `xs`, and give `ws`. -/
inductive Args (M : Module) (ρ : Env) : List X → List J → Prop where
  | nil : Args M ρ [] []
  | cons {x w v xs ws} : Same w v → Evals M ρ x v → Args M ρ xs ws → Args M ρ (x :: xs) (w :: ws)

theorem Args.all {M ρ xs ws} (h : Args M ρ xs ws) : ∃ vs, SameAll ws vs ∧ EvalsAll M ρ xs vs := by
  induction h with
  | nil => exact ⟨[], .nil, evs_nil⟩
  | cons hs he _ ih => obtain ⟨vs, h1, h2⟩ := ih; exact ⟨_, .cons hs h1, evs_cons he h2⟩

/-- An operator gives the opposite of what its opposite gives. -/
macro "opposite" : tactic => `(tactic| first
  | (simp [binop, Cmp.run]; done) | (simp [binop, Cmp.run]; omega)
  | (simp only [binop, Cmp.run]; simp; rw [Bool.eq_iff_iff]; simp; done)
  | (simp only [binop, Cmp.run]; simp; rw [Bool.eq_iff_iff]; simp; omega))
/-- What takes two bigints. -/
def okOp2 : Op → Bool | .intToNat => false | o => okOp o
theorem two {o ws w} (ho : okOp2 o = true) (h : jop o ws = some w) : ∃ a b, ws = [.big a, .big b] := by
  cases o <;> simp only [okOp2, okOp, Bool.false_eq_true] at ho <;>
    (unfold jop at h; split at h <;> first | contradiction | exact ⟨_, _, rfl⟩)
theorem one {ws w} (h : jop .intToNat ws = some w) : ∃ a, ws = [.big a] := by
  unfold jop at h; split at h <;> first | contradiction | exact ⟨_, rfl⟩

theorem Args.two {M ρ xs a b} (h : Args M ρ xs [.big a, .big b]) :
    ∃ x y, xs = [x, y] ∧ Evals M ρ x (.big a) ∧ Evals M ρ y (.big b) := by
  cases h with | cons s h r => cases s; cases r with | cons s h' r => cases s; cases r; exact ⟨_, _, rfl, h, h'⟩
theorem Args.one {M ρ xs a} (h : Args M ρ xs [.big a]) : ∃ x, xs = [x] ∧ Evals M ρ x (.big a) := by
  cases h with | cons s h r => cases s; cases r; exact ⟨_, rfl, h⟩

/-- An operation, as it is written, gives what `jop` says; and so does its opposite. -/
theorem op_same {M ρ o xs ws w es} (hM : Rt M) (hr : ρ.lookup "rt" = none) (ho : okOp o = true) (ha : Args M ρ xs ws)
    (hl : es.length = xs.length) (hw : jop o ws = some w) :
    ∃ v, Same w v ∧ Evals M ρ (opX o xs) v ∧ ∀ b, w = .bool b → Evals M ρ (negate (.prim o es) (opX o xs)) (.bool !b) := by
  by_cases h2 : okOp2 o = true
  · obtain ⟨a, b, rfl⟩ := two h2 hw
    obtain ⟨x, y, rfl, hx, hy⟩ := ha.two
    match es, hl with
    | [e1, e2], _ =>
    cases o <;> simp only [okOp2, okOp, Bool.false_eq_true] at h2 <;>
      simp only [jop, Option.some.injEq] at hw <;> subst hw <;>
      first
        | exact ⟨_, .big, ev_rt2 hM hr hx hy (natSub_rt a b), nofun⟩
        | exact ⟨_, .big, ev_rt2 hM hr hx hy (natDiv_rt a b), nofun⟩
        | exact ⟨_, .big, ev_rt2 hM hr hx hy (natMod_rt a b), nofun⟩
        | exact ⟨_, .big, ev_rt2 hM hr hx hy (intDiv_rt a b), nofun⟩
        | exact ⟨_, .big, ev_rt2 hM hr hx hy (intMod_rt a b), nofun⟩
        | exact ⟨_, .big, ev_op hx hy (by simp [binop]) (by decide) (by decide), nofun⟩
        | refine ⟨_, .bool, ev_op hx hy (by simp [binop]) (by decide) (by decide), fun c hc => ?_⟩
          cases hc
          exact ev_op hx hy (by opposite) (by decide) (by decide)
  · have : o = .intToNat := by cases o <;> simp_all [okOp2, okOp]
    subst this
    obtain ⟨a, rfl⟩ := one hw
    obtain ⟨x, rfl, hx⟩ := ha.one
    simp only [jop, Option.some.injEq] at hw; subst hw
    exact ⟨_, .big, ev_rt1 hM hr hx (intToNat_rt a), nofun⟩

/-! ## Expressions and statements -/

mutual
/-- The expressions proved so far. -/
def okE (e : JE) : Bool :=
  match e with
  | .var _ | .bool _ | .null => true
  | .big i nat => !nat || decide (0 ≤ i)
  | .num n _ => safe n
  | .ncmp _ a b | .and a b | .or a b => okE a && okE b
  | .not a => okE a
  | .cond c a b => okE c && okE a && okE b
  | .prim o es => okOp o && okEs es
  | .call _ es => okEs es
  | _ => false
def okEs (es : List JE) : Bool :=
  match es with
  | [] => true
  | e :: es => okE e && okEs es
end
mutual
/-- The statements proved so far; they name no variable in `R`. -/
def okS (R : List String) (s : JS) : Bool :=
  match s with
  | .const x _ e => decide (x ∉ R) && okE e
  | .decl x _ => decide (x ∉ R)
  | .set _ e | .ret e => okE e
  | .ifS c a b => okE c && okSs R a && okSs R b
  | _ => false
def okSs (R : List String) (ss : List JS) : Bool :=
  match ss with
  | [] => true
  | s :: ss => okS R s && okSs R ss
end

/-- `M` is the module that is written of the program `P`, with the names `R`. -/
structure Written (P : JProg) (M : Module) (R : List String) : Prop extends Rt M where
  rtName : "rt" ∈ R
  fns : ∀ f fn, P.lookup f = some fn → f ∈ R ∧ path f = .id f ∧ fn.loop = false ∧ (∀ x ∈ fn.params, x ∉ R) ∧ okSs R fn.body = true ∧
    ∃ T Γ, find M.own f = some ⟨f, fn.params, stmts T Γ [] false fn.body⟩ ∧
      Func.ok M ⟨f, fn.params, stmts T Γ [] false fn.body⟩ = true

/-- An expression gives the same, however it is written. -/
def Expr1 (M : Module) (ρ : Env) (e : JE) (w : J) : Prop :=
  ∃ v, Same w v ∧ Evals M ρ (expr e) v ∧ (∀ b, w = .bool b → Evals M ρ (negate e (expr e)) (.bool !b)) ∧ Evals M ρ (named e) v
theorem Expr1.plain {M ρ e w v} (s : Same w v) (h : Evals M ρ (expr e) v) (hn : negate e (expr e) = .not (expr e))
    (hm : named e = expr e) : Expr1 M ρ e w :=
  ⟨v, s, h, fun b hb => by subst hb; cases s; rw [hn]; exact ev_not h, by rw [hm]; exact h⟩
theorem Expr1.value {M ρ e w} (h : Expr1 M ρ e w) (T t) : ∃ v, Same w v ∧ Evals M ρ (value T t e) v := by
  obtain ⟨v, s, h, _, hn⟩ := h
  refine ⟨v, s, ?_⟩
  unfold TypeScript.value; split
  · split; exact ev_as h; exact h
  · exact hn

inductive SameEnd (R : List String) : Out → End → Prop where
  | ret {w v} : Same w v → SameEnd R (.ret w) (.ret v)
  | next {ρ ρ'} : SameEnv ρ ρ' → Clean R ρ' → SameEnd R (.next ρ) (.next ρ')

theorem sameEnv_params {ps : List String} {ws vs} (h : SameAll ws vs) : SameEnv (ps.zip ws) (ps.zip vs) := by
  induction h generalizing ps with
  | nil => cases ps <;> exact .nil
  | cons s _ ih => cases ps with | nil => exact .nil | cons p ps => exact .cons s ih
theorem SameAll.length {ws vs} (h : SameAll ws vs) : ws.length = vs.length := by induction h <;> simp_all
theorem clean_params {R} {ps : List String} {vs : List Val} (h : ∀ x ∈ ps, x ∉ R) : Clean R (ps.zip vs) :=
  fun p hp => h p.1 (List.of_mem_zip hp).1
theorem stmtS_if {T Γ F last c a b} (h : okE c = true) : stmtS T Γ F last (.ifS c a b) =
    [.ifS (expr c) (stmts T Γ F false a) (orElse b (stmts T Γ F false b))] := by
  cases c <;> simp only [okE, Bool.false_eq_true] at h <;> simp only [stmtS]
theorem orElse_getD {T Γ F b} : (orElse b (stmts T Γ F false b)).getD [] = stmts T Γ F false b := by
  cases b <;> simp [orElse, stmts]
theorem okSs_if {R} {t : Bool} {a b} (ha : okSs R a = true) (hb : okSs R b = true) : okSs R (if t then a else b) = true := by
  cases t <;> assumption
theorem stmts_if {T Γ F t a b} : (if t = true then stmts T Γ F false a else (orElse b (stmts T Γ F false b)).getD []) =
    stmts T Γ F false (if t = true then a else b) := by
  cases t <;> simp [orElse_getD]

variable [JHost] {P : JProg} {M : Module} {R : List String}

mutual
theorem expr_same (W : Written P M R) {ρ e w} : JEv P ρ e w → okE e = true → ∀ {ρ'}, SameEnv ρ ρ' → Clean R ρ' → Expr1 M ρ' e w
  | .var hx, _, _, E, _ => by
    obtain ⟨v, hv, s⟩ := E.lookup hx
    exact .plain s (by simp only [expr]; exact ev_id hv) (by simp only [negate]) (by simp only [named])
  | .big (i := i) (nat := nat), ok, ρ', _, _ => by
    have hi : (if nat then Lang.nat i.toNat else Lang.int i : J) = .big i := by
      cases nat
      · rfl
      · simp only [okE, Bool.not_true, Bool.false_or, decide_eq_true_eq] at ok
        exact congrArg J.big (Int.toNat_of_nonneg ok)
    rw [hi]
    refine .plain .big ?_ (by simp only [expr]; split <;> simp only [negate]) (by simp only [named])
    simp only [expr]; split
    · have := ev_neg (M := M) (ρ := ρ') (ev_big (k := i.natAbs)); rwa [show -((i.natAbs : Nat) : Int) = i by omega] at this
    · have := ev_big (M := M) (ρ := ρ') (k := i.natAbs); rwa [show ((i.natAbs : Nat) : Int) = i by omega] at this
  | .num, ok, _, _, _ => .plain .num (by simp only [expr]; exact ev_num (by simpa only [okE] using ok)) (by simp only [expr, negate]) (by simp only [named])
  | .bool, _, _, _, _ => .plain .bool (by simp only [expr]; exact ev_bool) (by simp only [expr, negate]) (by simp only [named])
  | .null, _, _, _, _ => .plain .null (by simp only [expr]; exact ev_null) (by simp only [expr, negate]) (by simp only [named])
  | .ncmp (o := o) ha hb, ok, _, E, C => by
    simp only [okE, Bool.and_eq_true] at ok
    obtain ⟨_, s, ha, _⟩ := expr_same W ha ok.1 E C; cases s
    obtain ⟨_, s, hb, _⟩ := expr_same W hb ok.2 E C; cases s
    refine ⟨_, .bool, ?_, fun b h => ?_, ?_⟩
    · simp only [expr]; cases o <;> exact ev_op ha hb (by opposite) (by decide) (by decide)
    · cases h; simp only [expr]
      cases o <;> simp only [negate] <;> exact ev_op ha hb (by opposite) (by decide) (by decide)
    · simp only [named, expr]; cases o <;> exact ev_op ha hb (by opposite) (by decide) (by decide)
  | .not ha, ok, _, E, C => by
    simp only [okE] at ok
    obtain ⟨_, s, _, hn, _⟩ := expr_same W ha ok E C
    have := hn _ rfl
    exact ⟨_, .bool, by simp only [expr]; exact this, fun b h => by cases h; simp only [expr, negate]; exact ev_not this,
      by simp only [named, expr]; exact this⟩
  | .andF ha, ok, _, E, C => by
    simp only [okE, Bool.and_eq_true] at ok
    obtain ⟨_, s, ha, _⟩ := expr_same W ha ok.1 E C; cases s
    exact .plain .bool (by simp only [expr]; exact ev_andF ha) (by simp only [expr, negate]) (by simp only [named])
  | .andT ha hb, ok, _, E, C => by
    simp only [okE, Bool.and_eq_true] at ok
    obtain ⟨_, s, ha, _⟩ := expr_same W ha ok.1 E C; cases s
    obtain ⟨_, s, hb, _⟩ := expr_same W hb ok.2 E C
    exact .plain s (by simp only [expr]; exact ev_andT ha hb) (by simp only [expr, negate]) (by simp only [named])
  | .orT ha, ok, _, E, C => by
    simp only [okE, Bool.and_eq_true] at ok
    obtain ⟨_, s, ha, _⟩ := expr_same W ha ok.1 E C; cases s
    exact .plain .bool (by simp only [expr]; exact ev_orT ha) (by simp only [expr, negate]) (by simp only [named])
  | .orF ha hb, ok, _, E, C => by
    simp only [okE, Bool.and_eq_true] at ok
    obtain ⟨_, s, ha, _⟩ := expr_same W ha ok.1 E C; cases s
    obtain ⟨_, s, hb, _⟩ := expr_same W hb ok.2 E C
    exact .plain s (by simp only [expr]; exact ev_orF ha hb) (by simp only [expr, negate]) (by simp only [named])
  | .cond (t := t) hc h, ok, _, E, C => by
    simp only [okE, Bool.and_eq_true] at ok
    obtain ⟨_, s, hc, _⟩ := expr_same W hc ok.1.1 E C; cases s
    obtain ⟨v, s, h, _, hn⟩ := expr_same W h (by cases t; exact ok.2; exact ok.1.2) E C
    refine ⟨v, s, by simp only [expr]; exact ev_cond hc (by cases t <;> exact h), fun b hb => ?_,
      by simp only [named]; exact ev_cond hc (by cases t <;> exact hn)⟩
    subst hb; cases s
    simp only [expr, negate]; exact ev_not (ev_cond hc (by cases t <;> exact h))
  | .prim (o := o) hs hw, ok, _, E, C => by
    simp only [okE, Bool.and_eq_true] at ok
    obtain ⟨ha, hl⟩ := exprs_same W hs ok.2 E C
    obtain ⟨v, s, h, hn⟩ := op_same W.toRt (C.none W.rtName) ok.1 ha hl hw
    exact ⟨v, s, by simp only [expr]; exact h, by simp only [expr]; exact hn, by simp only [named, expr]; exact h⟩
  | .call hs hf hl _ hb, ok, _, E, C => by
    simp only [okE] at ok
    obtain ⟨hR, hp, _, hps, okb, T, Γ, hg, hok⟩ := W.fns _ _ hf
    obtain ⟨ha, _⟩ := exprs_same W hs ok E C
    obtain ⟨vs, s, hv⟩ := ha.all
    obtain ⟨_, e, hr⟩ := stmts_same W hb okb (sameEnv_params s) (clean_params hps) T Γ [] false
    cases e with | ret s' =>
    exact .plain s' (by simp only [expr, hp]; exact ev_own (C.none hR) hv (calls hg (by simp only [← s.length]; exact hl) hok hr))
      (by simp only [expr, negate]) (by simp only [named])
  | .callLoop _ hf _ hl _, _, _, _, _ => by have := (W.fns _ _ hf).2.2.1; rw [hl] at this; cases this
  | .str, ok, _, _, _ | .obj _, ok, _, _, _ | .arr _, ok, _, _, _ | .spread _ _, ok, _, _, _ | .mem _ _, ok, _, _, _
  | .idx _ _, ok, _, _, _ | .isNull _, ok, _, _, _ | .eqs _, ok, _, _, _ | .host _ _ _, ok, _, _, _ => by
    simp only [okE, Bool.false_eq_true] at ok
theorem exprs_same (W : Written P M R) {ρ es ws} : JEvs P ρ es ws → okEs es = true → ∀ {ρ'}, SameEnv ρ ρ' → Clean R ρ' →
    Args M ρ' (exprs es) ws ∧ es.length = (exprs es).length
  | .nil, _, _, _, _ => ⟨by simp only [exprs]; exact .nil, by simp only [exprs, List.length_nil]⟩
  | .cons h hs, ok, _, E, C => by
    simp only [okEs, Bool.and_eq_true] at ok
    obtain ⟨v, s, h, _⟩ := expr_same W h ok.1 E C
    obtain ⟨ha, hl⟩ := exprs_same W hs ok.2 E C
    exact ⟨by simp only [exprs]; exact .cons s h ha, by simp only [exprs, List.length_cons, hl]⟩
theorem stmts_same (W : Written P M R) {ρ ss o} : JSs P ρ ss o → okSs R ss = true → ∀ {ρ'}, SameEnv ρ ρ' → Clean R ρ' →
    ∀ T Γ F last, ∃ r, SameEnd R o r ∧ Runs M ρ' (stmts T Γ F last ss) r
  | .nil, _, _, E, C, _, _, _, _ => ⟨_, .next E C, by simp only [stmts]; exact runs_nil⟩
  | .const he hs, ok, _, E, C, T, Γ, F, last => by
    simp only [okSs, okS, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨v, s, hv⟩ := (expr_same W he ok.1.2 E C).value T _
    obtain ⟨r, e, hr⟩ := stmts_same W hs ok.2 (.cons s E) (C.cons ok.1.1) T _ _ last
    exact ⟨r, e, by simp only [stmts, stmtS, List.cons_append, List.nil_append]; exact runs_const hv hr⟩
  | .decl hs, ok, _, E, C, T, Γ, F, last => by
    simp only [okSs, okS, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨r, e, hr⟩ := stmts_same W hs ok.2 (.cons .undef E) (C.cons ok.1) T _ _ last
    exact ⟨r, e, by simp only [stmts, stmtS, List.cons_append, List.nil_append]; exact runs_decl hr⟩
  | .set he hs, ok, _, E, C, T, Γ, F, last => by
    simp only [okSs, okS, Bool.and_eq_true] at ok
    obtain ⟨v, s, hv⟩ := (expr_same W he ok.1 E C).value T _
    obtain ⟨r, e, hr⟩ := stmts_same W hs ok.2 (E.set _ s) C.set T _ _ last
    exact ⟨r, e, by simp only [stmts, stmtS, List.cons_append, List.nil_append]; exact runs_set hv hr⟩
  | .ret he, ok, _, E, C, T, Γ, F, last => by
    simp only [okSs, okS, Bool.and_eq_true] at ok
    obtain ⟨v, s, hv, _⟩ := expr_same W he ok.1 E C
    exact ⟨_, .ret s, by simp only [stmts, stmtS, List.cons_append]; exact runs_ret hv⟩
  | .cont, ok, _, _, _, _, _, _, _ => by simp only [okSs, okS, Bool.false_and, Bool.false_eq_true] at ok
  | .subRet (.ifS hc) hb, ok, _, E, C, T, Γ, F, last => by
    simp only [okSs, okS, Bool.and_eq_true] at ok
    obtain ⟨_, s, hc, _⟩ := expr_same W hc ok.1.1.1 E C; cases s
    obtain ⟨_, e, hr⟩ := stmts_same W hb (okSs_if ok.1.1.2 ok.1.2) E C T Γ F false
    cases e with | ret s =>
    exact ⟨_, .ret s, by
      simp only [stmts, stmtS_if ok.1.1.1, List.cons_append]; exact runs_if_ret hc (by rw [stmts_if]; exact hr)⟩
  | .subCont (.ifS _) hb, ok, _, E, C, T, Γ, F, _ => by
    simp only [okSs, okS, Bool.and_eq_true] at ok
    obtain ⟨_, e, _⟩ := stmts_same W hb (okSs_if ok.1.1.2 ok.1.2) E C T Γ F false
    cases e
  | .subNext (.ifS hc) hb hs, ok, _, E, C, T, Γ, F, last => by
    simp only [okSs, okS, Bool.and_eq_true] at ok
    obtain ⟨_, s, hc, _⟩ := expr_same W hc ok.1.1.1 E C; cases s
    obtain ⟨_, e, hr⟩ := stmts_same W hb (okSs_if ok.1.1.2 ok.1.2) E C T Γ F false
    cases e with | next E' C' =>
    obtain ⟨r, e, hr'⟩ := stmts_same W hs ok.2 (E.pop E') C'.pop T _ _ last
    exact ⟨r, e, by
      simp only [stmts, stmtS_if ok.1.1.1, List.cons_append, List.nil_append]
      exact runs_if_next hc (by rw [stmts_if]; exact hr) hr'⟩
  | .subRet .block _, ok, _, _, _, _, _, _, _ | .subRet (.switch _) _, ok, _, _, _, _, _, _, _
  | .subCont .block _, ok, _, _, _, _, _, _, _ | .subCont (.switch _) _, ok, _, _, _, _, _, _, _
  | .subNext .block _ _, ok, _, _, _, _, _, _, _ | .subNext (.switch _) _ _, ok, _, _, _, _, _, _, _ => by
    simp only [okSs, okS, Bool.false_and, Bool.false_eq_true] at ok
end

/-! ## A module -/

/-- That `p` is written in `M`, and is code that is proved so far. The parts of it are checked by evaluating them. -/
def WrittenFn (M : Module) (R : List String) (T : Ty → Option String) (p : String × JFn) : Prop :=
  p.1 ∈ R ∧ path p.1 = .id p.1 ∧ p.2.loop = false ∧ (∀ x ∈ p.2.params, x ∉ R) ∧ okSs R p.2.body = true ∧
    ∃ Γ, find M.own p.1 = some ⟨p.1, p.2.params, stmts T Γ [] false p.2.body⟩ ∧
      Func.ok M ⟨p.1, p.2.params, stmts T Γ [] false p.2.body⟩ = true

omit [JHost] in
theorem written_of {T} (h : M.rt = rt) (hr : "rt" ∈ R) (hP : ToJS.allOf (WrittenFn M R T) P) : Written P M R where
  rt := h
  rtName := hr
  fns f fn hf := by
    induction P with
    | nil => cases hf
    | cons p P ih =>
      obtain ⟨g, gn⟩ := p
      simp only [List.lookup] at hf
      split at hf
      · rename_i he
        cases hf; cases eq_of_beq he
        obtain ⟨a, b, c, d, e, Γ, g⟩ := hP.1
        exact ⟨a, b, c, d, e, T, Γ, g⟩
      · exact ih hP.2 hf

/-- A call of a function of the written module gives what the JavaScript tree gives. -/
theorem calls_same (W : Written P M R) {f fn ws vs w} (hf : P.lookup f = some fn) (hl : fn.params.length = ws.length)
    (h : ToJS.Runs P fn ws w) (s : SameAll ws vs) : ∃ v, Same w v ∧ Calls M f vs v := by
  obtain ⟨_, _, hp, hps, okb, T, Γ, hg, hok⟩ := W.fns _ _ hf
  simp only [ToJS.Runs, hp, Bool.false_eq_true, ite_false] at h
  obtain ⟨_, e, hr⟩ := stmts_same W h okb (sameEnv_params s) (clean_params hps) T Γ [] false
  cases e with | ret s' => exact ⟨_, s', calls hg (by simp only [← s.length]; exact hl) hok hr⟩

/-- From Lean to TypeScript: what `f` gives in the core language, a call of it in the written module gives. -/
theorem core_to_ts [Oracle] {C : ToJS.Cfg} {Q : Prog} (hh : ToJS.HostOK C.D) (hJ : ToJS.toJS C Q = some P) (W : Written P M R)
    {f ps b ts r xs ws vs v} (hf : Q.lookup f = some (ps, b)) (hS : C.S.lookup f = some (ts, r)) (hr : RepL C.D ts xs ws)
    (s : SameAll ws vs) (hv : Ev Q (ps.zip xs) b v) : ∃ w u, Rep C.D r v w ∧ Same w u ∧ Calls M f vs u := by
  have := ToJS.jsOK
  obtain ⟨fn, w, a, b, c, d⟩ := ToJS.toJS_ok hh hJ hf hS hr hv
  obtain ⟨u, s, h⟩ := calls_same W a b c s
  exact ⟨w, u, d, s, h⟩

end Leanto.Backend.TypeScript
