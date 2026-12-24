import Leanto.Backend.TypeScript.SwitchProof
import Leanto.Backend.TypeScript.HostProof
import Leanto.Backend.TypeScript.Agree
import Leanto.Verification.ToJSProof
import Leanto.Verification.JSOps
/-!
# The syntax tree means what the JavaScript tree means

`JEv` and `JSs` (Leanto/Verification/JS.lean) say what the JavaScript tree gives, and are proved to agree with Lean. The
tree that `expr` and `stmts` write gives the same in the model of TypeScript (Model.lean), with rt.ts's own code for the
operations. `okE` and `okS` say which code that is proved of: all of it, but for what the compiler doesn't
write (a name that is declared twice, say).
-/
namespace Leanto.Backend.TypeScript
open Leanto.Core Leanto.Verification Correctness.Runtime
attribute [local instance] jsLang

/-- None of the variables has a name in `R`: `rt`, the language's, and those of the module's functions. -/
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
theorem Clean.drop {R σ} (h : Clean R σ) (n) : Clean R (σ.drop n) := fun p hp => h p (List.mem_of_mem_drop hp)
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

/-! ## Which code -/

theorem has_not {R : List String} {x} : (!Names.has R x) = true ↔ x ∉ R := by
  rw [Names.has_eq]; simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]

mutual
def okE (C : Cx) (e : JE) : Bool :=
  match e with
  | .var _ | .bool _ | .null | .str _ => true
  | .big i nat => !nat || decide (0 ≤ i)
  | .num n _ => decide (n < 4294967296)
  | .ncmp _ a b | .and a b | .or a b => okE C a && okE C b
  | .not a | .mem a _ | .isNull a | .eqs a _ => okE C a
  | .idx a i => okE C a && safe i
  | .cond c a b => okE C c && okE C a && okE C b
  | .prim o es => okOp o && okEs C es
  | .call f es => (Names.look f C.names).isSome && okEs C es
  | .arr es => okEs C es
  | .obj fs es => decide fs.Nodup && okEs C es
  | .spread a _ es => okE C a && okEs C es
  | .host f _ es => (match f with | .var _ => true | _ => false) && okEs C es
def okEs (C : Cx) (es : List JE) : Bool :=
  match es with
  | [] => true
  | e :: es => okE C e && okEs C es
end
mutual
/-- (It names no variable in `R`.) -/
def okS (C : Cx) (R : List String) (s : JS) : Bool :=
  match s with
  | .const x _ e => !Names.has R x && okE C e
  | .decl x _ => !Names.has R x
  | .set _ e | .ret e => okE C e
  | .cont => true
  | .block b => okSs C R b
  | .ifS c a b => okE C c && okSs C R a && okSs C R b
  | .switch k cs d => okE C k && decide (cs.map (·.1)).Nodup && okCs C R cs && okSs C R d
def okSs (C : Cx) (R : List String) (ss : List JS) : Bool :=
  match ss with
  | [] => true
  | s :: ss => okS C R s && okSs C R ss
def okCs (C : Cx) (R : List String) (cs : List (String × List JS)) : Bool :=
  match cs with
  | [] => true
  | (_, b) :: cs => okSs C R b && okCs C R cs
end
theorem okCs_lookup {C R cs s b} (h : okCs C R cs = true) (hl : cs.lookup s = some b) : okSs C R b = true := by
  induction cs with
  | nil => cases hl
  | cons c cs ih =>
    obtain ⟨n, c⟩ := c
    simp only [okCs, Bool.and_eq_true] at h
    simp only [List.lookup] at hl; split at hl
    · cases hl; exact h.1
    · exact ih h.2 hl

/-- `M` is the module that is written of the program `P`; `R`: the names that no variable has. `N`: the functions that this
is said of, with their names there. They call no others. A function of another file, `g.m`, is one whose calls give there what
they give in the program. -/
structure Written [JHost] (N : List (String × String)) (P : JProg) (M : Module) (R : List String) : Prop extends Rt M where
  plain : ∀ x ∈ "rt" :: globals, x ∈ R
  hosts : ∀ {k τ ws vs w}, JHost.host k τ ws = some w → SameAll ws vs → ∃ v, M.host k vs = some v ∧ Same w v
  fns : ∀ {f n fn}, N.lookup f = some n → P.lookup f = some fn → (∃ g,
    n ∈ R ∧ path n = .id n ∧ (∀ x ∈ fn.params, x ∉ R) ∧ okSs ⟨N⟩ R fn.body = true ∧
    find M.own n = some g ∧ (funcOf ⟨N⟩ (fun _ => some "") [] f fn).agrees g = true ∧ Func.ok M g = true) ∨
    ∃ g m F, path n = .mem (.id g) m ∧ g ∈ R ∧ g ≠ "rt" ∧ find M.own g = none ∧ M.files.lookup g = some F ∧ F.exports.contains m = true ∧
      ∀ {ws vs w}, fn.params.length = ws.length → ToJS.Runs P fn ws w → SameAll ws vs →
        ∃ v, Same w v ∧ Calls { M with own := F.own, files := F.files } m vs v

variable {N : List (String × String)} {P : JProg} {M : Module} {R : List String} {C : Cx}
theorem Written.isPlain [JHost] (W : Written N P M R) {σ} (h : Clean R σ) : Plain σ := fun x hx => h.none (W.plain x hx)

/-! ## Fields -/

/-- The fields' expressions, and what they give. -/
theorem Args.fields {σ xs ws} (h : Args M σ xs ws) : ∃ vs, SameAll ws vs ∧
    ∀ (fs : List String) (acc : List (String × Val)), EvalsF M σ acc (fs.zipWith (fun f x => (some f, x)) xs) ((fs.zip vs).foldl (fun a p => put a p.1 p.2) acc) := by
  induction h with
  | nil => exact ⟨[], .nil, fun fs acc => by simp only [List.zipWith_nil_right, List.zip_nil_right, List.foldl_nil]; exact evf_nil⟩
  | cons s h _ ih =>
    obtain ⟨vs, h1, h2⟩ := ih
    exact ⟨_, .cons s h1, fun fs acc => match fs with
      | [] => by simp only [List.zipWith_nil_left, List.zip_nil_left, List.foldl_nil]; exact evf_nil
      | f :: fs => by simp only [List.zipWith_cons_cons, List.zip_cons_cons, List.foldl_cons]; exact evf_field h (h2 fs _)⟩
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

/-- An expression gives the same, however it is written. -/
def Expr1 (C : Cx) (M : Module) (ρ : Env) (e : JE) (w : J) : Prop :=
  ∃ v, Same w v ∧ Evals M ρ (expr C e) v ∧ (∀ b, w = .bool b → Evals M ρ (negate e (expr C e)) (.bool !b)) ∧ Evals M ρ (named C e) v
theorem Expr1.plain {ρ e w v} (s : Same w v) (h : Evals M ρ (expr C e) v) (hn : negate e (expr C e) = .not (expr C e))
    (hm : named C e = expr C e) : Expr1 C M ρ e w :=
  ⟨v, s, h, fun b hb => by subst hb; cases s; rw [hn]; exact ev_not h, by rw [hm]; exact h⟩
theorem Expr1.lit {ρ e w v} (s : Same w v) (h : Evals M ρ (expr C e) v) (hn : negate e (expr C e) = .not (expr C e))
    (hm : named C e = if needsConst e then .as (expr C e) "const" else expr C e) : Expr1 C M ρ e w :=
  ⟨v, s, h, fun b hb => by subst hb; cases s; rw [hn]; exact ev_not h, by rw [hm]; split; exact ev_as h; exact h⟩
theorem Expr1.value {ρ e w} (h : Expr1 C M ρ e w) (T t) : ∃ v, Same w v ∧ Evals M ρ (value C T t e) v := by
  obtain ⟨v, s, h, _, hn⟩ := h
  refine ⟨v, s, ?_⟩
  unfold TypeScript.value; split
  · split; exact ev_as h; exact h
  · exact hn
theorem ev_isNull {ρ e w v} (s : Same w v) (h : Evals M ρ e v) : Evals M ρ (.bin "===" e .null) (.bool w.isNull) ∧ Evals M ρ (.bin "!==" e .null) (.bool !w.isNull) :=
  ⟨ev_op h ev_null (by cases s <;> rfl) (by decide) (by decide), ev_op h ev_null (by cases s <;> rfl) (by decide) (by decide)⟩

/-! ## How statements end -/

/-- `last`: at the end of a loop's body, a `continue` isn't written. (What a `continue` leaves may have more variables, which
the loop drops.) -/
inductive SameEnd (R : List String) (last : Bool) : Out → End → Prop where
  | ret {w v} : Same w v → SameEnd R last (.ret w) (.ret v)
  | next {ρ σ} : SameF ρ σ → Clean R σ → SameEnd R last (.next ρ) (.next σ)
  | cont {ρ σ pre} : SameF ρ σ → Clean R σ → SameEnd R last (.cont ρ) (.cont (pre ++ σ))
  | goes {ρ σ} : last = true → SameF ρ σ → Clean R σ → SameEnd R last (.cont ρ) (.next σ)
def _root_.Leanto.Verification.Out.pop (ρ : JEnv) : Out → Out
  | .ret w => .ret w | .next ρ' => .next (Verification.pop ρ ρ') | .cont ρ' => .cont (Verification.pop ρ ρ')
theorem SameEnd.brk {R o e last} (h : SameEnd R last o e) : e.isBrk = false := by cases h <;> rfl
theorem same_pop {ρ ρ1 : JEnv} {σ σ1 : Env} (h : SameF ρ σ) (h' : SameF ρ1 σ1) : SameF (Verification.pop ρ ρ1) (σ.pop σ1) := by
  unfold Verification.pop Env.pop; rw [h.length, h'.length]; exact h'.drop _
theorem pop_pre {σ σ1 pre : Env} (h : σ.length ≤ σ1.length) : σ.pop (pre ++ σ1) = σ.pop σ1 := by
  unfold Env.pop
  rw [List.drop_append, List.drop_of_length_le (by simp; omega), List.nil_append]; congr 1; simp; omega
theorem SameEnd.pop {ρ σ o e} (h : SameEnd R false o e) (E : SameF ρ σ) (hl : ∀ {ρ'}, o.env? = some ρ' → ρ.length ≤ ρ'.length) :
    SameEnd R false (o.pop ρ) (e.pop σ) := by
  cases h with
  | ret s => exact .ret s
  | next s c => exact .next (same_pop E s) (c.drop _)
  | cont s c =>
    have := hl rfl
    simp only [Out.pop, End.pop]
    rw [pop_pre (by rw [← E.length, ← s.length]; exact this)]
    exact .cont (pre := []) (same_pop E s) (c.drop _)
  | goes h' _ _ => cases h'
theorem SameEnd.among {ρ σ o e} (h : SameEnd R false o e) (E : SameF ρ σ) (hl : ∀ {ρ'}, o = .next ρ' → ρ.length = ρ'.length) :
    SameEnd R false (o.pop ρ) e := by
  cases h with
  | ret s => exact .ret s
  | next s c => simp only [Out.pop]; rw [pop_same (hl rfl)]; exact .next s c
  | @cont ρ1 σ1 pre s c =>
    have : pre ++ σ1 = (pre ++ σ1.take (σ1.length - σ.length)) ++ Env.pop σ σ1 := by simp only [Env.pop, List.append_assoc, List.take_append_drop]
    rw [this]; exact .cont (same_pop E s) (c.drop _)
  | goes h' _ _ => cases h'

theorem orElse_getD {T Γ F b} : (orElse b (stmts C T Γ F false b)).getD [] = stmts C T Γ F false b := by
  cases b <;> simp [orElse, stmts]
theorem stmtS_ifS {T Γ F last c a b} : (∃ k n, c = .eqs k n) ∨ stmtS C T Γ F last (.ifS c a b) =
    [.ifS (expr C c) (stmts C T Γ F false a) (orElse b (stmts C T Γ F false b))] := by
  cases c <;> first | exact .inl ⟨_, _, rfl⟩ | exact .inr (by simp only [stmtS])

theorem same_params {ps : List String} {ws vs} (h : SameAll ws vs) : SameF (ps.zip ws) (ps.zip vs) := SameF.zip h ps
theorem clean_params {ps : List String} {vs : List Val} (h : ∀ x ∈ ps, x ∉ R) : Clean R (ps.zip vs) :=
  fun p hp => h p.1 (List.of_mem_zip hp).1
theorem holds_nil {ρ} : Holds [] ρ := nofun

variable [JHost]

/-- The statements `b` that `s` chooses, and that what it tests gives the same as it is written. -/
inductive SelX (C : Cx) (P : JProg) (M : Module) (ρ : JEnv) (σ : Env) : JS → List JS → Prop where
  | block {b} : SelX C P M ρ σ (.block b) b
  | ifS {c a b t} : JEv P ρ c (.bool t) → Evals M σ (expr C c) (.bool t) → SelX C P M ρ σ (.ifS c a b) (if t then a else b)
  | switch {k cs d} {s : String} : JEv P ρ k (.str s) → Evals M σ (expr C k) (.str (TSString.enc s.toList)) →
      SelX C P M ρ σ (.switch k cs d) ((cs.lookup s).getD d)

theorem okS_sel {ρ σ s b} (h : SelX C P M ρ σ s b) (ok : okS C R s = true) : okSs C R b = true := by
  cases h with
  | block => simpa only [okS] using ok
  | @ifS _ _ _ t => simp only [okS, Bool.and_eq_true] at ok; cases t; exact ok.2; exact ok.1.2
  | @switch _ cs d s =>
    simp only [okS, Bool.and_eq_true] at ok
    cases hl : cs.lookup s with
    | none => exact ok.2
    | some b => exact okCs_lookup ok.1.2 hl

/-- A compound statement ends as the statements that it chooses do. -/
theorem sub_does {ρ σ s b o T Γ F last} (sel : SelX C P M ρ σ s b) (ok : okS C R s = true) (hb : JSs P ρ b o) (E : SameF ρ σ) (H : Holds F ρ)
    (IH : ∀ Γ F, Holds F ρ → ∃ e, SameEnd R false o e ∧ Does M σ (stmts C T Γ F false b) e) :
    ∃ e, SameEnd R false (o.pop ρ) e ∧ Does M σ (stmtS C T Γ F last s) e := by
  have popped : ∀ {e}, SameEnd R false o e → SameEnd R false (o.pop ρ) (e.pop σ) := fun h => h.pop E fun h => (frame hb h).le
  have braces : ∀ {ss e}, (ss.any S.names = false → nameless b = true) → SameEnd R false o e → Does M σ ss e →
      ∃ e, SameEnd R false (o.pop ρ) e ∧ Does M σ (inBraces ss) e := by
    intro ss e hn s h
    unfold inBraces; split
    · exact ⟨_, popped s, h.block⟩
    · rename_i hs; exact ⟨e, s.among E fun ho => nameless_ok hb (hn (by simpa using hs)) ho, h⟩
  cases sel with
  | block =>
    obtain ⟨e, s, h⟩ := IH Γ F H
    simp only [stmtS]; exact braces nameless_stmts s h
  | @ifS c a b t hc hx =>
    rcases stmtS_ifS (C := C) (T := T) (Γ := Γ) (F := F) (last := last) (c := c) (a := a) (b := b) with ⟨k, n, rfl⟩ | hw
    · obtain ⟨s, hk, ht⟩ : ∃ s, JEv P ρ k (.str s) ∧ t = decide (s = n) := by cases hc; exact ⟨_, by assumption, rfl⟩
      simp only [stmtS]
      split
      · rename_i h
        have := told_ok H (fun _ => dig_ok hk) h; rw [← ht] at this; subst this
        obtain ⟨e, s, h⟩ := IH Γ F H; exact braces nameless_stmts s h
      · rename_i h
        have := told_ok H (fun _ => dig_ok hk) h; rw [← ht] at this; subst this
        obtain ⟨e, s, h⟩ := IH Γ F H; exact braces nameless_stmts s h
      · obtain ⟨e, s, h⟩ := IH Γ (know (keyOf k) n t F) (H.know (fun _ => dig_ok hk) ht.symm)
        refine ⟨_, popped s, Does.ifS hx (b := stmts C T Γ (know (keyOf k) n false F) false b) ?_ orElse_getD⟩
        cases t <;> exact h
    · rw [hw]
      obtain ⟨e, s, h⟩ := IH Γ F H
      exact ⟨_, popped s, Does.ifS hx (b := stmts C T Γ F false b) (by cases t <;> exact h) orElse_getD⟩
  | @switch k cs d s hk hx =>
    simp only [okS, Bool.and_eq_true, decide_eq_true_eq] at ok
    simp only [stmtS]
    have hd := cases_names (C := C) (T := T) (Γ := Γ) (F := F) (key := keyOf k) (cs := cs) |>.nodup ok.1.1.2
    have go : ∀ {body out e}, ((casesS C T Γ F (keyOf k) cs).lookup s).getD (stmts C T Γ (cs.foldr (fun c => know (keyOf k) c.1 false) F) false d, leaves d) = (body, out) →
        SameEnd R false o e → Does M σ body e → (out = true → leaves ((cs.lookup s).getD d) = true) →
        (body.any S.names = false → nameless ((cs.lookup s).getD d) = true) →
        ∃ e, SameEnd R false (o.pop ρ) e ∧ Does M σ (switchS (expr C k) (casesS C T Γ F (keyOf k) cs)
          (stmts C T Γ (cs.foldr (fun c => know (keyOf k) c.1 false) F) false d) (leaves d)) e := by
      intro body out e he s h hl hn
      refine switch_does (G := SameEnd R false (o.pop ρ)) hx hd he h (popped s) (fun h => ?_) (fun ho => ?_) s.brk
      · refine s.among E fun ho => ?_
        rcases h with h | h
        · exact absurd ho (leaves_ok hb (hl h))
        · exact nameless_ok hb (hn h) ho
      · cases s with
        | next => exact absurd rfl (leaves_ok hb (hl ho))
        | goes h' _ _ => cases h'
        | ret | cont => rfl
    cases hl : cs.lookup s with
    | none =>
      rw [hl] at IH go
      obtain ⟨e, s, h⟩ := IH Γ _ (H.others (fun _ => dig_ok hk) hl)
      exact go (by rw [cases_none hl]; rfl) s h id nameless_stmts
    | some b =>
      rw [hl] at IH go
      have ht : told F (keyOf k) s ≠ some false := fun h => by
        have := told_ok H (fun _ => dig_ok hk) h; simp at this
      obtain ⟨e, s, h⟩ := IH Γ _ (H.know (fun _ => dig_ok hk) (decide_eq_true rfl))
      exact go (by rw [cases_some hl ht]; rfl) s h id nameless_stmts

/-! ## Runs -/

omit [JHost] in
theorem name_eq {f n} (h : N.lookup f = some n) : Cx.name ⟨N⟩ f = n := by simp only [Cx.name, Names.look_eq, h, Option.getD_some]
/-- A call of what is named `n` gives `v`: of the module's function, or of another file's. -/
def Reaches (M : Module) (R : List String) (n : String) (vs : List Val) (v : Val) : Prop :=
  (path n = .id n ∧ n ∈ R ∧ (find M.own n).isSome = true ∧ Calls M n vs v) ∨
  ∃ g m F, path n = .mem (.id g) m ∧ g ∈ R ∧ g ≠ "rt" ∧ find M.own g = none ∧ M.files.lookup g = some F ∧ F.exports.contains m = true ∧
    Calls { M with own := F.own, files := F.files } m vs v
/-- A call of a function that is written, from what its body does. -/
theorem call_same (W : Written N P M R) {f fn ws vs w} (hn : (N.lookup f).isSome = true) (hf : P.lookup f = some fn) (hl : fn.params.length = ws.length)
    (hr : ToJS.Runs P fn ws w) (s : SameAll ws vs)
    (hb : ∀ T Γ, okSs ⟨N⟩ R fn.body = true → Clean R (fn.params.zip vs) →
      ∃ v, Same w v ∧ Runs M (fn.params.zip vs) (funcOf ⟨N⟩ T Γ f fn).body (.ret v)) :
    ∃ v, Same w v ∧ Reaches M R (Cx.name ⟨N⟩ f) vs v := by
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hn
  rw [name_eq hn]
  rcases W.fns hn hf with ⟨g, hR, hp, hps, ok, hg, ha, hok⟩ | ⟨g, m, F, h1, h2, h3, h4, h5, h6, h7⟩
  · obtain ⟨v, s', h⟩ := hb _ _ ok (clean_params hps)
    simp only [Func.agrees, Bool.and_eq_true, decide_eq_true_eq] at ha
    have hp' : fn.params = g.params := ha.1.2
    exact ⟨v, s', .inl ⟨hp, hR, by rw [hg]; rfl, calls hg (by rw [← s.length, ← hp']; exact hl) hok (hp' ▸ h.agrees ha.2)⟩⟩
  · obtain ⟨v, s', h⟩ := h7 hl hr s
    exact ⟨v, s', .inr ⟨g, m, F, h1, h2, h3, h4, h5, h6, h⟩⟩

omit [JHost] in
theorem call_expr {C : Cx} (hN : C.names = N) {f es σ vs w v} (K : Clean R σ) (hv : EvalsAll M σ (exprs C es) vs)
    (s : Same w v) (hc : Reaches M R (Cx.name ⟨N⟩ f) vs v) : Expr1 C M σ (.call f es) w := by
  have e : Cx.name ⟨N⟩ f = C.name f := by unfold Cx.name; rw [hN]
  rw [e] at hc
  rcases hc with ⟨hp, hR, hg, hc⟩ | ⟨g, m, F, hp, hR, hrt, hg, hF, he, hc⟩
  · exact .plain s (by
      simp only [expr, hp]
      exact ev_own (by simp only [callee, K.none hR, hg, ite_true]) hv hc) (by simp only [expr, negate, hp]) (by simp only [named])
  · exact .plain s (by
      simp only [expr, hp]
      exact ev_other (by simp only [callee, K.none hR, hrt, hg, hF, Option.isSome_none, Bool.false_eq_true, ite_false]) hv he hc)
      (by simp only [expr, negate, hp]) (by simp only [named])

mutual
theorem expr_same (W : Written N P M R) {C : Cx} (hN : C.names = N) {ρ e w} : JEv P ρ e w → okE C e = true → ∀ {σ}, SameF ρ σ → Clean R σ → Expr1 C M σ e w
  | .var hx, _, _, E, _ => by
    obtain ⟨v, hv, s⟩ := E.lookup hx
    exact .plain s (by simp only [expr]; exact ev_id hv) (by simp only [negate]) (by simp only [named])
  | .big (i := i) (nat := nat), ok, σ, _, _ => by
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
  | .num, ok, _, _, _ => by
    simp only [okE, decide_eq_true_eq] at ok
    exact .plain (.num ok) (by simp only [expr]; exact ev_num (by safely)) (by simp only [expr, negate]) (by simp only [named])
  | .str, _, _, _, _ => .plain .str (by simp only [expr]; exact ev_str) (by simp only [expr, negate]) (by simp only [named])
  | .bool, _, _, _, _ => .plain .bool (by simp only [expr]; exact ev_bool) (by simp only [expr, negate]) (by simp only [named])
  | .null, _, _, _, _ => .plain .null (by simp only [expr]; exact ev_null) (by simp only [expr, negate]) (by simp only [named])
  | .ncmp (o := o) ha hb, ok, _, E, K => by
    simp only [okE, Bool.and_eq_true] at ok
    obtain ⟨_, s, ha, _⟩ := expr_same W hN ha ok.1 E K; cases s
    obtain ⟨_, s, hb, _⟩ := expr_same W hN hb ok.2 E K; cases s
    refine ⟨_, .bool, ?_, fun b h => ?_, ?_⟩
    · simp only [expr]; cases o <;> exact ev_op ha hb (by opposite) (by decide) (by decide)
    · cases h; simp only [expr]
      cases o <;> simp only [negate] <;> exact ev_op ha hb (by opposite) (by decide) (by decide)
    · simp only [named, expr]; cases o <;> exact ev_op ha hb (by opposite) (by decide) (by decide)
  | .not ha, ok, _, E, K => by
    simp only [okE] at ok
    obtain ⟨_, s, _, hn, _⟩ := expr_same W hN ha ok E K
    have := hn _ rfl
    exact ⟨_, .bool, by simp only [expr]; exact this, fun b h => by cases h; simp only [expr, negate]; exact ev_not this,
      by simp only [named, expr]; exact this⟩
  | .andF ha, ok, _, E, K => by
    simp only [okE, Bool.and_eq_true] at ok
    obtain ⟨_, s, ha, _⟩ := expr_same W hN ha ok.1 E K; cases s
    exact .plain .bool (by simp only [expr]; exact ev_andF ha) (by simp only [expr, negate]) (by simp only [named])
  | .andT ha hb, ok, _, E, K => by
    simp only [okE, Bool.and_eq_true] at ok
    obtain ⟨_, s, ha, _⟩ := expr_same W hN ha ok.1 E K; cases s
    obtain ⟨_, s, hb, _⟩ := expr_same W hN hb ok.2 E K
    exact .plain s (by simp only [expr]; exact ev_andT ha hb) (by simp only [expr, negate]) (by simp only [named])
  | .orT ha, ok, _, E, K => by
    simp only [okE, Bool.and_eq_true] at ok
    obtain ⟨_, s, ha, _⟩ := expr_same W hN ha ok.1 E K; cases s
    exact .plain .bool (by simp only [expr]; exact ev_orT ha) (by simp only [expr, negate]) (by simp only [named])
  | .orF ha hb, ok, _, E, K => by
    simp only [okE, Bool.and_eq_true] at ok
    obtain ⟨_, s, ha, _⟩ := expr_same W hN ha ok.1 E K; cases s
    obtain ⟨_, s, hb, _⟩ := expr_same W hN hb ok.2 E K
    exact .plain s (by simp only [expr]; exact ev_orF ha hb) (by simp only [expr, negate]) (by simp only [named])
  | .cond (t := t) hc h, ok, _, E, K => by
    simp only [okE, Bool.and_eq_true] at ok
    obtain ⟨_, s, hc, _⟩ := expr_same W hN hc ok.1.1 E K; cases s
    obtain ⟨v, s, h, _, hn⟩ := expr_same W hN h (by cases t; exact ok.2; exact ok.1.2) E K
    refine ⟨v, s, by simp only [expr]; exact ev_cond hc (by cases t <;> exact h), fun b hb => ?_,
      by simp only [named]; exact ev_cond hc (by cases t <;> exact hn)⟩
    subst hb; cases s
    simp only [expr, negate]; exact ev_not (ev_cond hc (by cases t <;> exact h))
  | .isNull h, ok, _, E, K => by
    simp only [okE] at ok
    obtain ⟨_, s, h, _⟩ := expr_same W hN h ok E K
    obtain ⟨h1, h2⟩ := ev_isNull s h
    exact ⟨_, .bool, by simp only [expr]; exact h1, fun b hb => by cases hb; simp only [expr, negate]; exact h2, by simp only [named, expr]; exact h1⟩
  | .eqs (t := t) (s := n) h, ok, _, E, K => by
    simp only [okE] at ok
    obtain ⟨_, s, h, _⟩ := expr_same W hN h ok E K; cases s
    have h1 := ev_name (n := n) h
    refine ⟨_, .bool, by simp only [expr]; exact h1, fun b hb => ?_, by simp only [named, expr]; exact h1⟩
    cases hb; simp only [expr, negate]
    exact ev_op h ev_str (by simp only [binop, strictEq, Res.bind, enc_eq]; rfl) (by decide) (by decide)
  | .mem h hf, ok, _, E, K => by
    simp only [okE] at ok
    obtain ⟨_, s, h, _⟩ := expr_same W hN h ok E K; cases s with | obj s =>
    obtain ⟨v, hv, s⟩ := s.lookup hf
    exact .plain s (by simp only [expr]; exact ev_mem h (gives_eq (by simp only [member, hv, Res.of]))) (by simp only [expr, negate]) (by simp only [named])
  | .idx (i := i) h hf, ok, _, E, K => by
    simp only [okE, Bool.and_eq_true] at ok
    obtain ⟨_, s, h, _⟩ := expr_same W hN h ok.1 E K; cases s with | @arr _ ys s =>
    obtain ⟨v, hv, s⟩ := s.get hf
    have get : (element (.arr ys) (.num (i : Nat))).Gives v := by
      simp only [element, Int.toNat_natCast, hv, Int.natCast_nonneg, ite_true, Res.of]
      split
      · exact gives_ok
      · exact .inr rfl
    exact .plain s (by simp only [expr]; exact ev_idx h (ev_num ok.2) get) (by simp only [expr, negate]) (by simp only [named])
  | .arr hs, ok, _, E, K => by
    simp only [okE] at ok
    obtain ⟨vs, s, h⟩ := (exprs_same W hN hs ok E K).1.all
    exact .lit (.arr s) (by simp only [expr]; exact ev_arr h) (by simp only [expr, negate]) (by simp only [named])
  | .obj (fs := fs) hs, ok, _, E, K => by
    simp only [okE, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨vs, s, h⟩ := (exprs_same W hN hs ok.2 E K).1.fields
    refine .lit (.obj (SameF.zip s fs)) (by
      simp only [expr]
      have := h fs []
      rw [puts_new (zip_names.nodup ok.1) (fun _ _ => by simp), List.nil_append] at this
      exact ev_obj this) (by simp only [expr, negate]) (by simp only [named])
  | .spread (fs := fs) h hh hs, ok, _, E, K => by
    simp only [okE, Bool.and_eq_true] at ok
    obtain ⟨_, s0, h0, _⟩ := expr_same W hN h ok.1 E K; cases s0 with | obj s0 =>
    obtain ⟨vs, s, h⟩ := (exprs_same W hN hs ok.2 E K).1.fields
    refine .lit (.obj (puts_old s0 s hh)) (by simp only [expr]; exact ev_obj (evf_spread h0 (h fs _))) (by simp only [expr, negate]) (by simp only [named])
  | .prim (o := o) hs hw, ok, _, E, K => by
    simp only [okE, Bool.and_eq_true] at ok
    obtain ⟨ha, hl⟩ := exprs_same W hN hs ok.2 E K
    obtain ⟨v, s, h, hn⟩ := op_same W.toRt (W.isPlain K) ok.1 ha hl hw
    exact ⟨v, s, by simp only [expr]; exact h, by simp only [expr]; exact hn, by simp only [named, expr]; exact h⟩
  | .call (f := f) hs hf hl hp hb, ok, _, E, K => by
    simp only [okE, Bool.and_eq_true, Names.look_eq, hN] at ok
    obtain ⟨vs, s, hv⟩ := (exprs_same W hN hs ok.2 E K).1.all
    obtain ⟨v, s', hc⟩ := call_same W ok.1 hf hl (by unfold ToJS.Runs; simp only [hp, Bool.false_eq_true, ite_false]; exact hb) s fun T Γ okb K' => by
      obtain ⟨_, e, hr⟩ := stmts_same W (C := ⟨N⟩) rfl hb okb (same_params s) K' T Γ [] false holds_nil
      cases e with | ret s' => exact ⟨_, s', by simpa only [funcOf, hp, Bool.false_eq_true, ite_false] using hr.runs⟩
    exact call_expr hN K hv s' hc
  | .callLoop (f := f) hs hf hl hp hb, ok, _, E, K => by
    simp only [okE, Bool.and_eq_true, Names.look_eq, hN] at ok
    obtain ⟨vs, s, hv⟩ := (exprs_same W hN hs ok.2 E K).1.all
    obtain ⟨v, s', hc⟩ := call_same W ok.1 hf hl (by unfold ToJS.Runs; simp only [hp, ite_true]; exact hb) s fun T Γ okb K' => by
      obtain ⟨v, s', h⟩ := loop_same W (C := ⟨N⟩) rfl hb okb (same_params s) K' T Γ
      exact ⟨v, s', by simpa only [funcOf, hp, ite_true] using h⟩
    exact call_expr hN K hv s' hc
  | .host (f := f) (r := r) hf hs hw hr, ok, _, E, K => by
    simp only [okE, Bool.and_eq_true] at ok
    obtain ⟨vs, s, hv⟩ := (exprs_same W hN hs ok.2 E K).1.all
    obtain ⟨v, h, s'⟩ := W.hosts hw s
    cases f with
    | var x =>
      cases hf with | var hx =>
      obtain ⟨_, hx, s''⟩ := E.lookup hx; cases s''
      have call : Evals M _ (.call (.id x) (exprs C _)) v := ev_host (k := _) (by simp only [callee, hx]) hv h
      cases hc : hostCheck r with
      | none => exact .plain s' (by simp only [expr, hc]; exact call) (by simp only [expr, hc, negate]) (by simp only [named])
      | some c =>
        exact .plain s' (by simp only [expr, hc]; exact ev_rts W.toRt (W.isPlain K) (evs_cons call evs_nil) (host_same hc hr s'))
          (by simp only [expr, hc, negate]) (by simp only [named])
    | _ => simp at ok
theorem exprs_same (W : Written N P M R) {C : Cx} (hN : C.names = N) {ρ es ws} : JEvs P ρ es ws → okEs C es = true → ∀ {σ}, SameF ρ σ → Clean R σ →
    Args M σ (exprs C es) ws ∧ es.length = (exprs C es).length
  | .nil, _, _, _, _ => ⟨by simp only [exprs]; exact .nil, by simp only [exprs, List.length_nil]⟩
  | .cons h hs, ok, _, E, K => by
    simp only [okEs, Bool.and_eq_true] at ok
    obtain ⟨v, s, h, _⟩ := expr_same W hN h ok.1 E K
    obtain ⟨ha, hl⟩ := exprs_same W hN hs ok.2 E K
    exact ⟨by simp only [exprs]; exact .cons s h ha, by simp only [exprs, List.length_cons, hl]⟩
theorem sel_same (W : Written N P M R) {C : Cx} (hN : C.names = N) {ρ s b} : Sel P ρ s b → okS C R s = true → ∀ {σ}, SameF ρ σ → Clean R σ → SelX C P M ρ σ s b
  | .block, _, _, _, _ => .block
  | .ifS hc, ok, _, E, K => by
    simp only [okS, Bool.and_eq_true] at ok
    obtain ⟨_, s, h, _⟩ := expr_same W hN hc ok.1.1 E K; cases s
    exact .ifS hc h
  | .switch hk, ok, _, E, K => by
    simp only [okS, Bool.and_eq_true] at ok
    obtain ⟨_, s, h, _⟩ := expr_same W hN hk ok.1.1.1 E K; cases s
    exact .switch hk h
theorem stmts_same (W : Written N P M R) {C : Cx} (hN : C.names = N) {ρ ss o} : JSs P ρ ss o → okSs C R ss = true → ∀ {σ}, SameF ρ σ → Clean R σ →
    ∀ T Γ F last, Holds F ρ → ∃ e, SameEnd R last o e ∧ Does M σ (stmts C T Γ F last ss) e
  | .nil, _, _, E, K, _, _, _, _, _ => ⟨_, .next E K, fun k r ha => by simp only [stmts, List.nil_append]; cases ha; assumption⟩
  | .const (ρ := ρ) (x := x) (t := t) (e := e₀) (w := w) he hs, ok, _, E, K, T, Γ, F, last, H => by
    simp only [okSs, okS, Bool.and_eq_true, has_not] at ok
    obtain ⟨v, s, hv⟩ := (expr_same W hN he ok.1.2 E K).value T _
    obtain ⟨e, se, hr⟩ := stmts_same W hN hs ok.2 (.cons s E) (K.cons ok.1.1) T _ _ last (H.forget (s := .const x t e₀) (ρ' := (x, w) :: ρ) fun y hy => by
      simp only [setsS, List.mem_singleton] at hy; simp only [List.lookup, beq_eq_false_iff_ne.2 hy])
    exact ⟨e, se, fun k r ha => by simp only [stmts, stmtS, List.cons_append, List.nil_append]; exact runs_const hv (hr k r ha)⟩
  | .decl (ρ := ρ) (x := x) (t := t) hs, ok, _, E, K, T, Γ, F, last, H => by
    simp only [okSs, okS, Bool.and_eq_true, has_not] at ok
    obtain ⟨e, se, hr⟩ := stmts_same W hN hs ok.2 (.cons .undef E) (K.cons ok.1) T _ _ last (H.forget (s := .decl x t) (ρ' := (x, .undef) :: ρ) fun y hy => by
      simp only [setsS, List.mem_singleton] at hy; simp only [List.lookup, beq_eq_false_iff_ne.2 hy])
    exact ⟨e, se, fun k r ha => by simp only [stmts, stmtS, List.cons_append, List.nil_append]; exact runs_decl (hr k r ha)⟩
  | .set (ρ := ρ) (x := x) (e := e₀) (w := w) he hs, ok, _, E, K, T, Γ, F, last, H => by
    simp only [okSs, okS, Bool.and_eq_true] at ok
    obtain ⟨v, s, hv⟩ := (expr_same W hN he ok.1 E K).value T _
    obtain ⟨e, se, hr⟩ := stmts_same W hN hs ok.2 (E.set _ s) K.set T _ _ last (H.forget (s := .set x e₀) (ρ' := JEnv.set ρ x w) fun y hy => by
      simp only [setsS, List.mem_singleton] at hy; exact jset_lookup hy)
    exact ⟨e, se, fun k r ha => by simp only [stmts, stmtS, List.cons_append, List.nil_append]; exact runs_set hv (hr k r ha)⟩
  | .ret he, ok, _, E, K, T, Γ, F, last, _ => by
    simp only [okSs, okS, Bool.and_eq_true] at ok
    obtain ⟨v, s, hv, _⟩ := expr_same W hN he ok.1 E K
    exact ⟨_, .ret s, fun k r ha => by cases ha; simp only [stmts, stmtS, List.cons_append]; exact runs_ret hv⟩
  | .cont (ss := ss), _, σ, E, K, T, Γ, F, last, _ => by
    simp only [stmts, stmtS]
    split
    · rename_i h
      simp only [Bool.and_eq_true, List.isEmpty_iff] at h
      obtain ⟨h1, rfl⟩ := h
      exact ⟨_, .goes h1 E K, fun k r ha => by simp only [stmts, List.nil_append]; cases ha; assumption⟩
    · exact ⟨_, .cont (pre := []) E K, fun k r ha => by cases ha; simp only [List.cons_append]; exact runs_cont⟩
  | .subRet sel hb, ok, _, E, K, T, Γ, F, last, H => by
    simp only [okSs, Bool.and_eq_true] at ok
    have x := sel_same W hN sel ok.1 E K
    obtain ⟨e, se, h⟩ := sub_does (T := T) (Γ := Γ) (F := F) (last := last && _) x ok.1 hb E H fun Γ F H => stmts_same W hN hb (okS_sel x ok.1) E K T Γ F false H
    cases se with | ret s =>
    exact ⟨_, .ret s, fun k r ha => by simp only [stmts, List.append_assoc]; exact h _ r (ha.skip rfl)⟩
  | .subCont sel hb, ok, _, E, K, T, Γ, F, last, H => by
    simp only [okSs, Bool.and_eq_true] at ok
    have x := sel_same W hN sel ok.1 E K
    obtain ⟨e, se, h⟩ := sub_does (T := T) (Γ := Γ) (F := F) (last := last && _) x ok.1 hb E H fun Γ F H => stmts_same W hN hb (okS_sel x ok.1) E K T Γ F false H
    cases se with
    | cont s c => exact ⟨_, .cont s c, fun k r ha => by simp only [stmts, List.append_assoc]; exact h _ r (ha.skip rfl)⟩
    | goes h' _ _ => cases h'
  | .subNext sel hb hs, ok, _, E, K, T, Γ, F, last, H => by
    simp only [okSs, Bool.and_eq_true] at ok
    have x := sel_same W hN sel ok.1 E K
    obtain ⟨e, se, h⟩ := sub_does (T := T) (Γ := Γ) (F := F) (last := last && _) x ok.1 hb E H fun Γ F H => stmts_same W hN hb (okS_sel x ok.1) E K T Γ F false H
    cases se with | next E' K' =>
    obtain ⟨e, se, hr⟩ := stmts_same W hN hs ok.2 E' K' T _ _ last (H.forget ((frame hb rfl).mono (sel_sets sel)).same)
    exact ⟨e, se, fun k r ha => by simp only [stmts, List.append_assoc]; exact h _ r (.next (hr k r ha))⟩
theorem loop_same (W : Written N P M R) {C : Cx} (hN : C.names = N) {ρ b w} : Loop P ρ b w → okSs C R b = true → ∀ {σ}, SameF ρ σ → Clean R σ →
    ∀ T Γ, ∃ v, Same w v ∧ Runs M σ [.loop (stmts C T Γ [] true b)] (.ret v)
  | .done hb, ok, _, E, K, T, Γ => by
    obtain ⟨_, se, h⟩ := stmts_same W hN hb ok E K T Γ [] true holds_nil
    cases se with | ret s => exact ⟨_, s, runs_loop h.runs .ret⟩
  | .again hb hl, ok, σ, E, K, T, Γ => by
    obtain ⟨_, se, h⟩ := stmts_same W hN hb ok E K T Γ [] true holds_nil
    cases se with
    | cont s c =>
      have := (frame hb rfl).le
      obtain ⟨v, s', h'⟩ := loop_same W hN hl ok (same_pop E s) (c.drop _) T Γ
      refine ⟨v, s', runs_loop h.runs ?_⟩
      simp only [End.pop]
      rw [pop_pre (by rw [← E.length, ← s.length]; exact this)]; exact .cont h'
    | goes _ s c =>
      obtain ⟨v, s', h'⟩ := loop_same W hN hl ok (same_pop E s) (c.drop _) T Γ
      exact ⟨v, s', runs_loop h.runs (.next h')⟩
end

/-! ## A module -/

/-- A call of a function of the written module gives what the JavaScript tree gives. -/
theorem calls_same (W : Written N P M R) {f fn ws vs w} (hn : (N.lookup f).isSome = true) (hp : path (Cx.name ⟨N⟩ f) = .id (Cx.name ⟨N⟩ f)) (hf : P.lookup f = some fn) (hl : fn.params.length = ws.length)
    (h : ToJS.Runs P fn ws w) (s : SameAll ws vs) : ∃ v, Same w v ∧ Calls M (Cx.name ⟨N⟩ f) vs v := by
  obtain ⟨v, s, h⟩ := call_same W hn hf hl h s fun T Γ ok K => by
    unfold ToJS.Runs at h
    cases hp : fn.loop
    · simp only [hp, Bool.false_eq_true, ite_false] at h
      obtain ⟨_, e, hr⟩ := stmts_same W (C := ⟨N⟩) rfl h ok (same_params s) K T Γ [] false holds_nil
      cases e with | ret s' => exact ⟨_, s', by simpa only [funcOf, hp, Bool.false_eq_true, ite_false] using hr.runs⟩
    · simp only [hp, ite_true] at h
      obtain ⟨v, s', h⟩ := loop_same W (C := ⟨N⟩) rfl h ok (same_params s) K T Γ
      exact ⟨v, s', by simpa only [funcOf, hp, ite_true] using h⟩
  rcases h with ⟨_, _, _, h⟩ | ⟨_, _, _, h, _⟩
  · exact ⟨v, s, h⟩
  · rw [hp] at h; cases h

/-- From Lean to TypeScript: what `f` gives in the core language, a call of it in the written module gives. -/
theorem core_to_ts [Oracle] {C : ToJS.Cfg} {Q : Prog} (hT : C.TypesOK) (hh : ToJS.HostOK C.D) (hJ : ToJS.toJS C Q = some P) (W : Written N P M R)
    {f n ps b ts r xs ws vs v} (hn : N.lookup f = some n) (hp : path n = .id n) (hf : Q.lookup f = some (ps, b)) (hS : C.sig f = some (ts, r)) (hr : RepL C.D ts xs ws)
    (s : SameAll ws vs) (hv : Ev Q (ps.zip xs) b v) : ∃ w u, Rep C.D r v w ∧ Same w u ∧ Calls M n vs u := by
  have := ToJS.jsOK
  obtain ⟨fn, w, a, b, c, d⟩ := ToJS.toJS_ok hT hh hJ hf hS hr hv
  obtain ⟨u, s, h⟩ := calls_same W (by rw [hn]; rfl) (by rw [name_eq hn]; exact hp) a b c s
  exact ⟨w, u, d, s, by rwa [name_eq hn] at h⟩

end Leanto.Backend.TypeScript
