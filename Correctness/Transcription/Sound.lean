import Correctness.Transcription.Basic

/-!
# The denotation is what the IR evaluator computes (proofs-0.8, link 1)

`sound`: for a meaning `G` of the program's functions that the program agrees
with (`GOk`: each function `G` names is the program's, and its body denotes
`G`'s Lean function, `FnOk`), every run of the depth-indexed evaluator that
returns a value returns the encoding of what the denotation gives:

* an expression `denE` covers evaluates to `enc t (g ρ)`;
* a block `denB` covers returns `enc r (g ρ)`;
* a call of a function whose body denotes `sem.fn` returns `enc sem.r (sem.fn x)`.

By induction on the evaluator's depth index: every recursive call of the
evaluator goes to a smaller index, and the denotation's own depth (`k`) is
quantified over, so no relation between the two is needed. Partial
correctness only: a run that fails or runs out claims nothing.
-/

namespace Correctness.Transcription

open Leanto.IR Leanto.IR.Eval Leanto.Denote Correctness.Eval
open Lean (Name)

/-- The program agrees with `G`: every function `G` gives a meaning to is the
program's, and its body denotes that meaning (the per-function fact `FnOk`). -/
def GOk (p : Program) (G : Fns) : Prop :=
  ∀ g sem, G g = some sem → ∃ dec, p.fns[g]? = some dec ∧ FnOk G dec.params dec.ret dec.body sem

section
variable (p : Program) (G : Fns)

def SoundE (d : Nat) : Prop :=
  ∀ (k : Nat) (Γ : Cx) (e : Expr) (t : STy) (g : Ctx Γ → t.T) (ρ : Ctx Γ) (s s' : EvalState) (v : Val),
    denE G k Γ e t = some g → runM (evalExprD d (encCtx Γ ρ) e) p s = .ok (v, s') → v = enc t (g ρ)

def SoundB (d : Nat) : Prop :=
  ∀ (k : Nat) (Γ : Cx) (b : List Stmt) (r : STy) (g : Ctx Γ → r.T) (ρ : Ctx Γ) (s s' : EvalState) (fl : Flow),
    denB G k Γ b r = some g → runM (execBlockD d (encCtx Γ ρ) b) p s = .ok (fl, s') → fl = .ret (enc r (g ρ))

def SoundC (d : Nat) : Prop :=
  ∀ (dec : FnDecl) (sem : FnSem) (x : Ts sem.ps) (s s' : EvalState) (v : Val),
    FnOk G dec.params dec.ret dec.body sem →
    runM (callFnD d dec (encs sem.ps x)) p s = .ok (v, s') → v = enc sem.r (sem.fn x)

def Sound (d : Nat) : Prop := SoundE p G d ∧ SoundB p G d ∧ SoundC p G d
end

/-! ## Inversions of the denotation -/

theorem denArgs_nil_inv {G : Fns} {k : Nat} {Γ : Cx} {ts : List STy} {ga : Ctx Γ → Ts ts}
    (h : denArgs G k Γ [] ts = some ga) : ts = [] := by
  cases k <;> cases ts <;> simp [denArgs] at h ⊢

theorem denArgs_cons_nil {G : Fns} {k : Nat} {Γ : Cx} {e : Expr} {es : List Expr}
    {ga : Ctx Γ → Ts []} (h : denArgs G k Γ (e :: es) [] = some ga) : False := by
  cases k <;> simp [denArgs] at h

theorem denArgs_cons_inv {G : Fns} {k : Nat} {Γ : Cx} {e : Expr} {es : List Expr} {t : STy}
    {ts : List STy} {ga : Ctx Γ → Ts (t :: ts)} (h : denArgs G k Γ (e :: es) (t :: ts) = some ga) :
    ∃ k' g gs, k = k' + 1 ∧ denE G k' Γ e t = some g ∧
      denArgs G k' Γ es ts = some gs ∧ ga = fun ρ => (g ρ, gs ρ) := by
  cases k with
  | zero => simp [denArgs] at h
  | succ k =>
    simp only [denArgs] at h
    cases hg : denE G k Γ e t <;> cases hgs : denArgs G k Γ es ts <;> simp [hg, hgs] at h
    rename_i g gs
    exact ⟨k, g, gs, rfl, hg, hgs, h.symm⟩

/-! ## The evaluator's argument lists -/

theorem mapM_nil_run {p : Program} {F : Expr → EvalM Val} {s s' : EvalState} {vs : List Val}
    (h : runM ([].mapM F) p s = .ok (vs, s')) : vs = [] := by
  obtain ⟨rfl, -⟩ := runM_pure_ok' h
  rfl

theorem mapM_cons_run {p : Program} {F : Expr → EvalM Val} {e : Expr} {es : List Expr} {s s' : EvalState}
    {vs : List Val} (h : runM ((e :: es).mapM F) p s = .ok (vs, s')) :
    ∃ v s1 vs', runM (F e) p s = .ok (v, s1) ∧ runM (es.mapM F) p s1 = .ok (vs', s') ∧ vs = v :: vs' := by
  rw [List.mapM_cons] at h
  obtain ⟨v, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  obtain ⟨vs', s2, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
  obtain ⟨rfl, rfl⟩ := runM_pure_ok' h4
  exact ⟨v, s1, vs', h1, h3, rfl⟩

/-- Arguments a `denArgs` covers evaluate to their encodings. -/
theorem args_sound {p : Program} {G : Fns} {d : Nat} (hE : SoundE p G d) :
    ∀ (es : List Expr) (k : Nat) (Γ : Cx) (ts : List STy) (ga : Ctx Γ → Ts ts) (ρ : Ctx Γ)
      (s s' : EvalState) (vs : List Val),
      denArgs G k Γ es ts = some ga → runM (es.mapM (evalExprD d (encCtx Γ ρ))) p s = .ok (vs, s') →
      vs = encs ts (ga ρ)
  | [], k, Γ, ts, ga, ρ, s, s', vs, h, hr => by
    have := denArgs_nil_inv h
    subst this
    rw [mapM_nil_run hr]
    rfl
  | e :: es, k, Γ, [], ga, ρ, s, s', vs, h, hr => (denArgs_cons_nil h).elim
  | e :: es, k, Γ, t :: ts, ga, ρ, s, s', vs, h, hr => by
    obtain ⟨k', g, gs, rfl, hg, hgs, rfl⟩ := denArgs_cons_inv h
    obtain ⟨v, s1, vs', h1, h2, rfl⟩ := mapM_cons_run hr
    simp only [encs]
    rw [hE _ _ _ _ _ _ _ _ _ hg h1, args_sound hE es _ _ _ _ _ _ _ _ hgs h2]


/-! ## Expressions -/

theorem evalExprD_strict (d : Nat) (env : Env) (op : Prim) (args : List Expr)
    (h1 : ∀ a b, ¬ (op = .bool_and ∧ args = [a, b]))
    (h2 : ∀ a b, ¬ (op = .bool_or ∧ args = [a, b])) :
    evalExprD (d+1) env (.prim op args) = (do
      let vs ← args.mapM (evalExprD d env)
      evalPrim (applyValD d) op vs) := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩
  · rw [evalExprD] <;> (intro _ _ _ hb; simp at hb)
  · rw [evalExprD] <;> (intro _ _ _ hb; simp at hb)
  · cases op <;> first | (rw [evalExprD] <;> (intro _ _ ha _; cases ha)) | exact absurd ⟨rfl, rfl⟩ (h1 a b) | exact absurd ⟨rfl, rfl⟩ (h2 a b)
  · rw [evalExprD] <;> (intro _ _ _ hb; simp at hb)

theorem denPrim_bool_and {t : STy} {ts : List STy} {f : Ts ts → t.T}
    (h : denPrim .bool_and t = some ⟨ts, f⟩) :
    ∃ (ht : t = .bool) (hts : ts = [.bool, .bool]),
      ∀ x, f x = cast (congrArg STy.T ht.symm) ((cast (congrArg Ts hts) x).1 && (cast (congrArg Ts hts) x).2.1) := by
  cases t <;> simp [denPrim] at h
  obtain ⟨rfl, h⟩ := h
  cases h
  exact ⟨rfl, rfl, fun _ => rfl⟩

theorem denPrim_bool_or {t : STy} {ts : List STy} {f : Ts ts → t.T}
    (h : denPrim .bool_or t = some ⟨ts, f⟩) :
    ∃ (ht : t = .bool) (hts : ts = [.bool, .bool]),
      ∀ x, f x = cast (congrArg STy.T ht.symm) ((cast (congrArg Ts hts) x).1 || (cast (congrArg Ts hts) x).2.1) := by
  cases t <;> simp [denPrim] at h
  obtain ⟨rfl, h⟩ := h
  cases h
  exact ⟨rfl, rfl, fun _ => rfl⟩

theorem boolOf_enc {p : Program} {s s1 : EvalState} {b c : Bool}
    (h : runM (boolOf (Val.bool b)) p s = .ok (c, s1)) : c = b ∧ s1 = s := by
  obtain ⟨h1, h2⟩ := boolOf_ok' h
  cases h1
  exact ⟨rfl, h2⟩

theorem E_step {p : Program} {G : Fns} {d : Nat} (hG : GOk p G) (IH : Sound p G d) :
    SoundE p G (d + 1) := by
  obtain ⟨hE, -, hC⟩ := IH
  intro k Γ e t g ρ s s' v hd hr
  cases k with
  | zero => cases e <;> simp [denE] at hd
  | succ k =>
  cases e with
  | var n =>
    simp only [denE] at hd
    simp only [evalExprD] at hr
    rw [lookupVar_den hd] at hr
    cases hr
    rfl
  | lit l =>
    simp only [denE] at hd
    cases hl : denLit l t with
    | none => rw [hl] at hd; simp at hd
    | some x =>
      rw [hl] at hd
      simp only [Option.map_some, Option.some.injEq] at hd
      subst hd
      simp only [evalExprD] at hr
      obtain ⟨rfl, -⟩ := runM_pure_ok' hr
      exact denLit_val hl
  | prim op args =>
    simp only [denE] at hd
    cases hp : denPrim op t with
    | none => rw [hp] at hd; simp at hd
    | some tf =>
      obtain ⟨ts, f⟩ := tf
      rw [hp] at hd
      dsimp only at hd
      cases ha : denArgs G k Γ args ts with
      | none => rw [ha] at hd; simp at hd
      | some ga =>
        rw [ha] at hd
        simp only [Option.map_some, Option.some.injEq] at hd
        subst hd
        by_cases hA : ∃ a b, op = .bool_and ∧ args = [a, b]
        · obtain ⟨a, b, rfl, rfl⟩ := hA
          obtain ⟨rfl, rfl, hf⟩ := denPrim_bool_and hp
          obtain ⟨k1, ga1, gs1, rfl, h1, hs1, rfl⟩ := denArgs_cons_inv ha
          obtain ⟨k2, gb1, gn, rfl, h2, -, rfl⟩ := denArgs_cons_inv hs1
          simp only [cast_eq] at hf
          show v = enc .bool (f (ga1 ρ, gb1 ρ, gn ρ))
          rw [hf]
          simp only [evalExprD] at hr
          obtain ⟨va, s1, hra, hr2⟩ := runM_bind_inv _ _ _ _ _ _ hr
          rw [hE _ _ _ _ _ _ _ _ _ h1 hra] at hr2
          obtain ⟨c, s2, hc, hr3⟩ := runM_bind_inv _ _ _ _ _ _ hr2
          obtain ⟨rfl, rfl⟩ := boolOf_enc hc
          cases hx : ga1 ρ
          · rw [hx] at hr3
            obtain ⟨rfl, -⟩ := runM_pure_ok' hr3
            rfl
          · rw [hx] at hr3
            simp only [ite_true] at hr3
            obtain ⟨vb, s3, hrb, hr4⟩ := runM_bind_inv _ _ _ _ _ _ hr3
            rw [hE _ _ _ _ _ _ _ _ _ h2 hrb] at hr4
            obtain ⟨c2, s4, hc2, hr5⟩ := runM_bind_inv _ _ _ _ _ _ hr4
            obtain ⟨rfl, rfl⟩ := boolOf_enc hc2
            obtain ⟨rfl, -⟩ := runM_pure_ok' hr5
            rfl
        by_cases hO : ∃ a b, op = .bool_or ∧ args = [a, b]
        · obtain ⟨a, b, rfl, rfl⟩ := hO
          obtain ⟨rfl, rfl, hf⟩ := denPrim_bool_or hp
          obtain ⟨k1, ga1, gs1, rfl, h1, hs1, rfl⟩ := denArgs_cons_inv ha
          obtain ⟨k2, gb1, gn, rfl, h2, -, rfl⟩ := denArgs_cons_inv hs1
          simp only [cast_eq] at hf
          show v = enc .bool (f (ga1 ρ, gb1 ρ, gn ρ))
          rw [hf]
          simp only [evalExprD] at hr
          obtain ⟨va, s1, hra, hr2⟩ := runM_bind_inv _ _ _ _ _ _ hr
          rw [hE _ _ _ _ _ _ _ _ _ h1 hra] at hr2
          obtain ⟨c, s2, hc, hr3⟩ := runM_bind_inv _ _ _ _ _ _ hr2
          obtain ⟨rfl, rfl⟩ := boolOf_enc hc
          cases hx : ga1 ρ
          · rw [hx] at hr3
            simp only [Bool.false_eq_true, ite_false] at hr3
            obtain ⟨vb, s3, hrb, hr4⟩ := runM_bind_inv _ _ _ _ _ _ hr3
            rw [hE _ _ _ _ _ _ _ _ _ h2 hrb] at hr4
            obtain ⟨c2, s4, hc2, hr5⟩ := runM_bind_inv _ _ _ _ _ _ hr4
            obtain ⟨rfl, rfl⟩ := boolOf_enc hc2
            obtain ⟨rfl, -⟩ := runM_pure_ok' hr5
            rfl
          · rw [hx] at hr3
            obtain ⟨rfl, -⟩ := runM_pure_ok' hr3
            rfl
        rw [evalExprD_strict _ _ _ _ (fun a b h => hA ⟨a, b, h⟩) (fun a b h => hO ⟨a, b, h⟩)] at hr
        obtain ⟨vs, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ hr
        rw [args_sound hE args k Γ ts ga ρ s s1 vs ha h1] at h2
        exact denPrim_sound hp _ _ _ _ _ _ h2
  | call fn args =>
    simp only [denE] at hd
    cases hg : G fn with
    | none => rw [hg] at hd; simp at hd
    | some sem =>
      rw [hg] at hd
      dsimp only at hd
      by_cases hrt : sem.r = t
      · subst hrt
        simp only [dite_true] at hd
        cases ha : denArgs G k Γ args sem.ps with
        | none => rw [ha] at hd; simp at hd
        | some ga =>
          rw [ha] at hd
          simp only [Option.map_some, Option.some.injEq] at hd
          subst hd
          obtain ⟨dec, hdec, hok⟩ := hG fn sem hg
          simp only [evalExprD] at hr
          obtain ⟨vs, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ hr
          rw [args_sound hE args k Γ sem.ps ga ρ s s1 vs ha h1] at h2
          obtain ⟨p', s2, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
          have h3' : (Except.ok (p, s1) : Res Program) = .ok (p', s2) := h3
          cases h3'
          simp only [hdec] at h4
          simp only [cast_eq]
          exact hC dec sem (ga ρ) s1 s' v hok h4
      · simp [hrt] at hd
  | apply _ _ | field _ _ | construct _ _ _ | lambda _ _ _ => simp [denE] at hd

end Correctness.Transcription
