import Correctness.Transcription.Basic
import Correctness.Transcription.Closures
import Correctness.Transcription.NatLits
import Correctness.Transcription.Fresh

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

section
variable {U : Univ}

/-- The program agrees with `G`: every function `G` gives a meaning to is the
program's, and its body denotes that meaning (the per-function fact `FnOk`)
against a part `G'` of `G` (its callees: `gen --validate` states each
function's against them only, so the denotation looks up few names). -/
def GOk (p : Program) (G : Fns U) : Prop :=
  UnivOk U ∧ ∀ g sem, G g = some sem → ∃ dec, p.fns[g]? = some dec ∧
    ∃ G', Sub G' G ∧ FnOk G' dec.params dec.ret dec.body sem

section
variable (p : Program) (G : Fns U)

def SoundE (d : Nat) : Prop :=
  ∀ (k : Nat) (Γ : Cx) (e : Expr) (t : STy) (g : Ctx U.M Γ → (t.T U.M)) (ρ : Ctx U.M Γ) (s s' : EvalState) (v : Val),
    denE G k Γ e t = some g → runM (evalExprD d (encCtx U.M Γ ρ) e) p s = .ok (v, s') → v = enc U.M t (g ρ)

def SoundB (d : Nat) : Prop :=
  ∀ (k : Nat) (Γ : Cx) (b : List Stmt) (r : STy) (g : Ctx U.M Γ → (r.T U.M)) (ρ : Ctx U.M Γ) (s s' : EvalState) (fl : Flow),
    denB G k Γ b r = some g → runM (execBlockD d (encCtx U.M Γ ρ) b) p s = .ok (fl, s') →
      ∃ w, fl = .ret w ∧ coerceS r w = enc U.M r (g ρ)

def SoundC (d : Nat) : Prop :=
  ∀ (dec : FnDecl) (sem : FnSem U) (x : Ts U.M sem.ps) (s s' : EvalState) (v : Val),
    FnOk G dec.params dec.ret dec.body sem →
    runM (callFnD d dec (encs U.M sem.ps x)) p s = .ok (v, s') → v = enc U.M sem.r (sem.fn x)

def Sound (d : Nat) : Prop := SoundE p G d ∧ SoundB p G d ∧ SoundC p G d
end

/-! ## Inversions of the denotation -/

theorem denArgs_nil_inv {G : Fns U} {k : Nat} {Γ : Cx} {ts : List STy} {ga : Ctx U.M Γ → Ts U.M ts}
    (h : denArgs G k Γ [] ts = some ga) : ts = [] := by
  cases k <;> cases ts <;> simp [denArgs] at h ⊢

theorem denArgs_cons_nil {G : Fns U} {k : Nat} {Γ : Cx} {e : Expr} {es : List Expr}
    {ga : Ctx U.M Γ → Ts U.M []} (h : denArgs G k Γ (e :: es) [] = some ga) : False := by
  cases k <;> simp [denArgs] at h

theorem denArgs_cons_inv {G : Fns U} {k : Nat} {Γ : Cx} {e : Expr} {es : List Expr} {t : STy}
    {ts : List STy} {ga : Ctx U.M Γ → Ts U.M (t :: ts)} (h : denArgs G k Γ (e :: es) (t :: ts) = some ga) :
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
theorem args_sound {p : Program} {G : Fns U} {d : Nat} (hE : SoundE p G d) :
    ∀ (es : List Expr) (k : Nat) (Γ : Cx) (ts : List STy) (ga : Ctx U.M Γ → Ts U.M ts) (ρ : Ctx U.M Γ)
      (s s' : EvalState) (vs : List Val),
      denArgs G k Γ es ts = some ga → runM (es.mapM (evalExprD d (encCtx U.M Γ ρ))) p s = .ok (vs, s') →
      vs = encs U.M ts (ga ρ)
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


/-- Arguments a `denArgsU` covers evaluate to values an unsigned primitive of
width `b` reads as their encodings (a `Nat` literal as its `ofNat`). -/
theorem argsU_sound {p : Program} {G : Fns U} {d : Nat} (hE : SoundE p G d) :
    ∀ (es : List Expr) (k : Nat) (Γ : Cx) (b : Nat) (ts : List STy) (ga : Ctx U.M Γ → Ts U.M ts)
      (ρ : Ctx U.M Γ) (s s' : EvalState) (vs : List Val),
      denArgsU G k Γ b es ts = some ga → runM (es.mapM (evalExprD d (encCtx U.M Γ ρ))) p s = .ok (vs, s') →
      vs.map (litU b) = encs U.M ts (ga ρ)
  | [], k, Γ, b, ts, ga, ρ, s, s', vs, h, hr => by
    cases k with
    | zero => simp [denArgsU] at h
    | succ k =>
      cases ts with
      | nil =>
        rw [mapM_nil_run hr]
        rfl
      | cons t ts => cases t <;> simp [denArgsU] at h
  | e :: es, k, Γ, b, ts, ga, ρ, s, s', vs, h, hr => by
    cases k with
    | zero => simp [denArgsU] at h
    | succ k =>
      cases ts with
      | nil => simp [denArgsU] at h
      | cons t ts =>
        cases t with
        | fixed w =>
          obtain ⟨v, s1, vs', h1, h2, rfl⟩ := mapM_cons_run hr
          simp only [denArgsU] at h
          split at h
          · rename_i n
            split at h
            · rename_i hw
              cases hgs : denArgsU G k Γ b es ts with
              | none => rw [hgs] at h; simp at h
              | some gs =>
                rw [hgs] at h
                simp only [Option.map_some, Option.some.injEq] at h
                subst h
                rw [lit_run h1]
                simp only [List.map_cons, encs, litVal]
                rw [litU_nat hw n, argsU_sound hE es k Γ b ts gs ρ s1 s' vs' hgs h2]
            · simp at h
          · cases hg : denE G k Γ e (.fixed w) with
            | none => rw [hg] at h; simp at h
            | some g =>
              cases hgs : denArgsU G k Γ b es ts with
              | none => rw [hg, hgs] at h; simp at h
              | some gs =>
                rw [hg, hgs] at h
                simp only [Option.some.injEq] at h
                subst h
                simp only [List.map_cons, encs]
                rw [hE _ _ _ _ _ _ _ _ _ hg h1, litU_enc, argsU_sound hE es k Γ b ts gs ρ s1 s' vs' hgs h2]
        | _ => simp [denArgsU] at h

/-- A `construct`'s fields, named as the constructor's, evaluate to the
record of their encodings. -/
theorem pairs_sound {p : Program} {G : Fns U} {d : Nat} (hE : SoundE p G d) :
    ∀ (args : List (String × Expr)) (k : Nat) (Γ : Cx) (fs : List (String × STy))
      (ga : Ctx U.M Γ → Ts U.M (fs.map Prod.snd)) (ρ : Ctx U.M Γ) (s s' : EvalState) (vs : List (String × Val)),
      args.map Prod.fst = fs.map Prod.fst →
      denArgs G k Γ (args.map Prod.snd) (fs.map Prod.snd) = some ga →
      runM (args.mapM fun (n, e) => do pure (n, ← evalExprD d (encCtx U.M Γ ρ) e)) p s = .ok (vs, s') →
      vs = encFields U.M fs (ga ρ)
  | [], k, Γ, [], ga, ρ, s, s', vs, _, _, hr => by
    rw [List.mapM_nil] at hr
    obtain ⟨rfl, -⟩ := runM_pure_ok' hr
    rfl
  | [], _, _, _ :: _, _, _, _, _, _, hn, _, _ => by simp at hn
  | _ :: _, _, _, [], _, _, _, _, _, hn, _, _ => by simp at hn
  | (n, e) :: args, k, Γ, (f, u) :: fs, ga, ρ, s, s', vs, hn, h, hr => by
    simp only [List.map_cons, List.cons.injEq] at hn
    obtain ⟨rfl, hn⟩ := hn
    simp only [List.map_cons] at h
    obtain ⟨k', g, gs, rfl, hg, hgs, rfl⟩ := denArgs_cons_inv h
    rw [List.mapM_cons] at hr
    obtain ⟨⟨n', v⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ hr
    obtain ⟨vs', s2, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
    obtain ⟨rfl, rfl⟩ := runM_pure_ok' h4
    obtain ⟨w, s3, h5, h6⟩ := runM_bind_inv _ _ _ _ _ _ h1
    obtain ⟨h7, rfl⟩ := runM_pure_ok' h6
    simp only [Prod.mk.injEq] at h7
    obtain ⟨rfl, rfl⟩ := h7
    simp only [encFields]
    rw [hE _ _ _ _ _ _ _ _ _ hg h5, pairs_sound hE args _ _ _ _ _ _ _ _ hn hgs h3]

/-- The alternatives `armsFor` builds: the eliminator's result is the
alternative of one constructor, on its fields. -/
theorem armsFor_elim {n : Name} {Γ : Cx} {r : STy}
    {arm : (c : CtorInfo U.M n) → Option (Option (Ts U.M (c.fields.map Prod.snd) → Ctx U.M Γ → r.T U.M))}
    {gd : Option (Ctx U.M Γ → r.T U.M)} :
    ∀ (cs : List (CtorInfo U.M n)) (ga : Ctx U.M Γ → Arms U.M n (r.T U.M) cs) (ρ : Ctx U.M Γ)
      {t : (STy.user n).T U.M} {res : r.T U.M},
      armsFor arm gd cs = some ga → ElimAt t res cs (ga ρ) →
      ∃ ci, ci ∈ cs ∧ ∃ x an fsel, arm ci = some an ∧ pickArm an gd = some fsel ∧
        res = fsel x ρ ∧ t = ci.make x
  | [], _, _, _, _, _, he => he.elim
  | c :: cs, ga, ρ, t, res, h, he => by
    unfold armsFor at h
    cases hc : arm c with
    | none => rw [hc] at h; simp at h
    | some a =>
      rw [hc] at h
      dsimp only at h
      cases hp : pickArm a gd with
      | none => rw [hp] at h; simp at h
      | some f =>
        cases hr : armsFor arm gd cs with
        | none => rw [hp, hr] at h; simp at h
        | some fs =>
          rw [hp, hr] at h
          simp only [Option.some.injEq] at h
          subst h
          simp only [ElimAt] at he
          rcases he with ⟨x, h1, h2⟩ | he
          · exact ⟨c, .head _, x, a, f, hc, hp, h1, h2⟩
          · obtain ⟨ci, hm, x, an, fsel, h1, h2, h3, h4⟩ := armsFor_elim cs fs ρ hr he
            exact ⟨ci, .tail _ hm, x, an, fsel, h1, h2, h3, h4⟩

theorem fieldGet_lookup : ∀ (fs : List (String × STy)) (f : String) (u : STy)
    (get : Ts U.M (fs.map Prod.snd) → (u.T U.M)), fieldGet fs f = some ⟨u, get⟩ →
    ∀ x, (encFields U.M fs x).lookup f = some (enc U.M u (get x))
  | [], _, _, _, h, _ => by simp [fieldGet] at h
  | (g, w) :: fs, f, u, get, h, x => by
    unfold fieldGet at h
    by_cases hg : g = f
    · subst hg
      simp only [ite_true, Option.some.injEq] at h
      cases h
      simp [encFields]
    · simp only [hg, ite_false] at h
      cases hf : fieldGet fs f with
      | none => rw [hf] at h; simp at h
      | some r =>
        obtain ⟨w', get'⟩ := r
        rw [hf] at h
        simp only [Option.map_some, Option.some.injEq] at h
        cases h
        simp only [encFields]
        rw [lookup_cons_ne' _ _ hg]
        exact fieldGet_lookup fs f u get' hf x.2

/-! ## A call's parameters -/

theorem ofParams_length : ∀ (params : List (String × Ty)) (Γ : Cx), ofParams params = some Γ →
    ∀ x : Ctx U.M Γ, params.length = (encs U.M (Γ.map Prod.snd) x).length
  | [], Γ, h, _ => by
    simp only [ofParams, Option.some.injEq] at h
    subst h; rfl
  | (n, t) :: ps, Γ, h, x => by
    simp only [ofParams] at h
    cases ht : ofTy t <;> cases hps : ofParams ps <;> rw [ht, hps] at h <;> simp at h
    rename_i u us
    subst h
    show ps.length + 1 = (encs U.M (us.map Prod.snd) x.2).length + 1
    rw [ofParams_length ps us hps x.2]

/-- The environment a call binds: the parameters, each argument coerced to its
type, is the context of the denotation. -/
theorem ofParams_env (F : (String × Ty) × Val → String × Val)
    (hF : ∀ n t v, F ((n, t), v) = (n, coerce t v)) :
    ∀ (params : List (String × Ty)) (Γ : Cx), ofParams params = some Γ →
    ∀ x : Ctx U.M Γ, (params.zip (encs U.M (Γ.map Prod.snd) x)).map F = encCtx U.M Γ x
  | [], Γ, h, _ => by
    simp only [ofParams, Option.some.injEq] at h
    subst h; rfl
  | (n, t) :: ps, Γ, h, x => by
    simp only [ofParams] at h
    cases ht : ofTy t <;> cases hps : ofParams ps <;> rw [ht, hps] at h <;> simp at h
    rename_i u us
    subst h
    show F ((n, t), enc U.M u x.1) :: ((ps.zip (encs U.M (us.map Prod.snd) x.2)).map F) =
      (n, enc U.M u x.1) :: encCtx U.M us x.2
    rw [hF, coerce_enc ht, ofParams_env F hF ps us hps x.2]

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

theorem denPrim_bool_and {t : STy} {hs : Option (List STy)} {ts : List STy} {f : Ts U.M ts → (t.T U.M)}
    (h : denPrimA .bool_and t hs = some ⟨ts, f⟩) :
    ∃ (ht : t = .bool) (hts : ts = [.bool, .bool]),
      ∀ x, f x = cast (congrArg (STy.T U.M) ht.symm) ((cast (congrArg (Ts U.M) hts) x).1 && (cast (congrArg (Ts U.M) hts) x).2.1) := by
  cases t <;> simp [denPrimA, denPrim, denFixed, denArr, denFC, denMap, denMisc, denConv, isHinted] at h
  obtain ⟨rfl, h⟩ := h
  cases h
  exact ⟨rfl, rfl, fun _ => rfl⟩

theorem denPrim_bool_or {t : STy} {hs : Option (List STy)} {ts : List STy} {f : Ts U.M ts → (t.T U.M)}
    (h : denPrimA .bool_or t hs = some ⟨ts, f⟩) :
    ∃ (ht : t = .bool) (hts : ts = [.bool, .bool]),
      ∀ x, f x = cast (congrArg (STy.T U.M) ht.symm) ((cast (congrArg (Ts U.M) hts) x).1 || (cast (congrArg (Ts U.M) hts) x).2.1) := by
  cases t <;> simp [denPrimA, denPrim, denFixed, denArr, denFC, denMap, denMisc, denConv, isHinted] at h
  obtain ⟨rfl, h⟩ := h
  cases h
  exact ⟨rfl, rfl, fun _ => rfl⟩

theorem boolOf_enc {p : Program} {s s1 : EvalState} {b c : Bool}
    (h : runM (boolOf (Val.bool b)) p s = .ok (c, s1)) : c = b ∧ s1 = s := by
  obtain ⟨h1, h2⟩ := boolOf_ok' h
  cases h1
  exact ⟨rfl, h2⟩

/-! ## Primitives that take a lambda -/

theorem encCtx_app : ∀ (Γ : Cx) {Δ : Cx} (ρ : Ctx U.M Γ) (δ : Ctx U.M Δ),
    encCtx U.M (Γ ++ Δ) (Ctx.app Γ ρ δ) = encCtx U.M Γ ρ ++ encCtx U.M Δ δ
  | [], _, _, _ => rfl
  | (n, t) :: Γ, Δ, ρ, δ => by
    show (n, enc U.M t ρ.1) :: encCtx U.M (Γ ++ Δ) (Ctx.app Γ ρ.2 δ) = _
    rw [encCtx_app Γ ρ.2 δ]
    rfl

/-- **Applying a lambda's closure** runs its body in the context `Γ ++ Δ`:
the captured environment, then the parameters (`applyValD`). -/
theorem apply_lam {p : Program} {G : Fns U} {d : Nat} (hB : ∀ j ≤ d, SoundB p G j)
    {Γ Δ : Cx} {ps : List (String × Ty)} {ret : Ty} {body : List Stmt} {b : STy} {k : Nat}
    {gb : Ctx U.M (Γ ++ Δ) → b.T U.M} (hps : ofParams ps = some Δ) (hret : ofTy ret = some b)
    (hb : denB G k (Γ ++ Δ) body b = some gb) (ρ : Ctx U.M Γ) (δ : Ctx U.M Δ) {s s' : EvalState} {v : Val}
    (hr : runM (applyValD d (.fn ps ret body (encCtx U.M Γ ρ)) (encs U.M (Δ.map Prod.snd) δ)) p s = .ok (v, s')) :
    v = enc U.M b (gb (Ctx.app Γ ρ δ)) := by
  cases d with
  | zero => simp only [applyValD, depthExhausted] at hr; exact (runM_failWith_ne hr).elim
  | succ d1 =>
    simp only [applyValD] at hr
    obtain ⟨_, s1, -, h2⟩ := runM_bind_inv _ _ _ _ _ _ hr
    have hlen := ofParams_length ps Δ hps δ
    have hne : (ps.length != (encs U.M (Δ.map Prod.snd) δ).length) = false := by simp [hlen]
    rw [hne] at h2
    simp only [Bool.false_eq_true, ite_false] at h2
    rw [ofParams_env _ (fun _ _ _ => rfl) ps Δ hps δ, ← encCtx_app] at h2
    cases d1 with
    | zero => simp only [runBodyD, depthExhausted] at h2; exact (runM_failWith_ne h2).elim
    | succ d2 =>
      simp only [runBodyD] at h2
      obtain ⟨fl, s3, h6, h7⟩ := runM_bind_inv _ _ _ _ _ _ h2
      obtain ⟨w, rfl, hw⟩ := (hB d2 (by omega)) _ _ _ _ _ _ _ _ _ hb h6
      obtain ⟨rfl, -⟩ := runM_pure_ok' h7
      exact coerce_of_coerceS hret hw

theorem apply_lam1 {p : Program} {G : Fns U} {d : Nat} (hB : ∀ j ≤ d, SoundB p G j)
    {Γ : Cx} {x : String} {tx ret : Ty} {body : List Stmt} {a b : STy} {k : Nat}
    {gb : Ctx U.M (Γ ++ [(x, a)]) → b.T U.M} (hta : ofTy tx = some a) (hret : ofTy ret = some b)
    (hb : denB G k (Γ ++ [(x, a)]) body b = some gb) (ρ : Ctx U.M Γ) (y : a.T U.M) {s s' : EvalState} {v : Val}
    (hr : runM (applyValD d (.fn [(x, tx)] ret body (encCtx U.M Γ ρ)) [enc U.M a y]) p s = .ok (v, s')) :
    v = enc U.M b (under1 gb ρ y) :=
  apply_lam hB (by simp [ofParams, hta]) hret hb ρ (y, ()) hr

theorem apply_lam2 {p : Program} {G : Fns U} {d : Nat} (hB : ∀ j ≤ d, SoundB p G j)
    {Γ : Cx} {x z : String} {tx tz ret : Ty} {body : List Stmt} {a c b : STy} {k : Nat}
    {gb : Ctx U.M (Γ ++ [(x, a), (z, c)]) → b.T U.M} (hta : ofTy tx = some a) (htc : ofTy tz = some c)
    (hret : ofTy ret = some b)
    (hb : denB G k (Γ ++ [(x, a), (z, c)]) body b = some gb) (ρ : Ctx U.M Γ) (y : a.T U.M) (w : c.T U.M)
    {s s' : EvalState} {v : Val}
    (hr : runM (applyValD d (.fn [(x, tx), (z, tz)] ret body (encCtx U.M Γ ρ)) [enc U.M a y, enc U.M c w]) p s = .ok (v, s')) :
    v = enc U.M b (under2 gb ρ y w) :=
  apply_lam hB (by simp [ofParams, hta, htc]) hret hb ρ (y, w, ()) hr

/-- A predicate's flags (`decideAll`) are the Lean predicate's. -/
theorem decideAll_run {p : Program} {G : Fns U} {d : Nat} (hB : ∀ j ≤ d, SoundB p G j)
    {Γ : Cx} {x : String} {tx ret : Ty} {body : List Stmt} {a : STy} {k : Nat}
    {gb : Ctx U.M (Γ ++ [(x, a)]) → Bool} (hta : ofTy tx = some a) (hret : ofTy ret = some .bool)
    (hb : denB G k (Γ ++ [(x, a)]) body .bool = some gb) (ρ : Ctx U.M Γ) (l : List (a.T U.M))
    {s s' : EvalState} {bs : List Bool}
    (hr : runM (decideAll (applyValD d) (.fn [(x, tx)] ret body (encCtx U.M Γ ρ)) (l.map (enc U.M a))) p s = .ok (bs, s')) :
    bs = l.map (under1 (b := .bool) gb ρ) := by
  unfold decideAll at hr
  have h := mapM_enc_run (α := a.T U.M) (β := Bool) (γ := Bool) (p := p) _ (enc U.M a) id (under1 (b := .bool) gb ρ)
    (fun y s v s' h => by
      obtain ⟨w, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
      rw [apply_lam1 hB hta hret hb ρ y h1] at h2
      exact (boolOf_enc h2).1) l s bs s' hr
  rw [h, List.map_id]

/-- The lambda argument of a primitive evaluates to its closure. -/
theorem lam_run {p : Program} {d : Nat} {env : Env} {ps : List (String × Ty)} {ret : Ty} {body : List Stmt}
    {s s' : EvalState} {v : Val} (h : runM (evalExprD d env (.lambda ps ret body)) p s = .ok (v, s')) :
    v = .fn ps ret body env ∧ s' = s := by
  cases d with
  | zero => simp only [evalExprD, depthExhausted] at h; exact (runM_failWith_ne h).elim
  | succ d => simp only [evalExprD] at h; exact runM_pure_ok' h

set_option hygiene false in
/-- A primitive's arguments, evaluated: the evaluator's generic path
(`evalExprD_strict`), down to `evalPrimArms` on the argument values. -/
local macro "ho_eval" : tactic => `(tactic| (
  rw [evalExprD_strict _ _ _ _ (fun _ _ h => by cases h.1) (fun _ _ h => by cases h.1)] at hr
  obtain ⟨vs, s1, hvs, hr2⟩ := runM_bind_inv _ _ _ _ _ _ hr
  have hr3 := evalPrim_ok _ _ _ _ _ _ _ hr2
  clear hr hr2))

/-- **A primitive that takes a lambda is the evaluator's**: the closure's
applications are the Lean function's (`apply_lam`), and the evaluator's loop
over them is the Lean operation (Correctness/Transcription/Closures.lean). -/
theorem denHO_sound {p : Program} {G : Fns U} {d : Nat} (hE : SoundE p G d) (hB : ∀ j ≤ d, SoundB p G j)
    {k : Nat} {Γ : Cx} {op : Prim} {args : List Expr} {t : STy} {g : Ctx U.M Γ → t.T U.M}
    (h : denHO G k Γ op args t = some g) (ρ : Ctx U.M Γ) {s s' : EvalState} {v : Val}
    (hr : runM (evalExprD (d + 1) (encCtx U.M Γ ρ) (.prim op args)) p s = .ok (v, s')) :
    v = enc U.M t (g ρ) := by
  cases k with
  | zero => simp [denHO] at h
  | succ k =>
  simp only [denHO] at h
  split at h
  · -- list_map on a List
    rename_i x tx ret body xs b
    cases hta : ofTy tx with
    | none => simp [hta] at h
    | some a =>
    simp only [hta] at h
    by_cases hrt : ofTy ret = some b
    case neg => simp [hrt] at h
    simp only [hrt, ↓reduceIte] at h
    cases hb : denB G k (Γ ++ [(x, a)]) body b <;> cases hx : denE G k Γ xs (.list a) <;>
      simp only [hb, hx, reduceCtorEq] at h
    rename_i gb gx
    simp only [Option.some.injEq] at h
    subst h
    ho_eval
    obtain ⟨f, s2, vs', hf, hvs', rfl⟩ := mapM_cons_run hvs
    obtain ⟨w, s3, vs'', hw, hnil, rfl⟩ := mapM_cons_run hvs'
    rw [mapM_nil_run hnil] at hr3
    obtain ⟨rfl, rfl⟩ := lam_run hf
    rw [hE _ _ _ _ _ _ _ _ _ hx hw] at hr3
    unfold evalPrimArms at hr3
    simp only [enc, seqOf, pure_bind] at hr3
    obtain ⟨rs, s4, hrs, hr4⟩ := runM_bind_inv _ _ _ _ _ _ hr3
    obtain ⟨rfl, -⟩ := runM_pure_ok' hr4
    rw [mapM_enc_run _ (enc U.M a) (enc U.M b) (under1 gb ρ)
      (fun y s v s' h => apply_lam1 hB hta hrt hb ρ y h) _ _ _ _ hrs]
    simp [seqVal, enc]
  · -- list_map on an Array
    rename_i x tx ret body xs b
    cases hta : ofTy tx with
    | none => simp [hta] at h
    | some a =>
    simp only [hta] at h
    by_cases hrt : ofTy ret = some b
    case neg => simp [hrt] at h
    simp only [hrt, ↓reduceIte] at h
    cases hb : denB G k (Γ ++ [(x, a)]) body b <;> cases hx : denE G k Γ xs (.array a) <;>
      simp only [hb, hx, reduceCtorEq] at h
    rename_i gb gx
    simp only [Option.some.injEq] at h
    subst h
    ho_eval
    obtain ⟨f, s2, vs', hf, hvs', rfl⟩ := mapM_cons_run hvs
    obtain ⟨w, s3, vs'', hw, hnil, rfl⟩ := mapM_cons_run hvs'
    rw [mapM_nil_run hnil] at hr3
    obtain ⟨rfl, rfl⟩ := lam_run hf
    rw [hE _ _ _ _ _ _ _ _ _ hx hw] at hr3
    unfold evalPrimArms at hr3
    simp only [enc, seqOf, pure_bind, Array.toList_map] at hr3
    obtain ⟨rs, s4, hrs, hr4⟩ := runM_bind_inv _ _ _ _ _ _ hr3
    obtain ⟨rfl, -⟩ := runM_pure_ok' hr4
    rw [mapM_enc_run _ (enc U.M a) (enc U.M b) (under1 gb ρ)
      (fun y s v s' h => apply_lam1 hB hta hrt hb ρ y h) _ _ _ _ hrs]
    simp only [seqVal, enc, ite_true]
    congr 1
    apply Array.toList_inj.mp
    simp
  · -- option_map
    rename_i x tx ret body o b
    cases hta : ofTy tx with
    | none => simp [hta] at h
    | some a =>
    simp only [hta] at h
    by_cases hrt : ofTy ret = some b
    case neg => simp [hrt] at h
    simp only [hrt, ↓reduceIte] at h
    cases hb : denB G k (Γ ++ [(x, a)]) body b <;> cases hx : denE G k Γ o (.option a) <;>
      simp only [hb, hx, reduceCtorEq] at h
    rename_i gb go
    simp only [Option.some.injEq] at h
    subst h
    ho_eval
    obtain ⟨f, s2, vs', hf, hvs', rfl⟩ := mapM_cons_run hvs
    obtain ⟨w, s3, vs'', hw, hnil, rfl⟩ := mapM_cons_run hvs'
    rw [mapM_nil_run hnil] at hr3
    obtain ⟨rfl, rfl⟩ := lam_run hf
    rw [hE _ _ _ _ _ _ _ _ _ hx hw] at hr3
    unfold evalPrimArms at hr3
    cases hgo : go ρ with
    | none =>
      simp only [hgo, enc, optOf, pure_bind, Option.map] at hr3
      obtain ⟨rfl, -⟩ := runM_pure_ok' hr3
      simp [hgo, enc]
    | some y =>
      simp only [hgo, enc, optOf, pure_bind, Option.map] at hr3
      obtain ⟨r, s4, hr4, hr5⟩ := runM_bind_inv _ _ _ _ _ _ hr3
      obtain ⟨rfl, -⟩ := runM_pure_ok' hr5
      rw [apply_lam1 hB hta hrt hb ρ y hr4]
      simp [hgo, enc]
  · -- list_filter
    rename_i x tx ret body xs a
    by_cases hc : ofTy tx = some a ∧ ofTy ret = some .bool
    case neg => simp only [hc, ↓reduceIte, reduceCtorEq] at h
    obtain ⟨hta, hrt⟩ := hc
    simp only [hta, hrt, and_self, ↓reduceIte] at h
    cases hb : denB G k (Γ ++ [(x, a)]) body .bool <;> cases hx : denE G k Γ xs (.list a) <;>
      simp only [hb, hx, reduceCtorEq] at h
    rename_i gb gx
    simp only [Option.some.injEq] at h
    subst h
    ho_eval
    obtain ⟨f, s2, vs', hf, hvs', rfl⟩ := mapM_cons_run hvs
    obtain ⟨w, s3, vs'', hw, hnil, rfl⟩ := mapM_cons_run hvs'
    rw [mapM_nil_run hnil] at hr3
    obtain ⟨rfl, rfl⟩ := lam_run hf
    rw [hE _ _ _ _ _ _ _ _ _ hx hw] at hr3
    unfold evalPrimArms at hr3
    simp only [enc, seqOf, pure_bind] at hr3
    obtain ⟨bs, s4, hbs, hr4⟩ := runM_bind_inv _ _ _ _ _ _ hr3
    obtain ⟨rfl, -⟩ := runM_pure_ok' hr4
    rw [decideAll_run hB hta hrt hb ρ _ hbs]
    simp only [seqVal, Bool.false_eq_true, ite_false, enc]
    rw [zip_filter_map]
  · -- list_filter_map
    rename_i x tx ret body xs b
    cases hta : ofTy tx with
    | none => simp [hta] at h
    | some a =>
    simp only [hta] at h
    by_cases hrt : ofTy ret = some (.option b)
    case neg => simp [hrt] at h
    simp only [hrt, ↓reduceIte] at h
    cases hb : denB G k (Γ ++ [(x, a)]) body (.option b) <;> cases hx : denE G k Γ xs (.list a) <;>
      simp only [hb, hx, reduceCtorEq] at h
    rename_i gb gx
    simp only [Option.some.injEq] at h
    subst h
    ho_eval
    obtain ⟨f, s2, vs', hf, hvs', rfl⟩ := mapM_cons_run hvs
    obtain ⟨w, s3, vs'', hw, hnil, rfl⟩ := mapM_cons_run hvs'
    rw [mapM_nil_run hnil] at hr3
    obtain ⟨rfl, rfl⟩ := lam_run hf
    rw [hE _ _ _ _ _ _ _ _ _ hx hw] at hr3
    unfold evalPrimArms at hr3
    simp only [enc, seqOf, pure_bind] at hr3
    obtain ⟨rs, s4, hrs, hr4⟩ := runM_bind_inv _ _ _ _ _ _ hr3
    obtain ⟨rfl, -⟩ := runM_pure_ok' hr4
    rw [mapM_enc_run _ (enc U.M a) (Option.map (enc U.M b)) (under1 gb ρ)
      (fun y s v s' h => by
        obtain ⟨w, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
        rw [apply_lam1 hB hta hrt hb ρ y h1] at h2
        simp only [enc, optOf] at h2
        exact (runM_pure_ok' h2).1) _ _ _ _ hrs]
    simp only [seqVal, Bool.false_eq_true, ite_false, enc]
    rw [filterMap_enc]
  · -- list_all
    rename_i xs x tx ret body
    cases hta : ofTy tx with
    | none => simp [hta] at h
    | some a =>
    simp only [hta] at h
    by_cases hrt : ofTy ret = some .bool
    case neg => simp [hrt] at h
    simp only [hrt, ↓reduceIte] at h
    cases hb : denB G k (Γ ++ [(x, a)]) body .bool <;> cases hx : denE G k Γ xs (.list a) <;>
      simp only [hb, hx, reduceCtorEq] at h
    rename_i gb gx
    simp only [Option.some.injEq] at h
    subst h
    ho_eval
    obtain ⟨w, s2, vs', hw, hvs', rfl⟩ := mapM_cons_run hvs
    obtain ⟨f, s3, vs'', hf, hnil, rfl⟩ := mapM_cons_run hvs'
    rw [mapM_nil_run hnil] at hr3
    obtain ⟨rfl, rfl⟩ := lam_run hf
    rw [hE _ _ _ _ _ _ _ _ _ hx hw] at hr3
    unfold evalPrimArms at hr3
    simp only [enc, seqOf, pure_bind] at hr3
    obtain ⟨bs, s4, hbs, hr4⟩ := runM_bind_inv _ _ _ _ _ _ hr3
    obtain ⟨rfl, -⟩ := runM_pure_ok' hr4
    rw [decideAll_run hB hta hrt hb ρ _ hbs]
    simp [enc, List.all_map]
  · -- list_any
    rename_i xs x tx ret body
    cases hta : ofTy tx with
    | none => simp [hta] at h
    | some a =>
    simp only [hta] at h
    by_cases hrt : ofTy ret = some .bool
    case neg => simp [hrt] at h
    simp only [hrt, ↓reduceIte] at h
    cases hb : denB G k (Γ ++ [(x, a)]) body .bool <;> cases hx : denE G k Γ xs (.list a) <;>
      simp only [hb, hx, reduceCtorEq] at h
    rename_i gb gx
    simp only [Option.some.injEq] at h
    subst h
    ho_eval
    obtain ⟨w, s2, vs', hw, hvs', rfl⟩ := mapM_cons_run hvs
    obtain ⟨f, s3, vs'', hf, hnil, rfl⟩ := mapM_cons_run hvs'
    rw [mapM_nil_run hnil] at hr3
    obtain ⟨rfl, rfl⟩ := lam_run hf
    rw [hE _ _ _ _ _ _ _ _ _ hx hw] at hr3
    unfold evalPrimArms at hr3
    simp only [enc, seqOf, pure_bind] at hr3
    obtain ⟨bs, s4, hbs, hr4⟩ := runM_bind_inv _ _ _ _ _ _ hr3
    obtain ⟨rfl, -⟩ := runM_pure_ok' hr4
    rw [decideAll_run hB hta hrt hb ρ _ hbs]
    simp [enc, List.any_map]
  · -- list_foldl
    rename_i x tx z tz ret body init xs
    cases hta : ofTy tz with
    | none => simp [hta] at h
    | some a =>
    simp only [hta] at h
    by_cases hc : ofTy tx = some t ∧ ofTy ret = some t
    case neg => simp only [hc, ↓reduceIte, reduceCtorEq] at h
    obtain ⟨htx, hrt⟩ := hc
    simp only [htx, hrt, and_self, ↓reduceIte] at h
    cases hb : denB G k (Γ ++ [(x, t), (z, a)]) body t <;> cases hi : denE G k Γ init t <;>
      cases hx : denE G k Γ xs (.list a) <;> simp only [hb, hi, hx, reduceCtorEq] at h
    rename_i gb gi gx
    simp only [Option.some.injEq] at h
    subst h
    ho_eval
    obtain ⟨f, s2, vs', hf, hvs', rfl⟩ := mapM_cons_run hvs
    obtain ⟨wi, s3, vs'', hwi, hvs'', rfl⟩ := mapM_cons_run hvs'
    obtain ⟨w, s4, vs3, hw, hnil, rfl⟩ := mapM_cons_run hvs''
    rw [mapM_nil_run hnil] at hr3
    obtain ⟨rfl, rfl⟩ := lam_run hf
    rw [hE _ _ _ _ _ _ _ _ _ hi hwi, hE _ _ _ _ _ _ _ _ _ hx hw] at hr3
    unfold evalPrimArms at hr3
    simp only [enc, seqOf, pure_bind] at hr3
    exact foldlM_enc_run _ (enc U.M t) (enc U.M a) (under2 gb ρ)
      (fun acc y s v s' h => apply_lam2 hB htx hta hrt hb ρ acc y h) _ _ _ _ _ hr3
  · -- array_foldl
    rename_i x tx z tz ret body init xs st en
    cases hta : ofTy tz with
    | none => simp [hta] at h
    | some a =>
    simp only [hta] at h
    by_cases hc : ofTy tx = some t ∧ ofTy ret = some t
    case neg => simp only [hc, ↓reduceIte, reduceCtorEq] at h
    obtain ⟨htx, hrt⟩ := hc
    simp only [htx, hrt, and_self, ↓reduceIte] at h
    cases hb : denB G k (Γ ++ [(x, t), (z, a)]) body t <;> cases hi : denE G k Γ init t <;>
      cases hx : denE G k Γ xs (.array a) <;> cases hs : denE G k Γ st .nat <;>
      cases he : denE G k Γ en .nat <;> simp only [hb, hi, hx, hs, he, reduceCtorEq] at h
    rename_i gb gi gx gs ge
    simp only [Option.some.injEq] at h
    subst h
    ho_eval
    obtain ⟨f, s2, vs1, hf, hvs1, rfl⟩ := mapM_cons_run hvs
    obtain ⟨wi, s3, vs2, hwi, hvs2, rfl⟩ := mapM_cons_run hvs1
    obtain ⟨w, s4, vs3, hw, hvs3, rfl⟩ := mapM_cons_run hvs2
    obtain ⟨ws, s5, vs4, hws, hvs4, rfl⟩ := mapM_cons_run hvs3
    obtain ⟨we, s6, vs5, hwe, hnil, rfl⟩ := mapM_cons_run hvs4
    rw [mapM_nil_run hnil] at hr3
    obtain ⟨rfl, rfl⟩ := lam_run hf
    rw [hE _ _ _ _ _ _ _ _ _ hi hwi, hE _ _ _ _ _ _ _ _ _ hx hw, hE _ _ _ _ _ _ _ _ _ hs hws,
      hE _ _ _ _ _ _ _ _ _ he hwe] at hr3
    unfold evalPrimArms at hr3
    simp only [enc, arrayOf, natOf, pure_bind, Array.toList_map, ← List.map_drop, ← List.map_take] at hr3
    show v = enc U.M t (Array.foldl (under2 gb ρ) (gi ρ) (gx ρ) (gs ρ) (ge ρ))
    rw [array_foldl_eq]
    exact foldlM_enc_run _ (enc U.M t) (enc U.M a) (under2 gb ρ)
      (fun acc y s v s' h => apply_lam2 hB htx hta hrt hb ρ acc y h) _ _ _ _ _ hr3
  · -- array_modify
    rename_i xs i x tx ret body a
    by_cases hc : ofTy tx = some a ∧ ofTy ret = some a
    case neg => simp only [hc, ↓reduceIte, reduceCtorEq] at h
    obtain ⟨hta, hrt⟩ := hc
    simp only [hta, hrt, and_self, ↓reduceIte] at h
    cases hb : denB G k (Γ ++ [(x, a)]) body a <;> cases hx : denE G k Γ xs (.array a) <;>
      cases hi : denE G k Γ i .nat <;> simp only [hb, hx, hi, reduceCtorEq] at h
    rename_i gb gx gi
    simp only [Option.some.injEq] at h
    subst h
    ho_eval
    obtain ⟨w, s2, vs1, hw, hvs1, rfl⟩ := mapM_cons_run hvs
    obtain ⟨wi, s3, vs2, hwi, hvs2, rfl⟩ := mapM_cons_run hvs1
    obtain ⟨f, s4, vs3, hf, hnil, rfl⟩ := mapM_cons_run hvs2
    rw [mapM_nil_run hnil] at hr3
    obtain ⟨rfl, rfl⟩ := lam_run hf
    rw [hE _ _ _ _ _ _ _ _ _ hx hw, hE _ _ _ _ _ _ _ _ _ hi hwi] at hr3
    unfold evalPrimArms at hr3
    simp only [enc, arrayOf, natOf, pure_bind, Array.size_map] at hr3
    by_cases hk : gi ρ < (gx ρ).size
    · simp only [hk, ↓reduceDIte, Array.getElem_map] at hr3
      obtain ⟨r, s5, hr4, hr5⟩ := runM_bind_inv _ _ _ _ _ _ hr3
      obtain ⟨rfl, -⟩ := runM_pure_ok' hr5
      rw [apply_lam1 hB hta hrt hb ρ _ hr4]
      simp only [enc]
      rw [array_modify_map _ _ _ _ hk]
    · simp only [hk, ↓reduceDIte] at hr3
      obtain ⟨rfl, -⟩ := runM_pure_ok' hr3
      simp only [enc]
      rw [array_modify_out _ _ _ hk]
  · -- array_all
    rename_i xs x tx ret body st en
    cases hta : ofTy tx with
    | none => simp [hta] at h
    | some a =>
    simp only [hta] at h
    by_cases hrt : ofTy ret = some .bool
    case neg => simp [hrt] at h
    simp only [hrt, ↓reduceIte] at h
    cases hb : denB G k (Γ ++ [(x, a)]) body .bool <;> cases hx : denE G k Γ xs (.array a) <;>
      cases hs : denE G k Γ st .nat <;> cases he : denE G k Γ en .nat <;>
      simp only [hb, hx, hs, he, reduceCtorEq] at h
    rename_i gb gx gs ge
    simp only [Option.some.injEq] at h
    subst h
    ho_eval
    obtain ⟨w, s2, vs1, hw, hvs1, rfl⟩ := mapM_cons_run hvs
    obtain ⟨f, s3, vs2, hf, hvs2, rfl⟩ := mapM_cons_run hvs1
    obtain ⟨ws, s4, vs3, hws, hvs3, rfl⟩ := mapM_cons_run hvs2
    obtain ⟨we, s5, vs4, hwe, hnil, rfl⟩ := mapM_cons_run hvs3
    rw [mapM_nil_run hnil] at hr3
    obtain ⟨rfl, rfl⟩ := lam_run hf
    rw [hE _ _ _ _ _ _ _ _ _ hx hw, hE _ _ _ _ _ _ _ _ _ hs hws, hE _ _ _ _ _ _ _ _ _ he hwe] at hr3
    unfold evalPrimArms at hr3
    simp only [enc, arrayOf, natOf, pure_bind, Array.toList_map, ← List.map_drop, ← List.map_take] at hr3
    obtain ⟨bs, s6, hbs, hr4⟩ := runM_bind_inv _ _ _ _ _ _ hr3
    obtain ⟨rfl, -⟩ := runM_pure_ok' hr4
    rw [decideAll_run hB hta hrt hb ρ _ hbs]
    show _ = Val.bool (Array.all (gx ρ) (under1 gb ρ) (gs ρ) (ge ρ))
    rw [array_all_eq]
    rw [List.all_map]
    rfl
  · -- array_any
    rename_i xs x tx ret body st en
    cases hta : ofTy tx with
    | none => simp [hta] at h
    | some a =>
    simp only [hta] at h
    by_cases hrt : ofTy ret = some .bool
    case neg => simp [hrt] at h
    simp only [hrt, ↓reduceIte] at h
    cases hb : denB G k (Γ ++ [(x, a)]) body .bool <;> cases hx : denE G k Γ xs (.array a) <;>
      cases hs : denE G k Γ st .nat <;> cases he : denE G k Γ en .nat <;>
      simp only [hb, hx, hs, he, reduceCtorEq] at h
    rename_i gb gx gs ge
    simp only [Option.some.injEq] at h
    subst h
    ho_eval
    obtain ⟨w, s2, vs1, hw, hvs1, rfl⟩ := mapM_cons_run hvs
    obtain ⟨f, s3, vs2, hf, hvs2, rfl⟩ := mapM_cons_run hvs1
    obtain ⟨ws, s4, vs3, hws, hvs3, rfl⟩ := mapM_cons_run hvs2
    obtain ⟨we, s5, vs4, hwe, hnil, rfl⟩ := mapM_cons_run hvs3
    rw [mapM_nil_run hnil] at hr3
    obtain ⟨rfl, rfl⟩ := lam_run hf
    rw [hE _ _ _ _ _ _ _ _ _ hx hw, hE _ _ _ _ _ _ _ _ _ hs hws, hE _ _ _ _ _ _ _ _ _ he hwe] at hr3
    unfold evalPrimArms at hr3
    simp only [enc, arrayOf, natOf, pure_bind, Array.toList_map, ← List.map_drop, ← List.map_take] at hr3
    obtain ⟨bs, s6, hbs, hr4⟩ := runM_bind_inv _ _ _ _ _ _ hr3
    obtain ⟨rfl, -⟩ := runM_pure_ok' hr4
    rw [decideAll_run hB hta hrt hb ρ _ hbs]
    show _ = Val.bool (Array.any (gx ρ) (under1 gb ρ) (gs ρ) (ge ρ))
    rw [array_any_eq]
    rw [List.any_map]
    rfl
  · simp at h

theorem E_step {p : Program} {G : Fns U} {d : Nat} (hU : UnivOk U)
    (hG : ∀ fn sem, G fn = some sem → ∃ dec, p.fns[fn]? = some dec ∧
      ∃ G', FnOk G' dec.params dec.ret dec.body sem ∧ SoundC p G' d)
    (hE : SoundE p G d) (hB : ∀ j ≤ d, SoundB p G j) :
    SoundE p G (d + 1) := by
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
    cases hh : denHO G k Γ op args t with
    | some gh =>
      rw [hh] at hd
      simp only [Option.some.injEq] at hd
      subst hd
      exact denHO_sound hE hB hh ρ hr
    | none =>
    rw [hh] at hd
    dsimp only at hd
    cases hp : denPrimA op t (args.mapM (synTy G Γ)) with
    | none => rw [hp] at hd; simp at hd
    | some tf =>
      obtain ⟨ts, f⟩ := tf
      rw [hp] at hd
      dsimp only at hd
      cases ha : denArgs G k Γ args ts with
      | none =>
        rw [ha] at hd
        dsimp only at hd
        cases hn : natLitsOf op with
        | none => rw [hn] at hd; simp at hd
        | some b =>
          rw [hn] at hd
          dsimp only at hd
          cases hu : denArgsU G k Γ b args ts with
          | none => rw [hu] at hd; simp at hd
          | some ga =>
            rw [hu] at hd
            simp only [Option.map_some, Option.some.injEq] at hd
            subst hd
            obtain ⟨o, rfl, ho⟩ := natLitsOf_some hn
            rw [evalExprD_strict _ _ _ _ (fun _ _ h => by cases h.1) (fun _ _ h => by cases h.1)] at hr
            obtain ⟨vs, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ hr
            have hv := argsU_sound hE args k Γ b ts ga ρ s s1 vs hu h1
            have h3 := evalPrim_ok _ _ _ _ _ _ _ h2
            rw [uintArms_lits _ _ _ ho, hv] at h3
            exact denPrimA_sound hp _ _ _ _ _ _ (evalPrim_of_arms _ _ _ _ _ _ h3)
      | some ga =>
        rw [ha] at hd
        simp only [Option.some.injEq] at hd
        subst hd
        by_cases hA : ∃ a b, op = .bool_and ∧ args = [a, b]
        · obtain ⟨a, b, rfl, rfl⟩ := hA
          obtain ⟨rfl, rfl, hf⟩ := denPrim_bool_and hp
          obtain ⟨k1, ga1, gs1, rfl, h1, hs1, rfl⟩ := denArgs_cons_inv ha
          obtain ⟨k2, gb1, gn, rfl, h2, -, rfl⟩ := denArgs_cons_inv hs1
          simp only [cast_eq] at hf
          show v = enc U.M .bool (f (ga1 ρ, gb1 ρ, gn ρ))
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
          show v = enc U.M .bool (f (ga1 ρ, gb1 ρ, gn ρ))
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
        exact denPrimA_sound hp _ _ _ _ _ _ h2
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
          obtain ⟨dec, hdec, G', hok, hC⟩ := hG fn sem hg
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
  | construct ty c args =>
    cases t with
    | user n =>
      simp only [denE] at hd
      by_cases hty : ty = n
      · subst hty
        simp only [↓reduceIte] at hd
        cases hD : U.D ty with
        | none => rw [hD] at hd; simp at hd
        | some dd =>
        rw [hD] at hd
        dsimp only at hd
        cases hc : ctorNamed dd.ctors c with
        | none => rw [hc] at hd; simp at hd
        | some ci =>
        rw [hc] at hd
        dsimp only at hd
        by_cases hn : args.map Prod.fst = ci.fields.map Prod.fst
        · simp only [hn, ↓reduceIte] at hd
          cases ha : denArgs G k Γ (args.map Prod.snd) (ci.fields.map Prod.snd) with
          | none => rw [ha] at hd; simp at hd
          | some ga =>
          rw [ha] at hd
          simp only [Option.map_some, Option.some.injEq] at hd
          subst hd
          simp only [evalExprD] at hr
          obtain ⟨fs, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ hr
          obtain ⟨rfl, -⟩ := runM_pure_ok' h2
          rw [pairs_sound hE args k Γ ci.fields ga ρ s s1 fs hn ha h1]
          obtain ⟨hmem, hname⟩ := ctorNamed_mem hc
          rw [(allL_mem (univ_ok hU hD).1 hmem) (ga ρ), hname]
        · simp [hn] at hd
      · simp [hty] at hd
    | _ => simp [denE] at hd
  | field e f =>
    simp only [denE] at hd
    cases hsy : synTy G Γ e with
    | none => rw [hsy] at hd; simp at hd
    | some ty0 =>
    cases ty0 with
    | user n =>
      rw [hsy] at hd
      dsimp only at hd
      cases hD : U.D n with
      | none => rw [hD] at hd; simp at hd
      | some dd =>
      rw [hD] at hd
      dsimp only at hd
      cases hpj : dd.proj with
      | none => rw [hpj] at hd; simp at hd
      | some pj =>
      obtain ⟨ci, un⟩ := pj
      rw [hpj] at hd
      dsimp only at hd
      cases hfg : fieldGet ci.fields f with
      | none => rw [hfg] at hd; simp at hd
      | some fg =>
      obtain ⟨u, get⟩ := fg
      rw [hfg] at hd
      dsimp only at hd
      by_cases hu : u = t
      · subst hu
        simp only [↓reduceDIte] at hd
        cases hge : denE G k Γ e (.user n) with
        | none => rw [hge] at hd; simp at hd
        | some ge =>
        rw [hge] at hd
        simp only [Option.map_some, Option.some.injEq] at hd
        subst hd
        simp only [evalExprD] at hr
        obtain ⟨w, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ hr
        rw [hE _ _ _ _ _ _ _ _ _ hge h1] at h2
        have hp := (univ_ok hU hD).2.2
        rw [hpj] at hp
        rw [hp (ge ρ)] at h2
        simp only [fieldOf, fieldGet_lookup ci.fields f u get hfg] at h2
        obtain ⟨rfl, -⟩ := runM_pure_ok' h2
        rfl
      · simp [hu] at hd
    | _ => rw [hsy] at hd; simp at hd
  | apply _ _ | lambda _ _ _ => simp [denE] at hd


/-! ## Blocks: the evaluator's side -/

theorem execBlockD_nil_any (d : Nat) (env : Env) : execBlockD d env [] = pure (.next env) := by
  cases d <;> simp [execBlockD]

/-- A block of one statement ends as the statement does. -/
theorem single_run {p : Program} {d : Nat} {env : Env} {st : Stmt} {s s' : EvalState} {fl : Flow}
    (h : runM (execBlockD (d + 1) env [st]) p s = .ok (fl, s')) :
    runM (execStmtD d env st) p s = .ok (fl, s') := by
  simp only [execBlockD] at h
  obtain ⟨fl0, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  cases fl0 with
  | next env' =>
    simp only at h2
    obtain ⟨rfl, rfl⟩ := runM_pure_ok' h2
    exact h1
  | ret v => obtain ⟨rfl, rfl⟩ := runM_pure_ok' h2; exact h1
  | cont e => obtain ⟨rfl, rfl⟩ := runM_pure_ok' h2; exact h1

/-- A block whose first statement goes on. -/
theorem cons_next_run {p : Program} {d : Nat} {env env' : Env} {st : Stmt} {rest : List Stmt}
    {s s1 s' : EvalState} {fl : Flow}
    (h : runM (execBlockD (d + 1) env (st :: rest)) p s = .ok (fl, s'))
    (h1 : runM (execStmtD d env st) p s = .ok (.next env', s1)) :
    runM (execBlockD d env' rest) p s1 = .ok (fl, s') := by
  simp only [execBlockD] at h
  rw [runM_bind_ok _ _ _ _ _ _ h1] at h
  exact h

/-- A scoped block that returns, returns. -/
theorem scoped_ret {p : Program} {d : Nat} {outer inner : Env} {b : List Stmt} {s s' : EvalState}
    {fl : Flow} {P : Val → Prop}
    (hB : ∀ fl s s', runM (execBlockD d inner b) p s = .ok (fl, s') → ∃ w, fl = .ret w ∧ P w)
    (h : runM (scopedBlockD (d + 1) outer inner b) p s = .ok (fl, s')) : ∃ w, fl = .ret w ∧ P w := by
  simp only [scopedBlockD] at h
  obtain ⟨fl0, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  obtain ⟨w, rfl, hw⟩ := hB _ _ _ h1
  obtain ⟨rfl, -⟩ := runM_pure_ok' h2
  exact ⟨w, rfl, hw⟩

theorem scoped_zero {p : Program} {outer inner : Env} {b : List Stmt} {s s' : EvalState} {fl : Flow}
    (h : runM (scopedBlockD 0 outer inner b) p s = .ok (fl, s')) : False := by
  simp only [scopedBlockD, depthExhausted] at h
  exact runM_failWith_ne h

theorem execStmtD_zero {p : Program} {env : Env} {st : Stmt} {s s' : EvalState} {fl : Flow}
    (h : runM (execStmtD 0 env st) p s = .ok (fl, s')) : False := by
  simp only [execStmtD, depthExhausted] at h
  exact runM_failWith_ne h

theorem evalExprD_zero {p : Program} {env : Env} {e : Expr} {s s' : EvalState} {v : Val}
    (h : runM (evalExprD 0 env e) p s = .ok (v, s')) : False := by
  simp only [evalExprD, depthExhausted] at h
  exact runM_failWith_ne h

/-- Whether an IR arm is for constructor `c` (the evaluator's arm search). -/
def ictor' (c : String) : Arm → Bool
  | .mk c' .. => c' == c

/-- The arm a `match` runs once it knows the constructor `c` and its fields `fs`. -/
def armsRun (d : Nat) (env : Env) (arms : List Arm) (dflt : Option (List Stmt)) (c : String)
    (fs : List (String × Val)) : EvalM Flow :=
  match arms.find? (ictor' c) with
  | some (.mk _ binds body) => do
    let env' ← binds.foldlM (init := env) fun env (f, l) =>
      match fs.lookup f with
      | some v => pure ((l, v) :: env)
      | none => failWith s!"a match on {c} binds {f}, which it does not have"
    scopedBlockD d env env' body
  | none =>
    match dflt with
    | some b => scopedBlockD d env env b
    | none => failWith s!"no arm of the match matches {c}"

/-- What the IR evaluator does with a `match`. -/
theorem execStmtD_match' (d : Nat) (env : Env) (sc : Expr) (ty : Ty) (arms : List Arm) (dflt : Option (List Stmt)) :
    execStmtD (d + 1) env (.match_ sc ty arms dflt) = (do
      tick
      let (c, fs) ← ctorOf (← evalExprD d env sc)
      armsRun d env arms dflt c fs) := by
  simp only [execStmtD]
  rfl

/-! ## Arms -/

/-- Binding an arm's fields: the environment the denotation's context is. -/
theorem bindCtx_run {p : Program} (fs : List (String × STy)) (x : Ts U.M (fs.map Prod.snd))
    (F : Env → String × String → EvalM Env)
    (hF : ∀ env f l v, (encFields U.M fs x).lookup f = some v → F env (f, l) = pure ((l, v) :: env)) :
    ∀ (binds : List (String × String)) (Γ : Cx) (Γ' : Cx) (ext : Ts U.M (fs.map Prod.snd) → Ctx U.M Γ → Ctx U.M Γ'),
      bindCtx fs Γ binds = some ⟨Γ', ext⟩ →
      ∀ ρ s, runM (binds.foldlM F (encCtx U.M Γ ρ)) p s = .ok (encCtx U.M Γ' (ext x ρ), s)
  | [], Γ, Γ', ext, h, ρ, s => by
    simp only [bindCtx, Option.some.injEq] at h
    cases h
    rfl
  | (f, l) :: bs, Γ, Γ', ext, h, ρ, s => by
    simp only [bindCtx] at h
    cases hf : fieldGet fs f with
    | none => rw [hf] at h; simp at h
    | some r =>
      obtain ⟨u, get⟩ := r
      rw [hf] at h
      dsimp only at h
      cases hb : bindCtx fs ((l, u) :: Γ) bs with
      | none => rw [hb] at h; simp at h
      | some q =>
        obtain ⟨Γ2, ext2⟩ := q
        rw [hb] at h
        simp only [Option.some.injEq] at h
        cases h
        rw [List.foldlM_cons, hF _ f l _ (fieldGet_lookup fs f u get hf x)]
        rw [runM_bind_ok _ _ _ _ _ _ (runM_pure _ _ _)]
        exact bindCtx_run fs x F hF bs ((l, u) :: Γ) _ _ hb (get x, ρ) s

theorem bindCtx_run' {p : Program} {fs : List (String × STy)} {x : Ts U.M (fs.map Prod.snd)}
    {F : Env → String × String → EvalM Env} {binds : List (String × String)} {Γ Γ' : Cx}
    {ext : Ts U.M (fs.map Prod.snd) → Ctx U.M Γ → Ctx U.M Γ'} {ρ : Ctx U.M Γ} {s s1 : EvalState} {env' : Env}
    (h1 : runM (binds.foldlM F (encCtx U.M Γ ρ)) p s = .ok (env', s1))
    (hb : bindCtx fs Γ binds = some ⟨Γ', ext⟩)
    (hF : ∀ env f l v, (encFields U.M fs x).lookup f = some v → F env (f, l) = pure ((l, v) :: env)) :
    env' = encCtx U.M Γ' (ext x ρ) := by
  rw [bindCtx_run fs x F hF binds Γ Γ' ext hb ρ s] at h1
  cases h1
  rfl

theorem denArm_some {G : Fns U} {c : String} {fs : List (String × STy)} {r : STy} :
    ∀ (arms : List Arm) (k : Nat) (Γ : Cx) (a : Ts U.M (fs.map Prod.snd) → Ctx U.M Γ → (r.T U.M)),
      denArm G k Γ c fs r arms = some (some a) →
      ∃ k' binds body Γ' ext gb, arms.find? (ictor' c) = some (.mk c binds body) ∧
        bindCtx fs Γ binds = some ⟨Γ', ext⟩ ∧ denB G k' Γ' body r = some gb ∧
        a = fun x ρ => gb (ext x ρ)
  | [], k, Γ, a, h => by cases k <;> simp [denArm] at h
  | .mk c' binds body :: arms, k, Γ, a, h => by
    cases k with
    | zero => simp [denArm] at h
    | succ k =>
      simp only [denArm] at h
      by_cases hc : c' = c
      · subst hc
        simp only [ite_true] at h
        cases hb : bindCtx fs Γ binds with
        | none => rw [hb] at h; simp at h
        | some q =>
          obtain ⟨Γ', ext⟩ := q
          rw [hb] at h
          dsimp only at h
          cases hg : denB G k Γ' body r with
          | none => rw [hg] at h; simp at h
          | some gb =>
            rw [hg] at h
            simp only [Option.some.injEq] at h
            refine ⟨k, binds, body, Γ', ext, gb, ?_, hb, hg, h.symm⟩
            simp [List.find?, ictor']
      · simp only [hc, ite_false] at h
        obtain ⟨k', binds', body', Γ', ext, gb, hf, hb, hg, ha⟩ := denArm_some arms k Γ a h
        refine ⟨k', binds', body', Γ', ext, gb, ?_, hb, hg, ha⟩
        have : ictor' c (.mk c' binds body) = false := by simpa [ictor'] using hc
        simp [List.find?, this, hf]

theorem denArm_none {G : Fns U} {c : String} {fs : List (String × STy)} {r : STy} :
    ∀ (arms : List Arm) (k : Nat) (Γ : Cx),
      denArm G k Γ c fs r arms = some none → arms.find? (ictor' c) = none
  | [], _, _, _ => rfl
  | .mk c' binds body :: arms, k, Γ, h => by
    cases k with
    | zero => simp [denArm] at h
    | succ k =>
      simp only [denArm] at h
      by_cases hc : c' = c
      · subst hc
        simp only [ite_true] at h
        cases hb : bindCtx fs Γ binds with
        | none => rw [hb] at h; simp at h
        | some q =>
          obtain ⟨Γ', ext⟩ := q
          rw [hb] at h
          dsimp only at h
          cases hg : denB G k Γ' body r <;> rw [hg] at h <;> simp at h
      · simp only [hc, ite_false] at h
        have : ictor' c (.mk c' binds body) = false := by simpa [ictor'] using hc
        simp [List.find?, this, denArm_none arms k Γ h]

/-- The arm a `match` runs, for a constructor with field values `x`. -/
theorem arm_run {p : Program} {G : Fns U} {d2 k : Nat} (hB : SoundB p G d2) {Γ : Cx} {r : STy}
    {c : String} {fs : List (String × STy)} {x : Ts U.M (fs.map Prod.snd)} {fsv : List (String × Val)}
    (hfs : fsv = encFields U.M fs x) {arms : List Arm} {dflt : Option (List Stmt)}
    {an : Option (Ts U.M (fs.map Prod.snd) → Ctx U.M Γ → (r.T U.M))} {gd : Option (Ctx U.M Γ → (r.T U.M))}
    {fsel : Ts U.M (fs.map Prod.snd) → Ctx U.M Γ → (r.T U.M)}
    (han : denArm G k Γ c fs r arms = some an)
    (hgd : (dflt.bind fun d => denB G k Γ d r) = gd)
    (hpick : pickArm an gd = some fsel) (ρ : Ctx U.M Γ) {s s' : EvalState} {fl : Flow}
    (h : runM (armsRun (d2 + 1) (encCtx U.M Γ ρ) arms dflt c fsv) p s = .ok (fl, s')) :
    ∃ w, fl = .ret w ∧ coerceS r w = enc U.M r (fsel x ρ) := by
  subst hfs
  unfold armsRun at h
  cases an with
  | some a =>
    simp only [pickArm, Option.some.injEq] at hpick
    subst hpick
    obtain ⟨k', binds, body, Γ', ext, gb, hf, hb, hg, rfl⟩ := denArm_some arms _ Γ a han
    rw [hf] at h
    dsimp only at h
    obtain ⟨env', s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
    have he := bindCtx_run' (x := x) h1 hb (fun env f l v hv => by simp only [hv])
    subst he
    exact scoped_ret (fun fl s s' hr => hB _ _ _ _ _ _ _ _ _ hg hr) h2
  | none =>
    have hf := denArm_none arms _ Γ han
    rw [hf] at h
    simp only [pickArm] at hpick
    cases gd with
    | none => simp at hpick
    | some g0 =>
      simp only [Option.map_some, Option.some.injEq] at hpick
      subst hpick
      cases dflt with
      | none => simp at hgd
      | some b =>
        simp only [Option.bind_some] at hgd
        dsimp only at h
        exact scoped_ret (fun fl s s' hr => hB _ _ _ _ _ _ _ _ _ hgd hr) h


/-! ## Conditions -/

theorem natIf_inv {op : Prim} {Γ : Cx} {r : STy} {ga gb : Ctx U.M Γ → Nat} {gt ge g : Ctx U.M Γ → (r.T U.M)}
    (h : natIf op ga gb gt ge = some g) :
    ∃ f, denPrim (U := U) op .bool = some ⟨[.nat, .nat], f⟩ ∧ op ≠ .bool_and ∧ op ≠ .bool_or ∧
      ∀ ρ, g ρ = if f (ga ρ, gb ρ, ()) = true then gt ρ else ge ρ := by
  unfold natIf at h
  split at h
  · rename_i hop; subst hop
    simp only [Option.some.injEq] at h; subst h
    refine ⟨fun x => decide (x.1 < x.2.1), by simp [denPrim], by decide, by decide, fun ρ => ?_⟩
    by_cases hc : ga ρ < gb ρ <;> simp [hc]
  split at h
  · rename_i hop; subst hop
    simp only [Option.some.injEq] at h; subst h
    refine ⟨fun x => decide (x.1 ≤ x.2.1), by simp [denPrim], by decide, by decide, fun ρ => ?_⟩
    by_cases hc : ga ρ ≤ gb ρ <;> simp [hc]
  split at h
  · rename_i hop; subst hop
    simp only [Option.some.injEq] at h; subst h
    refine ⟨fun x => decide (x.1 = x.2.1), by simp [denPrim], by decide, by decide, fun ρ => ?_⟩
    by_cases hc : ga ρ = gb ρ <;> simp [hc]
  simp at h

theorem intIf_inv {op : Prim} {Γ : Cx} {r : STy} {ga gb : Ctx U.M Γ → Int} {gt ge g : Ctx U.M Γ → (r.T U.M)}
    (h : intIf op ga gb gt ge = some g) :
    ∃ f, denPrim (U := U) op .bool = some ⟨[.int, .int], f⟩ ∧ op ≠ .bool_and ∧ op ≠ .bool_or ∧
      ∀ ρ, g ρ = if f (ga ρ, gb ρ, ()) = true then gt ρ else ge ρ := by
  unfold intIf at h
  split at h
  · rename_i hop; subst hop
    simp only [Option.some.injEq] at h; subst h
    refine ⟨fun x => decide (x.1 < x.2.1), by simp [denPrim], by decide, by decide, fun ρ => ?_⟩
    by_cases hc : ga ρ < gb ρ <;> simp [hc]
  split at h
  · rename_i hop; subst hop
    simp only [Option.some.injEq] at h; subst h
    refine ⟨fun x => decide (x.1 ≤ x.2.1), by simp [denPrim], by decide, by decide, fun ρ => ?_⟩
    by_cases hc : ga ρ ≤ gb ρ <;> simp [hc]
  split at h
  · rename_i hop; subst hop
    simp only [Option.some.injEq] at h; subst h
    refine ⟨fun x => decide (x.1 = x.2.1), by simp [denPrim], by decide, by decide, fun ρ => ?_⟩
    by_cases hc : ga ρ = gb ρ <;> simp [hc]
  simp at h

theorem boolIf_inv {Γ : Cx} {r : STy} {gc : Option (Ctx U.M Γ → Bool)} {gt ge g : Ctx U.M Γ → (r.T U.M)}
    (h : boolIf gc gt ge = some g) :
    ∃ gc', gc = some gc' ∧ ∀ ρ, g ρ = if gc' ρ = true then gt ρ else ge ρ := by
  cases gc with
  | none => simp [boolIf] at h
  | some gc' =>
    simp only [boolIf, Option.map_some, Option.some.injEq] at h
    subst h
    exact ⟨gc', rfl, fun ρ => by by_cases hc : gc' ρ = true <;> simp [hc]⟩

/-- A comparison, evaluated strictly on two operands the denotation covers. -/
theorem cmp_run {p : Program} {G : Fns U} {d3 : Nat} (hE : SoundE p G d3) {op : Prim} {u : STy}
    {f : Ts U.M [u, u] → (STy.bool.T U.M)} {Γ : Cx} {k : Nat} {a b : Expr} {ga gb : Ctx U.M Γ → (u.T U.M)} {ρ : Ctx U.M Γ}
    {s s' : EvalState} {vc : Val}
    (hf : denPrim (U := U) op .bool = some ⟨[u, u], f⟩) (hA : op ≠ .bool_and) (hO : op ≠ .bool_or)
    (ha : denE G k Γ a u = some ga) (hb : denE G k Γ b u = some gb)
    (h : runM (evalExprD (d3 + 1) (encCtx U.M Γ ρ) (.prim op [a, b])) p s = .ok (vc, s')) :
    vc = .bool (f (ga ρ, gb ρ, ())) := by
  rw [evalExprD_strict _ _ _ _ (fun _ _ h => hA h.1) (fun _ _ h => hO h.1)] at h
  obtain ⟨vs, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  obtain ⟨va, s2, vs1, hra, h3, rfl⟩ := mapM_cons_run h1
  obtain ⟨vb, s4, vs2, hrb, h5, rfl⟩ := mapM_cons_run h3
  rw [mapM_nil_run h5, hE _ _ _ _ _ _ _ _ _ ha hra, hE _ _ _ _ _ _ _ _ _ hb hrb] at h2
  exact denPrim_sound hf _ (ga ρ, gb ρ, ()) _ _ _ _ h2

/-- A loop cursor's test (`index_lt`, `list_done`) evaluates to its decision,
given the evaluator's arm on encoded arguments (`denArr_sound`). -/
theorem cursor_run {p : Program} {G : Fns U} {d3 : Nat} (hE : SoundE p G d3) {op : Prim} {u1 u2 : STy}
    {f : Ts U.M [u1, u2] → Bool} {Γ : Cx} {k : Nat} {a b : Expr} {ga : Ctx U.M Γ → (u1.T U.M)}
    {gb : Ctx U.M Γ → (u2.T U.M)} {ρ : Ctx U.M Γ} {s s' : EvalState} {vc : Val}
    (hf : ∀ ap x s s' v, runM (evalPrimArms ap op (encs U.M [u1, u2] x)) p s = .ok (v, s') → v = .bool (f x))
    (hA : op ≠ .bool_and) (hO : op ≠ .bool_or)
    (ha : denE G k Γ a u1 = some ga) (hb : denE G k Γ b u2 = some gb)
    (h : runM (evalExprD (d3 + 1) (encCtx U.M Γ ρ) (.prim op [a, b])) p s = .ok (vc, s')) :
    vc = .bool (f (ga ρ, gb ρ, ())) := by
  rw [evalExprD_strict _ _ _ _ (fun _ _ h => hA h.1) (fun _ _ h => hO h.1)] at h
  obtain ⟨vs, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  obtain ⟨va, s2, vs1, hra, h3, rfl⟩ := mapM_cons_run h1
  obtain ⟨vb, s4, vs2, hrb, h5, rfl⟩ := mapM_cons_run h3
  rw [mapM_nil_run h5, hE _ _ _ _ _ _ _ _ _ ha hra, hE _ _ _ _ _ _ _ _ _ hb hrb] at h2
  exact hf _ (ga ρ, gb ρ, ()) _ _ _ (evalPrim_ok _ _ _ _ _ _ _ h2)

/-! ## The block step -/

theorem ctorOf_run {p : Program} {v : Val} {s s' : EvalState} {r : String × List (String × Val)}
    {c : String} {fs : List (String × Val)} (hc : ctorOf v = pure (c, fs))
    (h : runM (ctorOf v) p s = .ok (r, s')) : r = (c, fs) ∧ s' = s := by
  rw [hc] at h
  exact runM_pure_ok' h

/-- **An `if`'s condition is the evaluator's**: where `condIf` denotes the
`if` on `c`, the evaluator's value of `c` is a Boolean, and the `if` picks
the branch that Boolean names. -/
theorem condIf_run {p : Program} {G : Fns U} {d1 : Nat} (hE : ∀ j ≤ d1, SoundE p G j)
    {k : Nat} {Γ : Cx} {c : Expr} {r : STy} {gt ge g : Ctx U.M Γ → (r.T U.M)}
    (hd : condIf G (fun u x => denE G k Γ x u) c gt ge = some g) (ρ : Ctx U.M Γ)
    {s3 s4 : EvalState} {vc : Val} (hc : runM (evalExprD d1 (encCtx U.M Γ ρ) c) p s3 = .ok (vc, s4)) :
    ∃ gc : Ctx U.M Γ → Bool, vc = .bool (gc ρ) ∧ g ρ = if gc ρ = true then gt ρ else ge ρ := by
  unfold condIf at hd
  dsimp only at hd
  have hgen : ∀ gc0, denE G k Γ c .bool = some gc0 → boolIf (some gc0) gt ge = some g →
      ∃ gc : Ctx U.M Γ → Bool, vc = .bool (gc ρ) ∧ g ρ = if gc ρ = true then gt ρ else ge ρ := by
    intro gc0 hc0 hbi
    obtain ⟨gc', hgc', hg⟩ := boolIf_inv hbi
    have e := Option.some.inj hgc'
    subst e
    exact ⟨gc0, hE d1 (Nat.le_refl _) _ _ _ _ _ _ _ _ _ hc0 hc, hg ρ⟩
  split at hd
  · rename_i op a b
    split at hd
    · cases hga : denE G k Γ a .nat with
      | none => rw [hga] at hd; simp at hd
      | some ga =>
      cases hgb : denE G k Γ b .nat with
      | none => rw [hga, hgb] at hd; simp at hd
      | some gb =>
      rw [hga, hgb] at hd
      dsimp only at hd
      obtain ⟨f, hf, hA, hO, hg⟩ := natIf_inv hd
      cases d1 with
      | zero => exact (evalExprD_zero hc).elim
      | succ d3 =>
        exact ⟨fun ρ => f (ga ρ, gb ρ, ()), cmp_run (hE d3 (by omega)) hf hA hO hga hgb hc, hg ρ⟩
    · split at hd
      · cases hga : denE G k Γ a .int with
        | none => rw [hga] at hd; simp at hd
        | some ga =>
        cases hgb : denE G k Γ b .int with
        | none => rw [hga, hgb] at hd; simp at hd
        | some gb =>
        rw [hga, hgb] at hd
        dsimp only at hd
        obtain ⟨f, hf, hA, hO, hg⟩ := intIf_inv hd
        cases d1 with
        | zero => exact (evalExprD_zero hc).elim
        | succ d3 =>
          exact ⟨fun ρ => f (ga ρ, gb ρ, ()), cmp_run (hE d3 (by omega)) hf hA hO hga hgb hc, hg ρ⟩
      · split at hd
        · rename_i hop; subst hop
          cases hga : denE G k Γ a .nat <;> cases hgb : denE G k Γ b .nat <;>
            simp only [hga, hgb, reduceCtorEq] at hd
          rename_i ga gb
          simp only [Option.some.injEq] at hd
          subst hd
          cases d1 with
          | zero => exact (evalExprD_zero hc).elim
          | succ d3 =>
            refine ⟨fun ρ => decide (ga ρ < gb ρ),
              cursor_run (hE d3 (by omega)) (fun ap x s s' v hr =>
                denArr_sound (U := U) (op := .index_lt) (t := .bool) (hs := none) rfl ap x _ _ _ _ hr)
                (by decide) (by decide) hga hgb hc, ?_⟩
            by_cases hx : ga ρ < gb ρ <;> simp [hx]
        split at hd
        · rename_i hop; subst hop
          split at hd
          · rename_i u _
            cases hga : denE G k Γ a (.array u) <;> cases hgb : denE G k Γ b .nat <;>
              simp only [hga, hgb, reduceCtorEq] at hd
            rename_i ga gb
            simp only [Option.some.injEq] at hd
            subst hd
            cases d1 with
            | zero => exact (evalExprD_zero hc).elim
            | succ d3 =>
              refine ⟨fun ρ => decide ((ga ρ).size ≤ gb ρ),
                cursor_run (hE d3 (by omega)) (fun ap x s s' v hr =>
                  denArr_sound (U := U) (op := .list_done) (t := .bool) (hs := some [.array u, .nat]) rfl
                    ap x _ _ _ _ hr)
                  (by decide) (by decide) hga hgb hc, ?_⟩
              by_cases hx : (ga ρ).size ≤ gb ρ <;> simp [hx]
          · rename_i u _
            cases hga : denE G k Γ a (.list u) <;> cases hgb : denE G k Γ b .nat <;>
              simp only [hga, hgb, reduceCtorEq] at hd
            rename_i ga gb
            simp only [Option.some.injEq] at hd
            subst hd
            cases d1 with
            | zero => exact (evalExprD_zero hc).elim
            | succ d3 =>
              refine ⟨fun ρ => decide ((ga ρ).length ≤ gb ρ),
                cursor_run (hE d3 (by omega)) (fun ap x s s' v hr =>
                  denArr_sound (U := U) (op := .list_done) (t := .bool) (hs := some [.list u, .nat]) rfl
                    ap x _ _ _ _ hr)
                  (by decide) (by decide) hga hgb hc, ?_⟩
              by_cases hx : (ga ρ).length ≤ gb ρ <;> simp [hx]
          · simp at hd
        · obtain ⟨gc', hgc', -⟩ := boolIf_inv hd
          exact hgen gc' hgc' (by rw [← hgc']; exact hd)
  · obtain ⟨gc', hgc', -⟩ := boolIf_inv hd
    exact hgen gc' hgc' (by rw [← hgc']; exact hd)

/-! ## A declared local's value -/

/-- What `denV` claims: a block that gives the declared `n` (bound to `.undef`
in front of the context's environment) its value goes on with `n` bound to
the encoding of what the denotation gives. -/
def SoundV (p : Program) (G : Fns U) (d : Nat) : Prop :=
  ∀ (k : Nat) (Γ : Cx) (n : String) (b : List Stmt) (u : STy) (gv : Ctx U.M Γ → (u.T U.M)) (ρ : Ctx U.M Γ)
    (s s' : EvalState) (fl : Flow),
    denV G k Γ n b u = some gv → runM (execBlockD d ((n, .undef) :: encCtx U.M Γ ρ) b) p s = .ok (fl, s') →
    fl = .next ((n, enc U.M u (gv ρ)) :: encCtx U.M Γ ρ)

/-- A statement that goes on, as a block of one statement. -/
theorem single_of_stmt {p : Program} {d : Nat} {env : Env} {st : Stmt} {s s' : EvalState} {fl : Flow}
    (h : runM (execStmtD d env st) p s = .ok (fl, s')) :
    runM (execBlockD (d + 1) env [st]) p s = .ok (fl, s') := by
  simp only [execBlockD]
  rw [runM_bind_ok _ _ _ _ _ _ h]
  cases fl with
  | next e => rfl
  | ret v => rfl
  | cont e => rfl

/-- A scoped block that goes on with an environment as long as the scope it
started in goes on with that environment. -/
theorem scoped_next {p : Program} {d : Nat} {outer inner e : Env} {b : List Stmt} {s s' : EvalState}
    {fl : Flow}
    (hB : ∀ fl s s', runM (execBlockD d inner b) p s = .ok (fl, s') → fl = .next e)
    (hlen : e.length = outer.length)
    (h : runM (scopedBlockD (d + 1) outer inner b) p s = .ok (fl, s')) : fl = .next e := by
  simp only [scopedBlockD] at h
  obtain ⟨fl0, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  rw [hB _ _ _ h1] at h2
  obtain ⟨rfl, -⟩ := runM_pure_ok' h2
  simp [hlen]

theorem assignVar_head (n : String) (w v : Val) (env : Env) :
    assignVar ((n, w) :: env) n v = pure ((n, v) :: env) := by
  simp [assignVar, assignVar.go]

theorem V_sound {p : Program} {G : Fns U} :
    ∀ d, (∀ j ≤ d, SoundE p G j) → SoundV p G d := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d IHd =>
  intro hE k Γ n b u gv ρ s s' fl hd hr
  cases k with
  | zero => simp [denV] at hd
  | succ k =>
  cases d with
  | zero =>
    cases b with
    | nil => simp [denV] at hd
    | cons _ _ =>
      simp only [execBlockD, depthExhausted] at hr
      exact (runM_failWith_ne hr).elim
  | succ d =>
  cases b with
  | nil => simp [denV] at hd
  | cons st rest =>
  cases rest with
  | cons _ _ => cases st <;> simp [denV] at hd
  | nil =>
  have h1 := single_run hr
  cases d with
  | zero => exact (execStmtD_zero h1).elim
  | succ d1 =>
  cases st with
  | assign ts =>
    rcases ts with _ | ⟨⟨m, e⟩, _ | ⟨_, _⟩⟩
    · simp [denV] at hd
    rotate_left
    · simp [denV] at hd
    simp only [denV] at hd
    split at hd
    case isFalse => simp at hd
    rename_i hc
    obtain ⟨rfl, hf⟩ := hc
    simp only [execStmtD, List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind] at h1
    obtain ⟨_, s2, -, h3⟩ := runM_bind_inv _ _ _ _ _ _ h1
    obtain ⟨v, s3, hv, h4⟩ := runM_bind_inv _ _ _ _ _ _ h3
    rw [evalExprD_fresh m .undef d1 _ e hf] at hv
    rw [(hE d1 (by omega)) _ _ _ _ _ _ _ _ _ hd hv] at h4
    simp only [List.foldlM_cons, List.foldlM_nil, assignVar_head, pure_bind] at h4
    obtain ⟨rfl, -⟩ := runM_pure_ok' h4
    rfl
  | if_ c t e =>
    simp only [denV] at hd
    split at hd
    case isFalse => simp at hd
    rename_i hf
    cases ht : denV G k Γ n t u with
    | none => rw [ht] at hd; simp at hd
    | some gt =>
    cases he : denV G k Γ n e u with
    | none => rw [ht, he] at hd; simp at hd
    | some ge =>
    rw [ht, he] at hd
    dsimp only at hd
    simp only [execStmtD] at h1
    obtain ⟨_, s2, -, h3⟩ := runM_bind_inv _ _ _ _ _ _ h1
    obtain ⟨vc, s3, hc, h4⟩ := runM_bind_inv _ _ _ _ _ _ h3
    rw [evalExprD_fresh n .undef d1 _ c hf] at hc
    obtain ⟨gc, rfl, hg⟩ := condIf_run (fun j hj => hE j (by omega)) hd ρ hc
    rw [hg]
    cases d1 with
    | zero =>
      cases hx : gc ρ <;> rw [hx] at h4 <;> exact (scoped_zero h4).elim
    | succ d2 =>
    have hV := IHd d2 (by omega) (fun j hj => hE j (by omega))
    cases hx : gc ρ
    · rw [hx] at h4
      simp only [Bool.false_eq_true, ite_false]
      exact scoped_next (fun fl s s' hr => hV _ _ _ _ _ _ _ _ _ _ he hr) (by simp) h4
    · rw [hx] at h4
      simp only [ite_true]
      exact scoped_next (fun fl s s' hr => hV _ _ _ _ _ _ _ _ _ _ ht hr) (by simp) h4
  | _ => simp [denV] at hd

theorem B_step {p : Program} {G : Fns U} {d : Nat} (hU : UnivOk U) (IH : ∀ j ≤ d, Sound p G j) :
    SoundB p G (d + 1) := by
  intro k Γ b r g ρ s s' fl hd hr
  cases k with
  | zero => simp [denB] at hd
  | succ k =>
  cases b with
  | nil => simp [denB] at hd
  | cons st rest =>
  cases st with
  | return_ e =>
    cases rest with
    | cons _ _ => simp [denB] at hd
    | nil =>
      simp only [denB] at hd
      have h1 := single_run hr
      cases d with
      | zero => exact (execStmtD_zero h1).elim
      | succ d1 =>
        simp only [execStmtD] at h1
        obtain ⟨v, s1, h2, h3⟩ := runM_bind_inv _ _ _ _ _ _ h1
        obtain ⟨rfl, -⟩ := runM_pure_ok' h3
        cases he : denE G k Γ e r with
        | some g0 =>
          rw [he] at hd
          simp only [Option.some.injEq] at hd
          subst hd
          rw [(IH d1 (by omega)).1 _ _ _ _ _ _ _ _ _ he h2]
          exact ⟨_, rfl, coerceS_enc _ _⟩
        | none =>
          rw [he] at hd
          dsimp only at hd
          cases r with
          | list b =>
            dsimp only at hd
            cases ha : denE G k Γ e (.array b) with
            | none => rw [ha] at hd; simp at hd
            | some ga =>
            rw [ha] at hd
            simp only [Option.map_some, Option.some.injEq] at hd
            subst hd
            rw [(IH d1 (by omega)).1 _ _ _ _ _ _ _ _ _ ha h2]
            refine ⟨_, rfl, ?_⟩
            simp [coerceS, enc]
          | _ => simp at hd
  | let_ n ty e =>
    cases rest with
    | nil => simp [denB] at hd
    | cons st2 rest2 =>
      simp only [denB] at hd
      cases hu : ofTy ty with
      | none => rw [hu] at hd; simp at hd
      | some u =>
        rw [hu] at hd
        dsimp only at hd
        cases he : denE G k Γ e u with
        | none => rw [he] at hd; simp at hd
        | some ge =>
        cases hr2 : denB G k ((n, u) :: Γ) (st2 :: rest2) r with
        | none => rw [he, hr2] at hd; simp at hd
        | some gr =>
        rw [he, hr2] at hd
        simp only [Option.some.injEq] at hd
        subst hd
        cases d with
        | zero =>
          simp only [execBlockD] at hr
          obtain ⟨fl0, s1, h1, -⟩ := runM_bind_inv _ _ _ _ _ _ hr
          exact (execStmtD_zero h1).elim
        | succ d1 =>
          simp only [execBlockD] at hr
          obtain ⟨fl0, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ hr
          simp only [execStmtD] at h1
          obtain ⟨_, s2, -, h3⟩ := runM_bind_inv _ _ _ _ _ _ h1
          obtain ⟨v, s3, hv, h4⟩ := runM_bind_inv _ _ _ _ _ _ h3
          obtain ⟨rfl, rfl⟩ := runM_pure_ok' h4
          rw [(IH d1 (by omega)).1 _ _ _ _ _ _ _ _ _ he hv, coerce_enc hu] at h2
          exact (IH (d1 + 1) (Nat.le_refl _)).2.1 _ ((n, u) :: Γ) _ _ _ (ge ρ, ρ) _ _ _ hr2 h2
  | if_ c t e =>
    cases rest with
    | cons _ _ => simp [denB] at hd
    | nil =>
      simp only [denB] at hd
      cases ht : denB G k Γ t r with
      | none => rw [ht] at hd; simp at hd
      | some gt =>
      cases he : denB G k Γ e r with
      | none => rw [ht, he] at hd; simp at hd
      | some ge =>
      rw [ht, he] at hd
      dsimp only at hd
      have h1 := single_run hr
      cases d with
      | zero => exact (execStmtD_zero h1).elim
      | succ d1 =>
      simp only [execStmtD] at h1
      obtain ⟨_, s2, -, h3⟩ := runM_bind_inv _ _ _ _ _ _ h1
      obtain ⟨vc, s3, hc, h4⟩ := runM_bind_inv _ _ _ _ _ _ h3
      have key := condIf_run (fun j hj => (IH j (by omega)).1) hd ρ hc
      obtain ⟨gc, rfl, hg⟩ := key
      rw [hg]
      cases hx : gc ρ
      · rw [hx] at h4
        simp only [Bool.false_eq_true, ite_false]
        cases d1 with
        | zero => exact (scoped_zero h4).elim
        | succ d2 => exact scoped_ret (fun fl s s' hr => (IH d2 (by omega)).2.1 _ _ _ _ _ _ _ _ _ he hr) h4
      · rw [hx] at h4
        simp only [ite_true]
        cases d1 with
        | zero => exact (scoped_zero h4).elim
        | succ d2 => exact scoped_ret (fun fl s s' hr => (IH d2 (by omega)).2.1 _ _ _ _ _ _ _ _ _ ht hr) h4
  | match_ sc ty arms dflt =>
    cases rest with
    | cons _ _ => simp [denB] at hd
    | nil =>
      simp only [denB] at hd
      have h1 := single_run hr
      cases d with
      | zero => exact (execStmtD_zero h1).elim
      | succ d1 =>
      rw [execStmtD_match'] at h1
      obtain ⟨_, s2, -, h3⟩ := runM_bind_inv _ _ _ _ _ _ h1
      obtain ⟨vs, s3, hs, h4⟩ := runM_bind_inv _ _ _ _ _ _ h3
      obtain ⟨cfs, s4, hcf, h5⟩ := runM_bind_inv _ _ _ _ _ _ h4
      cases d1 with
      | zero => exact (evalExprD_zero hs).elim
      | succ d2 =>
      have hB2 := (IH d2 (by omega)).2.1
      cases hty : ofTy ty with
      | none => rw [hty] at hd; simp at hd
      | some u0 =>
      rw [hty] at hd
      generalize hgd : (dflt.bind fun d => denB G k Γ d r) = gd at hd
      cases u0 with
      | list u =>
        dsimp only at hd
        cases hgs : denE G k Γ sc (.list u) with
        | none => rw [hgs] at hd; simp at hd
        | some gs =>
        cases hn : denArm G k Γ "nil" [] r arms with
        | none => rw [hgs, hn] at hd; simp at hd
        | some an =>
        cases hcn : denArm G k Γ "cons" [("head", u), ("tail", .list u)] r arms with
        | none => rw [hgs, hn, hcn] at hd; simp at hd
        | some ac =>
        rw [hgs, hn, hcn] at hd
        dsimp only at hd
        cases hpn : pickArm an gd with
        | none => rw [hpn] at hd; simp at hd
        | some fn =>
        cases hpc : pickArm ac gd with
        | none => rw [hpn, hpc] at hd; simp at hd
        | some fc =>
        rw [hpn, hpc] at hd
        simp only [Option.some.injEq] at hd
        subst hd
        rw [(IH (d2 + 1) (by omega)).1 _ _ _ _ _ _ _ _ _ hgs hs] at hcf
        cases hx : gs ρ with
        | nil =>
          rw [hx] at hcf
          obtain ⟨rfl, rfl⟩ := ctorOf_run (c := "nil") (fs := []) rfl hcf
          dsimp only at h5
          have := arm_run (x := ()) hB2 rfl hn hgd hpn ρ h5
          obtain ⟨w, rfl, hw⟩ := this
          refine ⟨w, rfl, ?_⟩
          rw [hw]
          simp [matchList, hx]
        | cons hd tl =>
          rw [hx] at hcf
          obtain ⟨rfl, rfl⟩ := ctorOf_run (c := "cons")
            (fs := [("head", enc U.M u hd), ("tail", .list (tl.map (enc U.M u)))]) rfl hcf
          dsimp only at h5
          have := arm_run (fs := [("head", u), ("tail", .list u)]) (x := (hd, tl, ())) hB2 rfl hcn hgd hpc ρ h5
          obtain ⟨w, rfl, hw⟩ := this
          refine ⟨w, rfl, ?_⟩
          rw [hw]
          simp [matchList, hx]
      | option u =>
        dsimp only at hd
        cases hgs : denE G k Γ sc (.option u) with
        | none => rw [hgs] at hd; simp at hd
        | some gs =>
        cases hn : denArm G k Γ "none" [] r arms with
        | none => rw [hgs, hn] at hd; simp at hd
        | some an =>
        cases hcn : denArm G k Γ "some" [("val", u)] r arms with
        | none => rw [hgs, hn, hcn] at hd; simp at hd
        | some ac =>
        rw [hgs, hn, hcn] at hd
        dsimp only at hd
        cases hpn : pickArm an gd with
        | none => rw [hpn] at hd; simp at hd
        | some fn =>
        cases hpc : pickArm ac gd with
        | none => rw [hpn, hpc] at hd; simp at hd
        | some fc =>
        rw [hpn, hpc] at hd
        simp only [Option.some.injEq] at hd
        subst hd
        rw [(IH (d2 + 1) (by omega)).1 _ _ _ _ _ _ _ _ _ hgs hs] at hcf
        cases hx : gs ρ with
        | none =>
          rw [hx] at hcf
          obtain ⟨rfl, rfl⟩ := ctorOf_run (c := "none") (fs := []) rfl hcf
          dsimp only at h5
          have := arm_run (x := ()) hB2 rfl hn hgd hpn ρ h5
          obtain ⟨w, rfl, hw⟩ := this
          refine ⟨w, rfl, ?_⟩
          rw [hw]
          simp [matchOpt, hx]
        | some a =>
          rw [hx] at hcf
          obtain ⟨rfl, rfl⟩ := ctorOf_run (c := "some") (fs := [("val", enc U.M u a)]) rfl hcf
          dsimp only at h5
          have := arm_run (fs := [("val", u)]) (x := (a, ())) hB2 rfl hcn hgd hpc ρ h5
          obtain ⟨w, rfl, hw⟩ := this
          refine ⟨w, rfl, ?_⟩
          rw [hw]
          simp [matchOpt, hx]
      | user n =>
        dsimp only at hd
        cases hD : U.D n with
        | none => rw [hD] at hd; simp at hd
        | some dd =>
        rw [hD] at hd
        dsimp only at hd
        cases hgs : denE G k Γ sc (.user n) with
        | none => rw [hgs] at hd; simp at hd
        | some gs =>
        cases hga : armsFor (fun c => denArm G k Γ c.name c.fields r arms) gd dd.ctors with
        | none => rw [hgs, hga] at hd; simp at hd
        | some ga =>
        rw [hgs, hga] at hd
        simp only [Option.some.injEq] at hd
        subst hd
        rw [(IH (d2 + 1) (by omega)).1 _ _ _ _ _ _ _ _ _ hgs hs] at hcf
        have hel := (univ_ok hU hD).2.1 (gs ρ) _ (ga ρ)
        obtain ⟨ci, hmem, x, an, fsel, han, hpick, hres, hmk⟩ := armsFor_elim dd.ctors ga ρ hga hel
        rw [hmk, (allL_mem (univ_ok hU hD).1 hmem) x] at hcf
        obtain ⟨rfl, rfl⟩ := ctorOf_run (c := ci.name) (fs := encFields U.M ci.fields x) rfl hcf
        dsimp only at h5
        obtain ⟨w, rfl, hw⟩ := arm_run (x := x) hB2 rfl han hgd hpick ρ h5
        refine ⟨w, rfl, ?_⟩
        rw [hw]
        dsimp only
        rw [hres]
      | nat | int | bool | string | unit | prod _ _ | fixed _ | array _ | float | char | hmap _ _ | hset _ =>
        simp at hd
  | declare n ty =>
    match rest, hd, hr with
    | [], hd, _ => simp [denB] at hd
    | [_], hd, _ => simp [denB] at hd
    | st :: st3 :: rest3, hd, hr =>
      simp only [denB] at hd
      cases hu : ofTy ty with
      | none => rw [hu] at hd; simp at hd
      | some u =>
      rw [hu] at hd
      dsimp only at hd
      cases hv : denV G k Γ n [st] u with
      | none => rw [hv] at hd; simp at hd
      | some gv =>
      cases hr2 : denB G k ((n, u) :: Γ) (st3 :: rest3) r with
      | none => rw [hv, hr2] at hd; simp at hd
      | some gr =>
      rw [hv, hr2] at hd
      simp only [Option.some.injEq] at hd
      subst hd
      cases d with
      | zero =>
        simp only [execBlockD] at hr
        obtain ⟨fl0, s1, h1, -⟩ := runM_bind_inv _ _ _ _ _ _ hr
        exact (execStmtD_zero h1).elim
      | succ d1 =>
      simp only [execBlockD] at hr
      obtain ⟨fl0, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ hr
      simp only [execStmtD] at h1
      obtain ⟨_, s2, -, h3⟩ := runM_bind_inv _ _ _ _ _ _ h1
      obtain ⟨rfl, rfl⟩ := runM_pure_ok' h3
      cases d1 with
      | zero =>
        simp only [execBlockD] at h2
        obtain ⟨fl1, s3, h4, -⟩ := runM_bind_inv _ _ _ _ _ _ h2
        exact (execStmtD_zero h4).elim
      | succ d2 =>
      simp only [execBlockD] at h2
      obtain ⟨fl1, s3, h4, h5⟩ := runM_bind_inv _ _ _ _ _ _ h2
      have hfl := V_sound (d2 + 2) (fun j hj => (IH j (by omega)).1) _ _ _ _ _ _ ρ _ _ _ hv
        (single_of_stmt h4)
      subst hfl
      exact (IH (d2 + 1) (by omega)).2.1 _ ((n, u) :: Γ) _ _ _ (gv ρ, ρ) _ _ _ hr2 h5
  | var_ _ _ _ | assign _ | loop _ | continue_ | unreachable_ =>
    simp [denB] at hd


/-! ## The call step -/

theorem try_ok {α : Type} {x : EvalM α} {hdl : Fault → EvalM α} {p : Program} {s : EvalState}
    {r : α × EvalState} (h : runM (tryCatch x hdl) p s = .ok r)
    (hh : ∀ e, ∀ r', runM (hdl e) p s ≠ .ok r') : runM x p s = .ok r := by
  cases hx : runM x p s with
  | ok r0 => rw [runM_try_ok _ _ _ _ _ hx] at h; rw [h]
  | error e => rw [runM_try_error _ _ _ _ _ hx] at h; exact absurd h (hh e r)

theorem C_step {p : Program} {G : Fns U} {d : Nat} (IH : ∀ j ≤ d, Sound p G j) :
    SoundC p G (d + 1) := by
  intro dec sem x s s' v hok hr
  obtain ⟨g', hden, hfn⟩ := hok
  obtain ⟨ps, r, fn⟩ := sem
  simp only at hden hfn x ⊢
  unfold denFn at hden
  cases hΓ : ofParams dec.params with
  | none => rw [hΓ] at hden; simp at hden
  | some Γ =>
  rw [hΓ] at hden
  dsimp only at hden
  by_cases hps : Γ.map Prod.snd = ps
  · subst hps
    simp only [dite_true] at hden
    by_cases hret : ofTy dec.ret = some r
    · simp only [hret, ite_true] at hden
      cases hb : denB G denDepth Γ dec.body r with
      | none => rw [hb] at hden; simp at hden
      | some gb =>
        rw [hb] at hden
        simp only [Option.map_some, Option.some.injEq] at hden
        subst hden
        rw [hfn x]
        simp only [cast_eq]
        simp only [callFnD] at hr
        obtain ⟨_, s1, -, h2⟩ := runM_bind_inv _ _ _ _ _ _ hr
        have hlen := ofParams_length dec.params Γ hΓ x
        have hne : (dec.params.length != (encs U.M (Γ.map Prod.snd) x).length) = false := by
          simp [hlen]
        rw [hne] at h2
        simp only [Bool.false_eq_true, ite_false] at h2
        have h5 := try_ok h2 (fun e r' h => by cases h)
        rw [ofParams_env _ (fun _ _ _ => rfl) dec.params Γ hΓ x] at h5
        cases d with
        | zero => simp only [runBodyD, depthExhausted] at h5; exact (runM_failWith_ne h5).elim
        | succ d1 =>
          simp only [runBodyD] at h5
          obtain ⟨fl, s3, h6, h7⟩ := runM_bind_inv _ _ _ _ _ _ h5
          obtain ⟨w, rfl, hw⟩ := (IH d1 (by omega)).2.1 _ _ _ _ _ _ _ _ _ hb h6
          obtain ⟨rfl, -⟩ := runM_pure_ok' h7
          exact coerce_of_coerceS hret hw
    · simp [hret] at hden
  · simp [hps] at hden

/-! ## The induction -/

theorem sound_zero (p : Program) (G : Fns U) : Sound p G 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro k Γ e t g ρ s s' v _ hr
    exact (evalExprD_zero hr).elim
  · intro k Γ b r g ρ s s' fl hd hr
    cases b with
    | nil => cases k <;> simp [denB] at hd
    | cons st rest =>
      simp only [execBlockD, depthExhausted] at hr
      exact (runM_failWith_ne hr).elim
  · intro dec sem x s s' v _ hr
    simp only [callFnD, depthExhausted] at hr
    exact (runM_failWith_ne hr).elim

/-- **The denotation is what the evaluator computes**, at every depth, for
every part of `G`. -/
theorem sound_upto {p : Program} {G : Fns U} (hG : GOk p G) :
    ∀ d, ∀ j ≤ d, ∀ G', Sub G' G → Sound p G' j := by
  intro d
  induction d with
  | zero =>
    intro j hj G' _
    have : j = 0 := by omega
    subst this
    exact sound_zero p G'
  | succ d ih =>
    intro j hj G' hsub
    by_cases hjd : j ≤ d
    · exact ih j hjd G' hsub
    · have : j = d + 1 := by omega
      subst this
      have ih' : ∀ j ≤ d, Sound p G' j := fun j hj => ih j hj G' hsub
      have hcall : ∀ fn sem, G' fn = some sem → ∃ dec, p.fns[fn]? = some dec ∧
          ∃ G'', FnOk G'' dec.params dec.ret dec.body sem ∧ SoundC p G'' d := by
        intro fn sem h
        obtain ⟨dec, hdec, G'', hsub', hok⟩ := hG.2 fn sem (hsub fn sem h)
        exact ⟨dec, hdec, G'', hok, (ih d (Nat.le_refl d) G'' hsub').2.2⟩
      exact ⟨E_step hG.1 hcall (ih' d (Nat.le_refl d)).1 (fun j hj => (ih' j hj).2.1), B_step hG.1 ih', C_step ih'⟩

theorem sound {p : Program} {G : Fns U} (hG : GOk p G) (d : Nat) {G' : Fns U} (hsub : Sub G' G) :
    Sound p G' d :=
  sound_upto hG d d (Nat.le_refl d) G' hsub

/-- **Link 1, once for every program**: on a program that agrees with `G`, a
call of a function `G` gives the meaning `sem` that returns a value on encoded
arguments returns the encoding of `sem.fn`'s value. -/
theorem evalCall_den {p : Program} {G : Fns U} (hG : GOk p G) {f : Name} {sem : FnSem U}
    (hf : G f = some sem) (x : Ts U.M sem.ps) (fuel : Nat) {v : Val}
    (h : evalCall p f (encs U.M sem.ps x) fuel = .ok v) : v = enc U.M sem.r (sem.fn x) := by
  obtain ⟨dec, hdec, G', hsub, hok⟩ := hG.2 f sem hf
  unfold evalCall at h
  rw [hdec] at h
  dsimp only at h
  split at h
  · rename_i r hr
    cases h
    exact (sound hG _ hsub).2.2 dec sem x _ _ _ hok hr
  · cases h

end

end Correctness.Transcription

/-- info: 'Correctness.Transcription.evalCall_den' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Correctness.Transcription.evalCall_den
