import Correctness.Target.Py.Sem
import Correctness.Target.Py.Kinds
import Correctness.Target.Rust.Check

/-!
# The Python tree checker is sound against the IR evaluator

`chkFn sig pf d = true` (Leanto/Backend/PyCheck.lean) means the tree `pf` and the
IR declaration `d` are the same program up to Python's spelling, and that the
conversions the IR makes where it binds a value (`Eval.coerce`), which Python does
not make, have nothing to do. This file proves what that buys: run from the same
state and at the same depth, the Python evaluator (`Sem.lean`) and the IR evaluator
do exactly the same thing, value, faults, fuel and heap included, on arguments that
are of their parameters' kinds (as every IR value converted to its type is,
`kv_coerce`).

The induction is the Go proof's (Correctness/Target/Go/Check.lean), with an
invariant: every variable of the environment has the kind the checker gave it
(`EnvK`), and what the IR computes is of the kind the checker checked it at (`KRes`,
`FRes`: facts about the IR evaluator alone, since the two evaluators agree).
-/

namespace Correctness.Target.Py

open Leanto.IR Leanto.IR.Eval Leanto.Backend.Python Leanto.Backend.Python.Ast Correctness.Eval
open Leanto.Backend.Rust.Ast (tyEq tysEq litEq paramsEq)
open Correctness.Target.Rust (FA tryCatch_congr mapM_congr tyEq_eq litEq_eq find_rel ictor execStmtD_match params_eq paramsEq_eq)
open Lean (Name)

/-! ## Plumbing -/

/-- What every result of an action satisfies. -/
def Post {α : Type} (m : EvalM α) (p : Program) (Q : α → Prop) : Prop :=
  ∀ s a s', runM m p s = .ok (a, s') → Q a

theorem bind_congr_on {α β : Type} {x y : EvalM α} {f g : α → EvalM β} {p : Program} {P : α → Prop}
    (hx : x.run p = y.run p) (hP : Post y p P) (hf : ∀ a, P a → (f a).run p = (g a).run p) :
    (x >>= f).run p = (y >>= g).run p := by
  funext s
  show runM (x >>= f) p s = runM (y >>= g) p s
  unfold runM
  rw [bind_run_eq, bind_run_eq]
  have hx' : (x.run p).run s = (y.run p).run s := by rw [hx]
  rw [hx']
  cases h : (y.run p).run s with
  | error e => rfl
  | ok r =>
    obtain ⟨a, s1⟩ := r
    simp only
    rw [hf a (hP s a s1 h)]

theorem Post.bind {α β : Type} {x : EvalM α} {f : α → EvalM β} {p : Program} {P : α → Prop} {Q : β → Prop}
    (hx : Post x p P) (hf : ∀ a, P a → Post (f a) p Q) : Post (x >>= f) p Q := by
  intro s b s2 h
  obtain ⟨a, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  exact hf a (hx s a s1 h1) s1 b s2 h2

theorem Post.pure {α : Type} {a : α} {p : Program} {Q : α → Prop} (h : Q a) : Post (Pure.pure a : EvalM α) p Q := by
  intro s b s' hr
  obtain ⟨rfl, -⟩ := runM_pure_ok' hr
  exact h

theorem Post.true {α : Type} (m : EvalM α) (p : Program) : Post m p (fun _ => True) := fun _ _ _ _ => trivial

theorem Post.failWith {α : Type} {msg : String} {p : Program} {Q : α → Prop} : Post (failWith msg : EvalM α) p Q :=
  fun _ _ _ h => (runM_failWith_ne h).elim

theorem Post.throw {α : Type} {e : Fault} {p : Program} {Q : α → Prop} : Post (throw e : EvalM α) p Q :=
  fun _ _ _ h => (runM_throw_ne h).elim

/-! ## Kinds of what the IR computes -/

/-- The flows of a checked block: environments of their kinds, a result of the
function's result type's kind. -/
def FK (cx : PCx) : Flow → Prop
  | .next e => EnvK cx.kind e
  | .cont e => EnvK cx.kind e
  | .ret v => KV (tyKind cx.ret) v

/-- The checker's signatures are `sig`, those of the functions with checked trees (`Valid`). -/
def CxOk (cx : PCx) (sig : Name → Option (List Ty × Ty)) : Prop := cx.sig = sig


theorem lookupVar_ok {env : Env} {n : String} {p : Program} {s s' : EvalState} {v : Val}
    (h : runM (lookupVar env n) p s = .ok (v, s')) : env.lookup n = some v := by
  unfold lookupVar at h
  cases hl : env.lookup n with
  | none => rw [hl] at h; exact (runM_failWith_ne h).elim
  | some w =>
    rw [hl] at h
    cases w <;> dsimp only at h <;> first
      | exact (runM_failWith_ne h).elim
      | (obtain ⟨rfl, -⟩ := runM_pure_ok' h; rfl)

theorem kres_var {Γ : String → Kind} {env : Env} (henv : EnvK Γ env) (n : String) (p : Program) :
    KRes (Γ n) (lookupVar env n) p := fun _ _ _ h => henv.lookup (lookupVar_ok h)

theorem kv_rec {k : Kind} (hk : k.weak = true) (ty : Name) (c : String) (fs : List (String × Val)) :
    KV k (.rec_ ty c fs) := by
  cases k <;> simp_all [KV, Kind.weak]

theorem kv_fn {k : Kind} (hk : k.weak = true) (ps : List (String × Ty)) (r : Ty) (b : List Stmt) (env : Env) :
    KV k (.fn ps r b env) := by
  cases k <;> simp_all [KV, Kind.weak]

/-- What every result of a function's body satisfies, its call's results satisfy. -/
theorem post_callFnD {d : Nat} {dec : FnDecl} {vs : List Val} {p : Program} {Q : Val → Prop}
    (h : Post (runBodyD d ((dec.params.zip vs).map fun ((n, t), v) => (n, coerce t v)) dec.ret dec.body) p Q) :
    Post (callFnD (d + 1) dec vs) p Q := by
  intro s v s' hr
  simp only [callFnD] at hr
  obtain ⟨_, s1, -, h1⟩ := runM_bind_inv _ _ _ _ _ _ hr
  split at h1
  · obtain ⟨_, s2, h2, -⟩ := runM_bind_inv _ _ _ _ _ _ h1
    exact (runM_failWith_ne h2).elim
  · exact h _ _ _ (Correctness.Target.TS.runM_try_inv h1 (fun _ _ _ he => runM_throw_ne he))

/-- Parameters bound to converted arguments are bound to the arguments, converted. -/
theorem zip_coerce_idem : ∀ (ps : List (String × Ty)) (vs : List Val),
    (ps.zip (List.zipWith coerce (ps.map (·.2)) vs)).map (fun ((n, t), v) => (n, coerce t v)) =
      (ps.zip vs).map (fun ((n, t), v) => (n, coerce t v))
  | [], _ => rfl
  | _ :: _, [] => rfl
  | (n, t) :: ps, v :: vs => by
    simp only [List.map_cons, List.zipWith_cons_cons, List.zip_cons_cons, coerce_idem]
    rw [zip_coerce_idem ps vs]

/-- The IR's call of converted arguments is its call of the arguments. -/
theorem callFnD_coerce (d : Nat) (dec : FnDecl) (vs : List Val)
    (hl : dec.params.length = vs.length) :
    callFnD d dec (List.zipWith coerce (dec.params.map (·.2)) vs) = callFnD d dec vs := by
  cases d with
  | zero => rfl
  | succ d =>
    have hl' : (List.zipWith coerce (dec.params.map (·.2)) vs).length = vs.length := by
      simp [List.length_zipWith, hl]
    simp only [callFnD, hl', zip_coerce_idem]

/-! ## The induction on the depth index -/

/-- The trees are the program's functions', checked against the signatures `sig`, and
every function `sig` names has one. -/
def Valid (gp : PP) (p : Program) (sig : Name → Option (List Ty × Ty)) : Prop :=
  (∀ f pf, gp f = some pf → ∃ dec, p.fns[f]? = some dec ∧ chkFn sig pf dec = true) ∧
  (∀ f ts r, sig f = some (ts, r) → ∃ pf dec, gp f = some pf ∧ p.fns[f]? = some dec ∧
    dec.params.map (·.2) = ts ∧ dec.ret = r)

/-- What the checked tree of a function does, at depth `d`: what the IR does. -/
def Sound (gp : PP) (p : Program) (sig : Name → Option (List Ty × Ty)) (d : Nat) : Prop :=
  (∀ cx env k r e, CxOk cx sig → EnvK cx.kind env → chkE cx k r e = true →
    (evalPE gp d env r).run p = (evalExprD d env e).run p ∧ KRes k (evalExprD d env e) p) ∧
  (∀ cx env s st, CxOk cx sig → EnvK cx.kind env → chkS cx s st = true →
    (execStmtP gp d env s).run p = (execStmtD d env st).run p ∧ Post (execStmtD d env st) p (FK cx)) ∧
  (∀ cx env b sts, CxOk cx sig → EnvK cx.kind env → chkB cx b sts = true →
    (execBlockP gp d env b).run p = (execBlockD d env sts).run p ∧ Post (execBlockD d env sts) p (FK cx)) ∧
  (∀ cx outer inner b sts, CxOk cx sig → EnvK cx.kind inner → chkB cx b sts = true →
    (scopedBlockP gp d outer inner b).run p = (scopedBlockD d outer inner sts).run p ∧
      Post (scopedBlockD d outer inner sts) p (FK cx)) ∧
  (∀ cx env b sts, CxOk cx sig → EnvK cx.kind env → chkB cx b sts = true →
    (runBodyP gp d env cx.ret b).run p = (runBodyD d env cx.ret sts).run p ∧
      Post (runBodyD d env cx.ret sts) p (KV (tyKind cx.ret))) ∧
  (∀ pf dec vs, chkFn sig pf dec = true →
    FA (fun (t : Ty) v => KV (tyKind t) v) (dec.params.map (·.2)) vs →
    (callP gp d pf vs).run p = (callFnD d dec vs).run p ∧ Post (callFnD d dec vs) p (KV (tyKind dec.ret))) ∧
  (∀ cx outer b sts, CxOk cx sig → EnvK cx.kind outer → chkB cx b sts = true →
    (runLoopP gp d outer b).run p = (runLoopD d outer sts).run p ∧ Post (runLoopD d outer sts) p (FK cx))


/-! ## Arguments -/

/-- The IR's arguments, each converted to its parameter's type. -/
def evalArgsC (d : Nat) (env : Env) : List Ty → List Expr → EvalM (List Val)
  | t :: ts, e :: es => do
    let v ← evalExprD d env e
    let vs ← evalArgsC d env ts es
    pure (coerce t v :: vs)
  | _, _ => pure []

theorem evalArgsC_eq (d : Nat) (env : Env) (p : Program) :
    ∀ (ts : List Ty) (es : List Expr), ts.length = es.length →
      (evalArgsC d env ts es).run p =
        (do let vs ← es.mapM (evalExprD d env); pure (List.zipWith coerce ts vs)).run p
  | [], [], _ => rfl
  | t :: ts, e :: es, hl => by
    simp only [evalArgsC, List.mapM_cons, bind_assoc, pure_bind]
    apply Rust.bind_congr rfl
    intro v
    have := evalArgsC_eq d env p ts es (by simpa using hl)
    rw [show (do let vs ← evalArgsC d env ts es; pure (coerce t v :: vs) : EvalM (List Val)) =
      (evalArgsC d env ts es >>= fun vs => pure (coerce t v :: vs)) from rfl]
    apply Eq.trans (Rust.bind_congr this (fun _ => rfl))
    simp only [bind_assoc, pure_bind, List.zipWith_cons_cons]
  | [], _ :: _, hl | _ :: _, [], hl => by simp at hl

theorem post_mapM_length {d : Nat} {env : Env} {p : Program} (es : List Expr) :
    Post (es.mapM (evalExprD d env)) p (fun vs => vs.length = es.length) := by
  induction es with
  | nil => exact Post.pure rfl
  | cons e es ih =>
    simp only [List.mapM_cons]
    exact Post.bind (Post.true _ _) fun v _ => Post.bind ih fun vs hvs => Post.pure (by simp [hvs])

section steps
variable {gp : PP} {p : Program} {sig : Name → Option (List Ty × Ty)} {d : Nat}

/-- The expressions of one depth: what `Sound`'s first clause says. -/
abbrev SoundE (gp : PP) (p : Program) (sig : Name → Option (List Ty × Ty)) (d : Nat) : Prop :=
  ∀ cx env k r e, CxOk cx sig → EnvK cx.kind env → chkE cx k r e = true →
    (evalPE gp d env r).run p = (evalExprD d env e).run p ∧ KRes k (evalExprD d env e) p

theorem argsK_sound (hE : SoundE gp p sig d) {cx : PCx} {env : Env} (hcx : CxOk cx sig) (henv : EnvK cx.kind env) :
    ∀ (ks : List Kind) (rs : List PExpr) (es : List Expr), chkEsK cx ks rs es = true →
      (rs.mapM (evalPE gp d env)).run p = (es.mapM (evalExprD d env)).run p ∧
        Post (es.mapM (evalExprD d env)) p (FA KV ks)
  | [], [], [], _ => ⟨rfl, Post.pure .nil⟩
  | k :: ks, r :: rs, e :: es, h => by
    simp only [chkEsK, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := hE cx env k r e hcx henv h.1
    obtain ⟨h3, h4⟩ := argsK_sound hE hcx henv ks rs es h.2
    simp only [List.mapM_cons]
    refine ⟨Rust.bind_congr h1 fun v => Rust.bind_congr h3 fun vs => rfl, ?_⟩
    exact Post.bind h2 fun v hv => Post.bind h4 fun vs hvs => Post.pure (.cons hv hvs)
  | [], [], _ :: _, h | [], _ :: _, _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by
    simp [chkEsK] at h

/-- A bound value, converted to its type, is of its type's kind. -/
theorem bound_kv (hE : SoundE gp p sig d) {cx : PCx} {env : Env} (hcx : CxOk cx sig) (henv : EnvK cx.kind env)
    {t : Ty} {r : PExpr} {e : Expr} (h : chkBound cx t r e = true) :
    Post (evalExprD d env e) p (fun v => KV (tyKind t) (coerce t v)) := by
  cases r
  case coerce t' sp r =>
    simp only [chkBound, Bool.and_eq_true] at h
    exact fun s v s' hr => kv_coerce ((hE cx env _ r e hcx henv h.2).2 s v s' hr)
  all_goals
    have h' := (by simpa [chkBound] using h : chkE cx (tyKind t) _ e = true)
    exact fun s v s' hr => by
      have hv := (hE cx env _ _ e hcx henv h').2 s v s' hr
      show KV (tyKind t) (coerce t v); rw [coerce_of_kv hv]; exact hv

theorem bound_sound (hE : SoundE gp p sig d) {cx : PCx} {env : Env} (hcx : CxOk cx sig) (henv : EnvK cx.kind env)
    {t : Ty} {r : PExpr} {e : Expr} (h : chkBound cx t r e = true) :
    (boundP (evalPE gp d env) r).run p = (do let v ← evalExprD d env e; pure (coerce t v)).run p := by
  cases r
  case coerce t' sp r =>
    simp only [chkBound, Bool.and_eq_true] at h
    obtain ⟨ht, h1⟩ := h
    have ht := tyEq_eq _ _ ht
    subst ht
    exact Rust.bind_congr (hE cx env _ r e hcx henv h1).1 fun v => rfl
  all_goals
    have h' := (by simpa [chkBound] using h : chkE cx (tyKind t) _ e = true)
    obtain ⟨h2, h3⟩ := hE cx env _ _ e hcx henv h'
    simp only [boundP]
    rw [h2]
    conv => lhs; rw [← bind_pure (evalExprD d env e)]
    exact bind_congr_on (P := KV (tyKind t)) rfl h3 fun v hv => by rw [coerce_of_kv hv]

theorem args_sound (hE : SoundE gp p sig d) {cx : PCx} {env : Env} (hcx : CxOk cx sig) (henv : EnvK cx.kind env) :
    ∀ (ts : List Ty) (rs : List PExpr) (es : List Expr), chkArgs cx ts rs es = true →
      (rs.mapM (boundP (evalPE gp d env))).run p = (evalArgsC d env ts es).run p ∧ ts.length = es.length
  | [], [], [], _ => ⟨rfl, rfl⟩
  | t :: ts, r :: rs, e :: es, h => by
    rw [chkArgs_cons, Bool.and_eq_true] at h
    have h1 := bound_sound hE hcx henv h.1
    obtain ⟨h3, hl⟩ := args_sound hE hcx henv ts rs es h.2
    refine ⟨?_, by simp [hl]⟩
    simp only [List.mapM_cons, evalArgsC]
    apply Eq.trans (Rust.bind_congr h1 fun v => Rust.bind_congr h3 fun vs => rfl)
    simp only [bind_assoc, pure_bind]
  | [], [], _ :: _, h | [], _ :: _, _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by
    simp [chkArgs] at h

/-- The arguments of a checked call, converted to their parameters' types, are of
their kinds. -/
theorem args_post (hE : SoundE gp p sig d) {cx : PCx} {env : Env} (hcx : CxOk cx sig) (henv : EnvK cx.kind env) :
    ∀ (ts : List Ty) (rs : List PExpr) (es : List Expr), chkArgs cx ts rs es = true →
      Post (es.mapM (evalExprD d env)) p (FA (fun (t : Ty) v => KV (tyKind t) (coerce t v)) ts)
  | [], [], [], _ => Post.pure .nil
  | t :: ts, r :: rs, e :: es, h => by
    rw [chkArgs_cons, Bool.and_eq_true] at h
    simp only [List.mapM_cons]
    exact Post.bind (bound_kv hE hcx henv h.1) fun v hv =>
      Post.bind (args_post hE hcx henv ts rs es h.2) fun vs hvs => Post.pure (.cons hv hvs)
  | [], [], _ :: _, h | [], _ :: _, _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by
    simp [chkArgs] at h

theorem fa_zipWith_of : ∀ {ts : List Ty} {vs : List Val},
    FA (fun (t : Ty) v => KV (tyKind t) (coerce t v)) ts vs →
    FA (fun (t : Ty) v => KV (tyKind t) v) ts (List.zipWith coerce ts vs)
  | _, _, .nil => .nil
  | _, _, .cons hv h => .cons hv (fa_zipWith_of h)

theorem chkFs_FA (cx : PCx) : ∀ (fs : List PField) (es : List (String × Expr)), chkFs cx fs es = true →
    FA (fun (t : PField) (u : String × Expr) => (match t with | .mk f r => f = u.1 ∧ chkE cx .any r u.2 = true)) fs es
  | [], [], _ => .nil
  | .mk f r :: fs, (n, e) :: es, h => by
    simp only [chkFs, Bool.and_eq_true] at h
    exact .cons ⟨by simpa using h.1.1, h.1.2⟩ (chkFs_FA cx fs es h.2)
  | [], _ :: _, h | _ :: _, [], h => by simp [chkFs] at h

theorem chkAssign_FA (cx : PCx) : ∀ (ts : List PAssign) (us : List (String × Expr)), chkAssign cx ts us = true →
    FA (fun (t : PAssign) (u : String × Expr) => t.x = u.1 ∧ chkE cx (cx.kind t.x) t.e u.2 = true) ts us
  | [], [], _ => .nil
  | .mk x i r :: ts, (n, e) :: us, h => by
    simp only [chkAssign, Bool.and_eq_true] at h
    exact .cons ⟨by simpa [PAssign.x] using h.1.1, by simpa [PAssign.e, PAssign.x] using h.1.2⟩ (chkAssign_FA cx ts us h.2)
  | [], _ :: _, h | _ :: _, [], h => by simp [chkAssign] at h

theorem chkArms_FA (cx : PCx) (sk : Kind) : ∀ (rs : List PArm) (es : List Arm), chkArms cx sk rs es = true →
    FA (fun (a : PArm) (b : Arm) => match a, b with
      | .mk c bs _ _ body, .mk c' bs' body' =>
        c = c' ∧ bs = bs' ∧ bs.all (fun (f, l) => cx.kind l == .any ||
          (sk == .lst && c == "cons" && f == "tail" && cx.kind l == .lst)) = true ∧
          chkB cx body body' = true) rs es
  | [], [], _ => .nil
  | .mk c bs pat pre b :: rs, .mk c' bs' b' :: es, h => by
    simp only [chkArms, Bool.and_eq_true, beq_iff_eq] at h
    exact .cons ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2⟩ (chkArms_FA cx sk rs es h.2)
  | [], _ :: _, h | _ :: _, [], h => by simp [chkArms] at h

/-- The values an assignment computes are of their targets' kinds. -/
theorem assigns_post (hE : SoundE gp p sig d) {cx : PCx} {env : Env} (hcx : CxOk cx sig) (henv : EnvK cx.kind env) :
    ∀ {ts : List PAssign} {us : List (String × Expr)},
      FA (fun (t : PAssign) (u : String × Expr) => t.x = u.1 ∧ chkE cx (cx.kind t.x) t.e u.2 = true) ts us →
      Post (us.mapM fun (n, e) => do pure (n, ← evalExprD d env e)) p
        (fun vs => FA (fun (_ : Unit) (nv : String × Val) => KV (cx.kind nv.1) nv.2) (vs.map fun _ => ()) vs)
  | _, _, .nil => Post.pure .nil
  | t :: ts, (n, e) :: us, .cons ⟨hx, he⟩ hrest => by
    simp only [List.mapM_cons]
    simp only at hx
    subst hx
    refine Post.bind (Post.bind (hE _ _ _ _ _ hcx henv he).2 fun v hv =>
      Post.pure (Q := fun (nv : String × Val) => nv.1 = t.x ∧ KV (cx.kind t.x) nv.2) ⟨rfl, hv⟩) ?_
    rintro ⟨n', v⟩ ⟨rfl, hv⟩
    exact Post.bind (assigns_post hE hcx henv hrest) fun vs hvs => Post.pure (.cons hv hvs)

theorem primArgs_and {k : Kind} {n : Nat} {ks : List Kind} (h : primArgs .bool_and k n = some ks) : k = .any := by
  cases k <;> first | rfl | (simp only [primArgs, alwaysList, alwaysArray, seqPos] at h; simp at h)

theorem primArgs_or {k : Kind} {n : Nat} {ks : List Kind} (h : primArgs .bool_or k n = some ks) : k = .any := by
  cases k <;> first | rfl | (simp only [primArgs, alwaysList, alwaysArray, seqPos] at h; simp at h)

theorem evalPE_prim_gen (gp : PP) (d : Nat) (env : Env) (op : Prim) (form) (ak) (args : List PExpr)
    (h1 : ∀ a b, ¬ (op = .bool_and ∧ args = [a, b]))
    (h2 : ∀ a b, ¬ (op = .bool_or ∧ args = [a, b])) :
    evalPE gp (d+1) env (.prim op form ak args) = (do
      let vs ← args.mapM (evalPE gp d env)
      evalPrim (applyValD d) op vs) := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩
  · (rw [evalPE]; all_goals (try (intro _ _ _ hb; simp at hb)))
  · (rw [evalPE]; all_goals (try (intro _ _ _ hb; simp at hb)))
  · cases op <;> first | (rw [evalPE]; all_goals (try (intro _ _ ha _; cases ha)); done) | exact absurd ⟨rfl, rfl⟩ (h1 a b) | exact absurd ⟨rfl, rfl⟩ (h2 a b)
  · (rw [evalPE]; all_goals (try (intro _ _ _ hb; simp at hb)))

theorem sigsOf_some {p : Program} {f : Name} {ts : List Ty} {r : Ty} (h : sigsOf p.fns f = some (ts, r)) :
    ∃ dec, p.fns[f]? = some dec ∧ dec.params.map (·.2) = ts ∧ dec.ret = r := by
  unfold sigsOf at h
  cases hd : p.fns[f]? with
  | none => simp [hd] at h
  | some dec =>
    simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨dec, rfl, h.1, h.2⟩

theorem E_step (hv : Valid gp p sig) (IH : Sound gp p sig d) : SoundE gp p sig (d + 1) := by
  obtain ⟨hE, hS, hB, hSc, hBo, hCa, hLo⟩ := IH
  intro cx env k r e hcx henv h'
  cases r with
  | var x id =>
    cases e <;> simp [chkE] at h'
    obtain ⟨rfl, hk⟩ := h'
    refine ⟨by simp [evalPE, evalExprD], ?_⟩
    intro s v s' hr
    simp only [evalExprD] at hr
    exact KV.mono hk (kres_var henv _ p s v s' hr)
  | lit l sp =>
    cases e <;> simp [chkE] at h'
    obtain ⟨hl, hk⟩ := h'
    have := litEq_eq _ _ hl
    subst this
    refine ⟨by simp [evalPE, evalExprD], ?_⟩
    intro s v s' hr
    simp only [evalExprD] at hr
    obtain ⟨rfl, -⟩ := runM_pure_ok' hr
    exact kv_lit hk
  | field r1 f sp =>
    cases e <;> simp [chkE] at h'
    rename_i e1 g
    obtain ⟨⟨rfl, rfl⟩, h1⟩ := h'
    refine ⟨?_, KRes.any _ _⟩
    simp only [evalPE, evalExprD]
    apply Rust.bind_congr (hE _ _ _ _ _ hcx henv h1).1
    intro v; rfl
  | prim op form ak args =>
    cases e <;> simp only [chkE, Bool.false_eq_true] at h'
    rename_i op' bs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
    obtain ⟨rfl, h1⟩ := h'
    cases hpa : primArgs op k args.length with
    | none => simp [hpa] at h1
    | some ks0 =>
    simp only [hpa] at h1
    cases hm : meets ks0 (ak.map akKind) with
    | none => simp [hm] at h1
    | some ks =>
    simp only [hm] at h1
    have hfa := argsK_sound hE hcx henv ks args bs h1
    have hlen : args.length = bs.length := by
      have := Correctness.Target.Py.chkEsK_toIR cx ks args bs h1
      rw [← this]; simp [toIREs_length]
    by_cases hA : ∃ a b, op = .bool_and ∧ args = [a, b]
    · obtain ⟨a, b, rfl, rfl⟩ := hA
      have hk := primArgs_and hpa
      subst hk
      rcases ks with _ | ⟨ka, _ | ⟨kb, _ | _⟩⟩ <;> rcases bs with _ | ⟨a', _ | ⟨b', _ | _⟩⟩ <;>
        simp only [chkEsK, Bool.false_eq_true, Bool.and_true, Bool.and_false, Bool.and_eq_true] at h1
      refine ⟨?_, KRes.any _ _⟩
      simp only [evalPE, evalExprD]
      apply Rust.bind_congr (hE cx env _ a a' hcx henv h1.1).1
      intro v
      apply Rust.bind_congr rfl
      intro c
      cases c
      · rfl
      · simp only [↓reduceIte]
        apply Rust.bind_congr (hE cx env _ b b' hcx henv h1.2).1
        intro w; rfl
    by_cases hO : ∃ a b, op = .bool_or ∧ args = [a, b]
    · obtain ⟨a, b, rfl, rfl⟩ := hO
      have hk := primArgs_or hpa
      subst hk
      rcases ks with _ | ⟨ka, _ | ⟨kb, _ | _⟩⟩ <;> rcases bs with _ | ⟨a', _ | ⟨b', _ | _⟩⟩ <;>
        simp only [chkEsK, Bool.false_eq_true, Bool.and_true, Bool.and_false, Bool.and_eq_true] at h1
      refine ⟨?_, KRes.any _ _⟩
      simp only [evalPE, evalExprD]
      apply Rust.bind_congr (hE cx env _ a a' hcx henv h1.1).1
      intro v
      apply Rust.bind_congr rfl
      intro c
      cases c
      · simp only [Bool.false_eq_true, ↓reduceIte]
        apply Rust.bind_congr (hE cx env _ b b' hcx henv h1.2).1
        intro w; rfl
      · rfl
    have hbs : ∀ a b, ¬ (op = .bool_and ∧ bs = [a, b]) := by
      rintro a b ⟨rfl, rfl⟩
      rcases args with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp at hlen
      exact hA ⟨x, y, rfl, rfl⟩
    have hbs' : ∀ a b, ¬ (op = .bool_or ∧ bs = [a, b]) := by
      rintro a b ⟨rfl, rfl⟩
      rcases args with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp at hlen
      exact hO ⟨x, y, rfl, rfl⟩
    rw [evalPE_prim_gen _ _ _ _ _ _ _ (fun a b h => hA ⟨a, b, h⟩) (fun a b h => hO ⟨a, b, h⟩),
      Rust.evalExprD_prim_gen _ _ _ _ hbs hbs']
    refine ⟨Rust.bind_congr hfa.1 fun vs => rfl, ?_⟩
    exact Post.bind hfa.2 fun vs hvs => fun s v s' hr => prim_kv hpa (fa_meets_left hm hvs) hr
  | call f sp args =>
    cases e <;> simp only [chkE, Bool.false_eq_true] at h'
    rename_i g bs
    simp only [Bool.and_eq_true, beq_iff_eq] at h'
    obtain ⟨rfl, h1⟩ := h'
    cases hsig : cx.sig f with
    | none => simp [hsig] at h1
    | some pr =>
    obtain ⟨ts, rt⟩ := pr
    simp only [hsig, Bool.and_eq_true] at h1
    obtain ⟨hk, h2⟩ := h1
    have hsig' : sig f = some (ts, rt) := hcx ▸ hsig
    obtain ⟨pf, dec, hg, hdec, hts, hrt⟩ := hv.2 f ts rt hsig'
    obtain ⟨dec', hdec', hchk⟩ := hv.1 f pf hg
    rw [hdec] at hdec'
    cases hdec'
    obtain ⟨hargs, hl⟩ := args_sound hE hcx henv ts args bs h2
    have hpost := args_post hE hcx henv ts args bs h2
    have hIR : (evalExprD (d + 1) env (.call f bs)).run p =
        (do let vs ← bs.mapM (evalExprD d env); callFnD d dec vs).run p := by
      simp only [evalExprD]
      apply Rust.bind_congr rfl
      intro vs
      show (match p.fns[f]? with
        | some dec => callFnD d dec vs
        | none => refuse s!"call of {f.toString}" "no function of that name in the program").run p = _
      rw [hdec]
    have hlv : ∀ vs, FA (fun (t : Ty) v => KV (tyKind t) (coerce t v)) ts vs → dec.params.length = vs.length := by
      intro vs hvs
      rw [← fa_length hvs, ← hts]; simp
    have hfa : ∀ vs, FA (fun (t : Ty) v => KV (tyKind t) (coerce t v)) ts vs →
        FA (fun (t : Ty) v => KV (tyKind t) v) (dec.params.map (·.2)) (List.zipWith coerce ts vs) := by
      intro vs hvs; rw [hts]; exact fa_zipWith_of hvs
    have hcall : ∀ vs, FA (fun (t : Ty) v => KV (tyKind t) (coerce t v)) ts vs →
        (callFnD d dec (List.zipWith coerce ts vs)).run p = (callFnD d dec vs).run p := by
      intro vs hvs
      rw [← hts, callFnD_coerce d dec vs (hlv vs hvs)]
    refine ⟨?_, ?_⟩
    · rw [hIR]
      simp only [evalPE]
      apply Eq.trans (Rust.bind_congr hargs fun _ => rfl)
      apply Eq.trans (Rust.bind_congr (evalArgsC_eq d env p ts bs hl) fun _ => rfl)
      simp only [bind_assoc, pure_bind]
      apply bind_congr_on rfl hpost
      intro vs hvs
      rw [hg]
      exact Eq.trans (hCa pf dec _ hchk (hfa vs hvs)).1 (hcall vs hvs)
    · intro s v s' hr
      have hr' : runM (do let vs ← bs.mapM (evalExprD d env); callFnD d dec vs) p s = .ok (v, s') := by
        show ((do let vs ← bs.mapM (evalExprD d env); callFnD d dec vs).run p).run s = _
        rw [← hIR]; exact hr
      obtain ⟨vs, s1, h2', h3⟩ := runM_bind_inv _ _ _ _ _ _ hr'
      have hvs := hpost _ _ _ h2'
      have h3' : runM (callFnD d dec (List.zipWith coerce ts vs)) p s1 = .ok (v, s') := by
        show ((callFnD d dec (List.zipWith coerce ts vs)).run p).run s1 = _
        rw [hcall vs hvs]; exact h3
      have := (hCa pf dec _ hchk (hfa vs hvs)).2 _ _ _ h3'
      rw [hrt] at this
      exact KV.mono hk this
  | apply f sp as =>
    cases e <;> simp only [chkE, Bool.false_eq_true] at h'
    rename_i g bs
    simp only [Bool.and_eq_true, beq_iff_eq] at h'
    obtain ⟨⟨hk, h1⟩, h2⟩ := h'
    have hk : k = .any := by simpa using hk
    subst hk
    refine ⟨?_, KRes.any _ _⟩
    simp only [evalPE, evalExprD]
    apply Rust.bind_congr (hE _ _ _ _ _ hcx henv h1).1
    intro fv
    apply Rust.bind_congr (argsK_sound hE hcx henv _ as bs h2).1
    intro vs; rfl
  | lam ps r b form =>
    cases e <;> simp only [chkE, Bool.false_eq_true] at h'
    rename_i ps' r' b'
    simp only [Bool.and_eq_true] at h'
    obtain ⟨⟨⟨⟨hk, h1⟩, h2⟩, -⟩, h3⟩ := h'
    have e1 := paramsEq_eq _ _ h1
    have e2 := tyEq_eq _ _ h2
    have e3 := chkB_toIR _ b _ h3
    subst e1; subst e2; subst e3
    refine ⟨by simp [evalPE, evalExprD], ?_⟩
    intro s v s' hr
    simp only [evalExprD] at hr
    obtain ⟨rfl, -⟩ := runM_pure_ok' hr
    exact kv_fn hk _ _ _ _
  | construct ty c sp fs =>
    cases e <;> simp only [chkE, Bool.false_eq_true] at h'
    rename_i t' c' as
    simp only [Bool.and_eq_true, beq_iff_eq] at h'
    obtain ⟨⟨⟨hk, rfl⟩, rfl⟩, h1⟩ := h'
    refine ⟨?_, ?_⟩
    · simp only [evalPE, evalExprD]
      apply Rust.bind_congr
      · apply mapM_congr (rel := fun (t : PField) (u : String × Expr) => (match t with | .mk f r => f = u.1 ∧ chkE cx .any r u.2 = true))
        · rintro ⟨f, r⟩ ⟨n, e⟩ ⟨hf, he⟩
          simp only at hf
          subst hf
          apply Rust.bind_congr (hE _ _ _ _ _ hcx henv he).1
          intro v; rfl
        · exact chkFs_FA cx _ _ h1
      · intro vs; rfl
    · simp only [evalExprD]
      exact Post.bind (Post.true _ _) fun vs _ => Post.pure (kv_rec hk _ _ _)
  | coerce t sp r =>
    cases e <;> simp [chkE] at h'

/-! ## Statements -/

theorem assignVar_envK {Γ : String → Kind} {env env' : Env} {n : String} {v : Val} {p : Program}
    {s s' : EvalState} (henv : EnvK Γ env) (hv : KV (Γ n) v)
    (h : runM (assignVar env n v) p s = .ok (env', s')) : EnvK Γ env' := by
  unfold assignVar at h
  simp only at h
  split at h
  · obtain ⟨_, s1, h1, -⟩ := runM_bind_inv _ _ _ _ _ _ h
    exact (runM_failWith_ne h1).elim
  rename_i hc
  obtain ⟨rfl, -⟩ := runM_pure_ok' h
  clear h hc
  induction env with
  | nil => intro y w hm; simp [assignVar.go] at hm
  | cons hd tl ih =>
    obtain ⟨k, w⟩ := hd
    simp only [assignVar.go]
    split
    · rename_i hk
      have : k = n := by simpa using hk
      subst this
      exact EnvK.cons hv (fun y u hm => henv y u (List.mem_cons_of_mem _ hm))
    · exact EnvK.cons (henv k w (by simp)) (ih (fun y u hm => henv y u (List.mem_cons_of_mem _ hm)))

theorem assigns_envK {Γ : String → Kind} {p : Program} :
    ∀ (vs : List (String × Val)) (env : Env), EnvK Γ env → FA (fun (_ : Unit) (nv : String × Val) => KV (Γ nv.1) nv.2) (vs.map fun _ => ()) vs →
      Post (vs.foldlM (fun env (n, v) => assignVar env n v) env) p (EnvK Γ)
  | [], env, henv, _ => Post.pure henv
  | (n, v) :: vs, env, henv, hfa => by
    cases hfa with
    | cons hv hrest =>
    simp only [List.foldlM_cons]
    exact Post.bind (fun s e s' h => assignVar_envK henv hv h) fun env' h' => assigns_envK vs env' h' hrest

theorem binds_envK {Γ : String → Kind} {p : Program} (fs : List (String × Val)) (c : String) (sk : Kind)
    (ca : String) (htail : sk = .lst → ca = "cons" → ∀ w, fs.lookup "tail" = some w → KV .lst w) :
    ∀ (bs : List (String × String)) (env : Env), EnvK Γ env →
      bs.all (fun (f, l) => Γ l == .any || (sk == .lst && ca == "cons" && f == "tail" && Γ l == .lst)) = true →
      Post (bs.foldlM (init := env) fun env (f, l) =>
        match fs.lookup f with
        | some v => pure ((l, v) :: env)
        | none => failWith s!"a match on {c} binds {f}, which it does not have") p (EnvK Γ)
  | [], env, henv, _ => Post.pure henv
  | (f, l) :: bs, env, henv, hall => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    obtain ⟨h1, hrest⟩ := hall
    simp only [List.foldlM_cons]
    refine Post.bind (P := EnvK Γ) ?_ fun env' h' => binds_envK fs c sk ca htail bs env' h' hrest
    split
    · rename_i v hv
      refine Post.pure (EnvK.cons ?_ henv)
      rcases Bool.or_eq_true _ _ ▸ h1 with h1 | h1
      · rw [show Γ l = .any by simpa using h1]; trivial
      · simp only [Bool.and_eq_true, beq_iff_eq] at h1
        obtain ⟨⟨⟨hs, hc⟩, rfl⟩, hl⟩ := h1
        rw [hl]
        exact htail hs hc v hv
    · exact Post.failWith

/-- The `tail` a match on a list binds is a list. -/
theorem ctorOf_tail {v : Val} {p : Program} (hv : KV .lst v) :
    Post (ctorOf v) p (fun cf => cf.1 = "cons" → ∀ w, cf.2.lookup "tail" = some w → KV .lst w) := by
  intro s cf s' h
  rcases hv with rfl | ⟨xs, rfl⟩
  · simp only [ctorOf] at h; exact (runM_refuse_ne h).elim
  · cases xs with
    | nil =>
      simp only [ctorOf] at h
      obtain ⟨rfl, -⟩ := runM_pure_ok' h
      intro hc; simp at hc
    | cons x t =>
      simp only [ctorOf] at h
      obtain ⟨rfl, -⟩ := runM_pure_ok' h
      intro _ w hw
      have : w = .list t := by simpa [List.lookup] using hw.symm
      subst this
      exact kv_lst_list t

/-- The statements of one depth. -/
theorem S_step (IH : Sound gp p sig d) :
    ∀ cx env s st, CxOk cx sig → EnvK cx.kind env → chkS cx s st = true →
      (execStmtP gp (d + 1) env s).run p = (execStmtD (d + 1) env st).run p ∧
        Post (execStmtD (d + 1) env st) p (FK cx) := by
  obtain ⟨hE, hS, hB, hSc, hBo, hCa, hLo⟩ := IH
  intro cx env s st hcx henv h
  cases s with
  | let_ x id ty m a e =>
    have hlet : ∀ (ty' : Ty) (e' : Expr), tyEq ty ty' = true → (tyKind ty).le (cx.kind x) = true →
        chkBound cx ty e e' = true →
        (execStmtP gp (d + 1) env (.let_ x id ty m a e)).run p =
          (do tick; let v ← evalExprD d env e'; pure (Flow.next ((x, coerce ty' v) :: env)) : EvalM Flow).run p ∧
        Post (do tick; let v ← evalExprD d env e'; pure (Flow.next ((x, coerce ty' v) :: env)) : EvalM Flow) p (FK cx) := by
      intro ty' e' hty hle h1
      have hty := tyEq_eq _ _ hty
      subst hty
      have hb := bound_sound hE hcx henv h1
      simp only [execStmtP]
      refine ⟨Rust.bind_congr rfl fun _ => ?_, ?_⟩
      · apply Eq.trans (Rust.bind_congr hb fun _ => rfl)
        simp only [bind_assoc, pure_bind]
      · exact Post.bind (Post.true _ _) fun _ _ => Post.bind (bound_kv hE hcx henv h1) fun v hv =>
          Post.pure (EnvK.cons (KV.mono hle hv) henv)
    cases st
    case let_ n ty' e' =>
      rw [chkS_let] at h
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
      obtain ⟨⟨⟨⟨-, rfl⟩, hty⟩, hle⟩, h1⟩ := h
      simp only [execStmtD]
      exact hlet ty' e' hty hle h1
    case var_ n ty' e' =>
      rw [chkS_var] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨-, rfl⟩, hty⟩, hle⟩, h1⟩ := h
      simp only [execStmtD]
      exact hlet ty' e' hty hle h1
    all_goals simp [chkS] at h
  | declare x id ty tt =>
    cases st <;> simp [chkS] at h
    obtain ⟨rfl, -⟩ := h
    refine ⟨rfl, ?_⟩
    simp only [execStmtD]
    exact Post.bind (Post.true _ _) fun _ _ => Post.pure (EnvK.cons (kv_undef _) henv)
  | assign ts =>
    cases st <;> simp only [chkS, Bool.false_eq_true] at h
    rename_i us
    simp only [execStmtP, execStmtD]
    have hfa := chkAssign_FA cx ts us h
    refine ⟨?_, ?_⟩
    · apply Rust.bind_congr rfl; intro _
      apply Rust.bind_congr
      · apply mapM_congr (rel := fun (t : PAssign) (u : String × Expr) => t.x = u.1 ∧ chkE cx (cx.kind t.x) t.e u.2 = true)
        · rintro t ⟨n, e⟩ ⟨hx, he⟩
          simp only at hx
          subst hx
          apply Rust.bind_congr (hE _ _ _ _ _ hcx henv he).1
          intro v; rfl
        · exact hfa
      · intro vs; rfl
    · refine Post.bind (Post.true _ _) fun _ _ => Post.bind (assigns_post hE hcx henv hfa) fun vs hvs =>
        Post.bind (assigns_envK vs env henv hvs) fun env' h' => Post.pure h'
  | if_ c t e n =>
    cases st <;> simp only [chkS, Bool.false_eq_true] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨hc1, -⟩ := hE _ _ _ _ _ hcx henv h1
    obtain ⟨hs2, hp2⟩ := hSc _ env env _ _ hcx henv h2
    obtain ⟨hs3, hp3⟩ := hSc _ env env _ _ hcx henv h3
    simp only [execStmtP, execStmtD]
    refine ⟨Rust.bind_congr rfl fun _ => Rust.bind_congr hc1 fun v => ?_, ?_⟩
    · match v with
      | .bool true => exact hs2
      | .bool false => exact hs3
      | .nat _ | .int _ | .uint .. | .sint .. | .float _ | .str _ | .char _ | .unit | .list _ | .array _
      | .opt _ | .exc _ | .prod .. | .map _ | .tmap _ | .rec_ .. | .fn .. | .undef => rfl
    · refine Post.bind (Post.true _ _) fun _ _ => Post.bind (Post.true _ _) fun v _ => ?_
      match v with
      | .bool true => exact hp2
      | .bool false => exact hp3
      | .nat _ | .int _ | .uint .. | .sint .. | .float _ | .str _ | .char _ | .unit | .list _ | .array _
      | .opt _ | .exc _ | .prod .. | .map _ | .tmap _ | .rec_ .. | .fn .. | .undef => exact Post.failWith
  | match_ sc mty arms dflt fm un =>
    cases st <;> simp only [chkS, Bool.false_eq_true] at h
    rename_i e mty' arms' d'
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, -⟩, h2⟩, h3⟩ := h
    rw [execStmtD_match]
    simp only [execStmtP]
    have hfa := chkArms_FA cx _ _ _ h2
    obtain ⟨hsc, hsk⟩ := hE _ _ _ _ _ hcx henv h1
    -- what the scrutinee's constructor says of a `tail`
    have hct : ∀ v, KV (armsKind cx arms) v → Post (ctorOf v) p (fun cf => armsKind cx arms = .lst →
        cf.1 = "cons" → ∀ w, cf.2.lookup "tail" = some w → KV .lst w) := by
      intro v hv s cf s' hr hs
      rw [hs] at hv
      exact ctorOf_tail hv s cf s' hr
    have hcc : ∀ {c : String} {a : PArm}, arms.find? (PArm.isCtor c) = some a →
        (match a with | .mk c1 _ _ _ _ => c1 = c) := by
      intro c a ha
      have := List.find?_some ha
      obtain ⟨c1, _, _, _, _⟩ := a
      simpa [PArm.isCtor] using this
    refine ⟨?_, ?_⟩
    · apply Rust.bind_congr rfl; intro _
      apply bind_congr_on hsc hsk
      intro v hv
      apply bind_congr_on rfl (hct v hv)
      rintro ⟨c, fs⟩ htl
      dsimp only
      rcases find_rel _ (PArm.isCtor c) (ictor c)
          (by rintro ⟨c1, _, _, _, _⟩ ⟨c2, _, _⟩ ⟨hc, -, -⟩; simp [hc, PArm.isCtor, ictor]) hfa with
        ⟨hn1, hn2⟩ | ⟨a, b, hf1, hf2, hab⟩
      · rw [hn1, hn2]
        cases dflt with
        | none => cases d' with
          | none => rfl
          | some _ => simp [chkD] at h3
        | some b => cases d' with
          | none => simp [chkD] at h3
          | some b' => exact (hSc _ _ _ _ _ hcx henv (by simpa [chkD] using h3)).1
      · rw [hf1, hf2]
        have hc1 := hcc hf1
        obtain ⟨c1, bs, pat, pre, body⟩ := a
        obtain ⟨c2, bs', body'⟩ := b
        obtain ⟨-, rfl, hall, hb⟩ := hab
        simp only at hc1
        simp only
        apply bind_congr_on rfl (binds_envK fs c _ c1 (fun hs hc => htl hs (hc1 ▸ hc)) bs env henv hall)
        intro env' h'
        exact (hSc _ _ _ _ _ hcx h' hb).1
    · refine Post.bind (Post.true _ _) fun _ _ => Post.bind hsk fun v hv =>
        Post.bind (hct v hv) fun ⟨c, fs⟩ htl => ?_
      dsimp only
      rcases find_rel _ (PArm.isCtor c) (ictor c)
          (by rintro ⟨c1, _, _, _, _⟩ ⟨c2, _, _⟩ ⟨hc, -, -⟩; simp [hc, PArm.isCtor, ictor]) hfa with
        ⟨-, hn2⟩ | ⟨a, b, hf1, hf2, hab⟩
      · rw [hn2]
        cases dflt with
        | none => cases d' with
          | none => exact Post.failWith
          | some _ => simp [chkD] at h3
        | some b => cases d' with
          | none => simp [chkD] at h3
          | some b' => exact (hSc _ _ _ _ _ hcx henv (by simpa [chkD] using h3)).2
      · rw [hf2]
        have hc1 := hcc hf1
        obtain ⟨c1, bs, pat, pre, body⟩ := a
        obtain ⟨c2, bs', body'⟩ := b
        obtain ⟨-, rfl, hall, hb⟩ := hab
        simp only at hc1
        exact Post.bind (binds_envK fs c _ c1 (fun hs hc => htl hs (hc1 ▸ hc)) bs env henv hall)
          fun env' h' => (hSc _ _ _ _ _ hcx h' hb).2
  | loop b =>
    cases st <;> simp only [chkS, Bool.false_eq_true] at h
    simp only [execStmtP, execStmtD]
    exact hLo _ _ _ _ hcx henv h
  | continue_ =>
    cases st <;> simp [chkS] at h
    exact ⟨rfl, Post.pure henv⟩
  | ret e =>
    cases st <;> simp only [chkS, Bool.false_eq_true] at h
    obtain ⟨h1, h2⟩ := hE _ _ _ _ _ hcx henv h
    simp only [execStmtP, execStmtD]
    exact ⟨Rust.bind_congr h1 fun v => rfl, Post.bind h2 fun v hv => Post.pure hv⟩
  | unreachable sp =>
    cases st <;> simp [chkS] at h
    exact ⟨rfl, Post.failWith⟩

end steps

theorem chkB_nil {cx : PCx} {sts : List Stmt} (h : chkB cx [] sts = true) : sts = [] := by
  cases sts <;> simp_all [chkB]

theorem chkB_cons {cx : PCx} {s : PStmt} {ss : List PStmt} {sts : List Stmt} (h : chkB cx (s :: ss) sts = true) :
    ∃ st sts', sts = st :: sts' ∧ chkS cx s st = true ∧ chkB cx ss sts' = true := by
  cases sts with
  | nil => simp [chkB] at h
  | cons st sts' =>
    simp only [chkB, Bool.and_eq_true] at h
    exact ⟨st, sts', rfl, h.1, h.2⟩

/-- The parameters bound to arguments of their kinds have the kinds `kindsOf` gives them. -/
theorem envK_params (dec : FnDecl) :
    ∀ (ps : List (String × Ty)) (vs : List Val),
      (∀ pt ∈ ps, kindsOf dec pt.1 = tyKind pt.2) → FA (fun (t : Ty) v => KV (tyKind t) v) (ps.map (·.2)) vs →
      EnvK (kindsOf dec) ((ps.zip vs).map fun ((n, _), v) => (n, v))
  | [], _, _, _ => by intro y w hm; simp at hm
  | (n, t) :: ps, vs, hk, hfa => by
    cases hfa with
    | cons hv hrest =>
    simp only [List.zip_cons_cons, List.map_cons]
    refine EnvK.cons ?_ (envK_params dec ps _ (fun pt hpt => hk pt (List.mem_cons_of_mem _ hpt)) hrest)
    rw [hk (n, t) (by simp)]
    exact hv

/-- Arguments of their parameters' kinds are bound by the IR as they are. -/
theorem params_coerce_id :
    ∀ (ps : List (String × Ty)) (vs : List Val), FA (fun (t : Ty) v => KV (tyKind t) v) (ps.map (·.2)) vs →
      (ps.zip vs).map (fun ((n, t), v) => (n, coerce t v)) = (ps.zip vs).map (fun ((n, _), v) => (n, v))
  | [], _, _ => rfl
  | (n, t) :: ps, vs, hfa => by
    cases hfa with
    | cons hv hrest =>
    simp only [List.zip_cons_cons, List.map_cons, coerce_of_kv hv]
    rw [params_coerce_id ps _ hrest]

theorem step (hv : Valid gp p sig) (IH : Sound gp p sig d) : Sound gp p sig (d + 1) := by
  have hE1 := E_step hv IH
  have hS1 := S_step IH
  obtain ⟨hE, hS, hB, hSc, hBo, hCa, hLo⟩ := IH
  refine ⟨hE1, hS1, ?_, ?_, ?_, ?_, ?_⟩
  · -- `execBlockP (d + 1)` runs its statements at depth `d`
    intro cx env b sts hcx henv h
    cases b with
    | nil => rw [chkB_nil h]; exact ⟨rfl, Post.pure henv⟩
    | cons s ss =>
      obtain ⟨st, sts', rfl, h1, h2⟩ := chkB_cons h
      obtain ⟨hs, hp⟩ := hS cx env s st hcx henv h1
      simp only [execBlockP, execBlockD]
      refine ⟨bind_congr_on hs hp fun fl hfl => ?_, Post.bind hp fun fl hfl => ?_⟩
      · cases fl with
        | next env' => exact (hB cx env' ss sts' hcx hfl h2).1
        | ret v => rfl
        | cont e => rfl
      · cases fl with
        | next env' => exact (hB cx env' ss sts' hcx hfl h2).2
        | ret v => exact Post.pure hfl
        | cont e => exact Post.pure hfl
  · intro cx outer inner b sts hcx henv h
    obtain ⟨hb, hp⟩ := hB cx inner b sts hcx henv h
    simp only [scopedBlockP, scopedBlockD]
    refine ⟨Rust.bind_congr hb fun fl => rfl, Post.bind hp fun fl hfl => ?_⟩
    cases fl with
    | next e => exact Post.pure (EnvK.drop _ hfl)
    | cont e => exact Post.pure (EnvK.drop _ hfl)
    | ret v => exact Post.pure hfl
  · intro cx env b sts hcx henv h
    obtain ⟨hb, hp⟩ := hB cx env b sts hcx henv h
    simp only [runBodyP, runBodyD]
    refine ⟨bind_congr_on hb hp fun fl hfl => ?_, Post.bind hp fun fl hfl => ?_⟩
    · cases fl with
      | ret v =>
        simp only [FK] at hfl
        show (pure v : EvalM Val).run p = (pure (coerce cx.ret v) : EvalM Val).run p
        rw [coerce_of_kv hfl]
      | next _ => rfl
      | cont _ => rfl
    · cases fl with
      | ret v =>
        simp only [FK] at hfl
        exact Post.pure (by rw [coerce_of_kv hfl]; exact hfl)
      | next _ => exact Post.failWith
      | cont _ => exact Post.failWith
  · intro pf dec vs hchk hfa
    simp only [chkFn, Bool.and_eq_true, beq_iff_eq] at hchk
    obtain ⟨⟨⟨⟨hname, hlen⟩, hps⟩, hret⟩, hbody⟩ := hchk
    have hps' : pf.params = dec.params := params_eq _ _ (by simpa using hlen) (by
      rw [List.all_eq_true] at hps ⊢
      intro x hx
      have := hps x hx
      simp only [Bool.and_eq_true] at this ⊢
      exact this.1)
    have hk : ∀ pt ∈ dec.params, kindsOf dec pt.1 = tyKind pt.2 := by
      intro pt hpt
      rw [List.all_eq_true] at hps
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hpt
      have hi' : i < pf.params.length := by rw [hps']; exact hi
      have := hps (pf.params[i], dec.params[i]) (List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩)
      simp only [Bool.and_eq_true, beq_iff_eq] at this
      exact this.2
    have hret := tyEq_eq _ _ hret
    have henv := envK_params dec dec.params vs hk hfa
    have hb := hBo { sig := sig, kind := kindsOf dec, ret := dec.ret } _ _ _ rfl henv hbody
    refine ⟨?_, ?_⟩
    · simp only [callP, callFnD]
      rw [hname, hps', hret]
      apply Rust.bind_congr rfl; intro _
      rw [params_coerce_id dec.params vs hfa]
      split
      · apply Rust.bind_congr rfl; intro _
        exact tryCatch_congr hb.1
      · exact tryCatch_congr hb.1
    · apply post_callFnD
      rw [params_coerce_id dec.params vs hfa]
      exact hb.2
  · intro cx outer b sts hcx henv h
    obtain ⟨hs, hp⟩ := hSc cx outer outer b sts hcx henv h
    simp only [runLoopP, runLoopD]
    refine ⟨Rust.bind_congr rfl fun _ => bind_congr_on hs hp fun fl hfl => ?_,
      Post.bind (Post.true _ _) fun _ _ => Post.bind hp fun fl hfl => ?_⟩
    · cases fl with
      | ret v => rfl
      | next e => exact (hLo cx e b sts hcx hfl h).1
      | cont e => exact (hLo cx e b sts hcx hfl h).1
    · cases fl with
      | ret v => exact Post.pure hfl
      | next e => exact (hLo cx e b sts hcx hfl h).2
      | cont e => exact (hLo cx e b sts hcx hfl h).2

theorem sound_zero (gp : PP) (p : Program) (sig : Name → Option (List Ty × Ty)) : Sound gp p sig 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro cx env k r e _ _ _; exact ⟨rfl, Post.throw⟩
  · intro cx env s st _ _ _; exact ⟨rfl, Post.throw⟩
  · intro cx env b sts _ henv h
    cases b with
    | nil => rw [chkB_nil h]; exact ⟨rfl, Post.pure henv⟩
    | cons s ss =>
      obtain ⟨st, sts', rfl, -, -⟩ := chkB_cons h
      exact ⟨rfl, Post.throw⟩
  · intro _ _ _ _ _ _ _ _; exact ⟨rfl, Post.throw⟩
  · intros; exact ⟨rfl, Post.throw⟩
  · intros; exact ⟨rfl, Post.throw⟩
  · intro _ _ _ _ _ _ _; exact ⟨rfl, Post.throw⟩

/-- At every depth, the Python evaluator and the IR evaluator do the same thing on a
checked tree. -/
theorem sound {gp : PP} {p : Program} {sig : Name → Option (List Ty × Ty)} (hv : Valid gp p sig) :
    ∀ d, Sound gp p sig d
  | 0 => sound_zero gp p sig
  | d + 1 => step hv (sound hv d)

/-- **The Python AST means what the IR means.** `pf` is a tree `chkFn` accepted against
the declaration `dec` of the program `p` (whose other trees, `gp`, are checked the same
way): calling `pf` with arguments of its parameters' kinds (any IR values converted to
their parameters' types are: `kv_coerce`) and `fuel` units of work gives the same value
or the same fault as calling `dec` does, as `Eval.evalCall` does. -/
theorem py_eval_eq_ir {gp : PP} {p : Program} {sig : Name → Option (List Ty × Ty)} (hv : Valid gp p sig)
    {pf : PFn} {dec : FnDecl} (hdec : p.fns[pf.name]? = some dec) (hchk : chkFn sig pf dec = true)
    (args : List Val) (hargs : FA (fun (t : Ty) v => KV (tyKind t) v) (dec.params.map (·.2)) args)
    (fuel : Nat) :
    evalCallP p gp pf args fuel = evalCall p pf.name args fuel := by
  simp only [evalCallP, evalCall, hdec]
  rw [((sound hv _).2.2.2.2.2.1 pf dec args hchk hargs).1]
  rfl

theorem fa_zipWith_coerce : ∀ {ts : List Ty} {vs : List Val},
    FA (fun (t : Ty) v => KV (coerceKind t) v) ts vs →
    FA (fun (t : Ty) v => KV (tyKind t) v) ts (List.zipWith coerce ts vs)
  | _, _, .nil => .nil
  | _, _, .cons hv h => .cons (kv_coerce hv) (fa_zipWith_coerce h)

/-- **The same, on arguments converted to their parameters' types** first (what the
exported function's wrapper does at the boundary), each argument at a `List` or
`Array` parameter being a list or an array (as the encoding of a Lean value is): the
IR converts them on entry too (`callFnD`), so the call means what the IR's call on
the unconverted ones means. -/
theorem py_eval_eq_ir_conv {gp : PP} {p : Program} {sig : Name → Option (List Ty × Ty)} (hv : Valid gp p sig)
    {pf : PFn} {dec : FnDecl} (hdec : p.fns[pf.name]? = some dec) (hchk : chkFn sig pf dec = true)
    (args : List Val) (hargs : FA (fun (t : Ty) v => KV (coerceKind t) v) (dec.params.map (·.2)) args)
    (fuel : Nat) :
    evalCallP p gp pf (List.zipWith coerce (dec.params.map (·.2)) args) fuel = evalCall p pf.name args fuel := by
  have hl : dec.params.length = args.length := by rw [← fa_length hargs]; simp
  rw [py_eval_eq_ir hv hdec hchk _ (fa_zipWith_coerce hargs)]
  simp only [evalCall, hdec, callFnD_coerce _ dec args hl]

end Correctness.Target.Py

/-- info: 'Correctness.Target.Py.py_eval_eq_ir_conv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Correctness.Target.Py.py_eval_eq_ir_conv

/-- info: 'Correctness.Target.Py.py_eval_eq_ir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Correctness.Target.Py.py_eval_eq_ir
