import Correctness.Target.Ruby.Inv

/-!
# The Ruby tree checker is sound against the IR evaluator

`chkFn rf d = true` (Leanto/Backend/RubyCheck.lean) means the tree `rf` and the IR
declaration `d` are the same program up to Ruby's decorations, and `bindsOk` that every
place the tree binds a value (a parameter, a `let`, a `var`, a `return`) binds it as the
IR does: the IR converts it there (`Eval.coerce`), Ruby binds it as it is or converts it
where the tree says (`Rt.as_list`, `Rt.as_array`). This file proves what that buys: run
from the same state and at the same depth, the Ruby evaluator (`Sem.lean`) and the IR
evaluator do exactly the same thing, value, faults, fuel and heap included
(`ruby_eval_eq_ir`).

The proof is an induction on the depth index, as Java's (Correctness/Target/Java/Check.lean),
with two differences. An expression bound at a type `t` (`BOk`) gives what the IR's gives,
converted at `t` (`coerce t`); a statement ends as the IR's does with a returned value
converted at the function's result type (`mapF`). Both hold in an environment whose
locals of `Γ` are stable at their types (`EnvT`), which the IR keeps (`Inv.lean`), and
in which the values `stableR` accepts are stable (`stableR_sound`).

The monad plumbing (`Rust.bind_congr`, `mapM_congr`, ...) and IR-side lemmas
(`evalExprD_prim_gen`, `execStmtD_match`) are the Rust proof's: they are about the IR
evaluator and know nothing of Rust.
-/

namespace Correctness.Target.Ruby

open Leanto.IR Leanto.IR.Eval Leanto.Backend.Ruby.Ast Correctness.Eval
open Leanto.Backend.Rust.Ast (tyEq litEq paramsEq)
open Correctness.Target.Rust (FA tryCatch_congr mapM_congr tyEq_eq litEq_eq
  find_rel evalExprD_prim_gen ictor execStmtD_match paramsEq_eq)
open Lean (Name)

/-! ## Monad plumbing -/

/-- `bind_congr`, where the continuations agree only on what the first action can give. -/
theorem bind_congr_inv {α β : Type} {x y : EvalM α} {f g : α → EvalM β} {p : Program} {P : α → Prop}
    (hx : x.run p = y.run p) (hP : ∀ s a s', runM y p s = .ok (a, s') → P a)
    (hf : ∀ a, P a → (f a).run p = (g a).run p) : (x >>= f).run p = (y >>= g).run p := by
  funext s
  show runM (x >>= f) p s = runM (y >>= g) p s
  have hxy : runM x p s = runM y p s := congrFun hx s
  cases hy : runM y p s with
  | ok r =>
    obtain ⟨a, s'⟩ := r
    rw [Correctness.Eval.runM_bind_ok _ _ _ _ _ _ (hxy.trans hy), Correctness.Eval.runM_bind_ok _ _ _ _ _ _ hy]
    exact congrFun (hf a (hP s a s' hy)) s'
  | error e =>
    rw [Correctness.Eval.runM_bind_error _ _ _ _ _ (hxy.trans hy), Correctness.Eval.runM_bind_error _ _ _ _ _ hy]

/-- An action whose every value is fixed by `f` is the action followed by `f`. -/
theorem bind_pure_fix {α : Type} {x : EvalM α} {f : α → α} {p : Program}
    (h : ∀ s a s', runM x p s = .ok (a, s') → f a = a) : (x >>= fun a => pure (f a)).run p = x.run p := by
  conv => rhs; rw [← bind_pure x]
  exact bind_congr_inv rfl h (fun a ha => by rw [ha])

/-- A returned value, converted at the function's result type: how a Ruby statement ends,
of how the IR's does. -/
def mapF (ret : Ty) : Flow → Flow
  | .ret v => .ret (coerce ret v)
  | fl => fl

/-! ## Conversions -/

theorem stripR_idem : ∀ r, stripR (stripR r) = stripR r
  | .coerce _ _ e => stripR_idem e
  | .var .. | .lit .. | .call .. | .prim .. | .field .. | .construct .. | .lam .. | .apply .. => rfl

/-- A conversion node is its operand, then the runtime function. -/
theorem evalRE_coerce (rp : RP) (d : Nat) (env : Env) (arr : Bool) (fn : String) (r : RExpr) :
    evalRE rp (d + 1) env (.coerce arr fn r) = (evalRE rp (d + 1) env r >>= convR (arr, fn)) := by
  rw [evalRE, evalRE]
  simp only [stripR, convsOf, applyConvs]
  generalize stripR r = q
  cases q <;> (try simp only []) <;> (repeat' split) <;> simp only [bind_assoc, pure_bind]
  all_goals (congr 1; funext vs; congr 1; funext q; split <;> simp only [bind_assoc])

/-- An expression bound at type `t`, as `bindsOk` accepts it: converted by `t`'s function,
or stable at `t`. -/
def BOk (sig : Name → Option Ty) (args : Name → Option (List Ty)) (Γ : TGam) (t : Ty) : RExpr → Prop
  | .coerce arr fn r => convAt t arr fn r = true ∧ eOk sig args Γ r = true
  | r => stableR sig Γ t r = true ∧ eOk sig args Γ r = true

theorem sOk_local {sig : Name → Option Ty} {args : Name → Option (List Ty)} {Γ : TGam} {ret : Ty}
    {x id : String} {ty : Ty} {m : Bool} {e : RExpr}
    (h : sOk sig args Γ ret (.local x id ty m e) = true) : BOk sig args Γ ty e := by
  cases e <;> simp only [sOk, Bool.and_eq_true] at h <;> exact ⟨h.1.2, h.2⟩

theorem sOk_ret {sig : Name → Option Ty} {args : Name → Option (List Ty)} {Γ : TGam} {ret : Ty}
    {imp : Bool} {e : RExpr} (h : sOk sig args Γ ret (.ret imp e) = true) : BOk sig args Γ ret e := by
  cases e <;> simp only [sOk, Bool.and_eq_true] at h <;> exact ⟨h.1, h.2⟩

/-- Arguments bound at their parameters' types. -/
theorem argsOk_FA {sig : Name → Option Ty} {args : Name → Option (List Ty)} {Γ : TGam} :
    ∀ {ts : List Ty} {rs : List RExpr}, ts.length = rs.length → argsOk sig args Γ ts rs = true →
      FA (fun t r => BOk sig args Γ t r) ts rs
  | [], [], _, _ => .nil
  | t :: ts, r :: rs, hl, h => by
    cases r <;> simp only [argsOk, Bool.and_eq_true] at h <;>
      exact .cons ⟨h.1.1, h.1.2⟩ (argsOk_FA (by simpa using hl) h.2)
  | [], _ :: _, hl, _ | _ :: _, [], hl, _ => by simp at hl

theorem esOk_FA {sig : Name → Option Ty} {args : Name → Option (List Ty)} {Γ : TGam} :
    ∀ {rs : List RExpr} {es : List Expr}, chkEs rs es = true → esOk sig args Γ rs = true →
      FA (fun r e => chkE r e = true ∧ eOk sig args Γ r = true) rs es
  | [], [], _, _ => .nil
  | r :: rs, e :: es, hc, ho => by
    simp only [chkEs, Bool.and_eq_true] at hc
    simp only [esOk, Bool.and_eq_true] at ho
    exact .cons ⟨hc.1, ho.1⟩ (esOk_FA hc.2 ho.2)
  | [], _ :: _, hc, _ | _ :: _, [], hc, _ => by simp [chkEs] at hc

theorem fsOk_FA {sig : Name → Option Ty} {args : Name → Option (List Ty)} {Γ : TGam} :
    ∀ {fs : List RField} {es : List (String × Expr)}, chkFs fs es = true → fsOk sig args Γ fs = true →
      FA (fun (t : RField) (u : String × Expr) => (match t with
        | .mk f _ r => f = u.1 ∧ chkE r u.2 = true ∧ eOk sig args Γ r = true)) fs es
  | [], [], _, _ => .nil
  | .mk f _ r :: fs, (n, e) :: es, hc, ho => by
    simp only [chkFs, Bool.and_eq_true] at hc
    simp only [fsOk, Bool.and_eq_true] at ho
    exact .cons ⟨by simpa using hc.1.1, hc.1.2, ho.1⟩ (fsOk_FA hc.2 ho.2)
  | [], _ :: _, hc, _ | _ :: _, [], hc, _ => by simp [chkFs] at hc

theorem FA_zip3 {α β γ : Type} {r : α → β → Prop} {q : α → γ → Prop} :
    ∀ {as : List α} {bs : List β} {cs : List γ}, FA r as bs → FA q as cs →
      FA (fun (a : α × γ) b => r a.1 b ∧ q a.1 a.2) (as.zip cs) bs
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h1 h2, .cons h3 h4 => .cons ⟨h1, h3⟩ (FA_zip3 h2 h4)

theorem FA_length {α β : Type} {r : α → β → Prop} : ∀ {as : List α} {bs : List β}, FA r as bs →
    as.length = bs.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [FA_length h]

/-! ## Calls: arguments bound at the parameters' types -/

/-- Values stable at the types of the parameters they are bound to. -/
def StableArgs : List (String × Ty) → List Val → Prop
  | (_, t) :: ps, v :: vs => Stable t v ∧ StableArgs ps vs
  | _, _ => True

theorem coerceTs_length : ∀ (ts : List Ty) (vs : List Val), (coerceTs ts vs).length = vs.length
  | _ :: ts, _ :: vs => by simp [coerceTs, coerceTs_length ts vs]
  | [], _ => rfl
  | _ :: _, [] => rfl

theorem stable_coerceTs : ∀ (ps : List (String × Ty)) (vs : List Val),
    StableArgs ps (coerceTs (ps.map (·.2)) vs)
  | (_, t) :: ps, v :: vs => ⟨stable_coerce t v, stable_coerceTs ps vs⟩
  | [], _ => trivial
  | _ :: _, [] => trivial

theorem zip_coerceTs : ∀ (ps : List (String × Ty)) (vs : List Val),
    ((ps.zip (coerceTs (ps.map (·.2)) vs)).map fun ((n, t), v) => (n, coerce t v)) =
      ((ps.zip vs).map fun ((n, t), v) => (n, coerce t v))
  | (n, t) :: ps, v :: vs => by simp [coerceTs, coerce_idem, zip_coerceTs ps vs]
  | [], _ => rfl
  | _ :: _, [] => rfl

theorem zip_stable : ∀ {ps : List (String × Ty)} {vs : List Val}, StableArgs ps vs →
    ((ps.zip vs).map fun ((n, _), v) => (n, v)) = ((ps.zip vs).map fun ((n, t), v) => (n, coerce t v))
  | (n, t) :: ps, v :: vs, ⟨h1, h2⟩ => by
    unfold Stable at h1
    simp only [List.zip_cons_cons, List.map_cons, zip_stable h2, h1]
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl

/-- The IR's call binds its arguments at the parameters' types: arguments so bound already
are the same call. -/
theorem callFnD_coerceTs (d : Nat) (dec : FnDecl) (vs : List Val) :
    callFnD d dec (coerceTs (dec.params.map (·.2)) vs) = callFnD d dec vs := by
  cases d with
  | zero => rfl
  | succ d => simp only [callFnD, coerceTs_length, zip_coerceTs]

/-! ## The relations the check stands for -/

theorem chkFs_FA : ∀ (fs : List RField) (es : List (String × Expr)), chkFs fs es = true →
    FA (fun (t : RField) (u : String × Expr) => (match t with | .mk f _ r => f = u.1 ∧ chkE r u.2 = true)) fs es
  | [], [], _ => .nil
  | .mk f _ r :: fs, (n, e) :: es, h => by
    simp only [chkFs, Bool.and_eq_true] at h
    exact .cons ⟨by simpa using h.1.1, h.1.2⟩ (chkFs_FA fs es h.2)
  | [], _ :: _, h | _ :: _, [], h => by simp [chkFs] at h

theorem chkAssign_FA : ∀ (ts : List RAssign) (us : List (String × Expr)), chkAssign ts us = true →
    FA (fun (t : RAssign) (u : String × Expr) => t.x = u.1 ∧ chkE t.e u.2 = true) ts us
  | [], [], _ => .nil
  | t :: ts, (n, e) :: us, h => by
    simp only [chkAssign, Bool.and_eq_true] at h
    exact .cons ⟨by simpa using h.1.1, h.1.2⟩ (chkAssign_FA ts us h.2)
  | [], _ :: _, h | _ :: _, [], h => by simp [chkAssign] at h

/-! ## Primitives other than the lazy `&&` and `||` -/

theorem evalRE_prim_gen (rp : RP) (d : Nat) (env : Env) (op : Prim) (form) (args : List RExpr)
    (h1 : ∀ a b, ¬ (op = .bool_and ∧ args = [a, b]))
    (h2 : ∀ a b, ¬ (op = .bool_or ∧ args = [a, b])) :
    evalRE rp (d+1) env (.prim op form args) = (do
      let vs ← args.mapM (evalRE rp d env)
      evalPrim (applyValD d) op vs) := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩
  · (rw [evalRE]; all_goals (try simp only [stripR, convsOf, applyConvs, bind_pure]); all_goals (try (intro _ _ _ hb; simp at hb)))
  · (rw [evalRE]; all_goals (try simp only [stripR, convsOf, applyConvs, bind_pure]); all_goals (try (intro _ _ _ hb; simp at hb)))
  · cases op <;> first | (rw [evalRE]; all_goals (try simp only [stripR, convsOf, applyConvs, bind_pure]); all_goals (try (intro _ _ ha _; cases ha)); done) | exact absurd ⟨rfl, rfl⟩ (h1 a b) | exact absurd ⟨rfl, rfl⟩ (h2 a b)
  · (rw [evalRE]; all_goals (try simp only [stripR, convsOf, applyConvs, bind_pure]); all_goals (try (intro _ _ _ hb; simp at hb)))

/-- The functions that have a tree are the program's, checked. -/
def Valid (rp : RP) (p : Program) : Prop :=
  ∀ f rf, rp f = some rf → ∃ dec, p.fns[f]? = some dec ∧ chkFn rf dec = true ∧
    bindsOk (progSig p) (progArgs p) rf = true

/-! ## The induction on the depth index -/

def Sound (rp : RP) (p : Program) (d : Nat) : Prop :=
  (∀ Γ env r e, EnvT Γ env → chkE r e = true → eOk (progSig p) (progArgs p) Γ r = true →
    (evalRE rp d env r).run p = (evalExprD d env e).run p) ∧
  (∀ Γ env t r e, EnvT Γ env → chkE r e = true → BOk (progSig p) (progArgs p) Γ t r →
    (evalRE rp d env r).run p = (evalExprD d env e >>= fun v => pure (coerce t v)).run p) ∧
  (∀ Γ ret env s st, EnvT Γ env → chkS s st = true → sOk (progSig p) (progArgs p) Γ ret s = true →
    (execStmtR rp d env s).run p = (execStmtD d env st >>= fun fl => pure (mapF ret fl)).run p) ∧
  (∀ Γ ret env b sts, EnvT Γ env → chkB b sts = true → sOkB (progSig p) (progArgs p) Γ ret b = true →
    (execBlockR rp d env b).run p = (execBlockD d env sts >>= fun fl => pure (mapF ret fl)).run p) ∧
  (∀ Γ ret outer inner b sts, EnvT Γ inner → chkB b sts = true →
    sOkB (progSig p) (progArgs p) Γ ret b = true →
    (scopedBlockR rp d outer inner b).run p =
      (scopedBlockD d outer inner sts >>= fun fl => pure (mapF ret fl)).run p) ∧
  (∀ Γ env ret b sts, EnvT Γ env → chkB b sts = true → sOkB (progSig p) (progArgs p) Γ ret b = true →
    (runBodyR rp d env ret b).run p = (runBodyD d env ret sts).run p) ∧
  (∀ rf dec vs, chkFn rf dec = true → bindsOk (progSig p) (progArgs p) rf = true →
    StableArgs dec.params vs → (callR rp d rf vs).run p = (callFnD d dec vs).run p) ∧
  (∀ Γ ret outer b sts, EnvT Γ outer → chkB b sts = true →
    sOkB (progSig p) (progArgs p) Γ ret b = true →
    (runLoopR rp d outer b).run p = (runLoopD d outer sts >>= fun fl => pure (mapF ret fl)).run p)

/-- Arguments bound at types `ts`: the IR's values, bound at `ts`. -/
theorem mapM_bnd {rp : RP} {p : Program} {d : Nat} {env : Env} {Γ : TGam}
    (hBd : ∀ t r e, chkE r e = true → BOk (progSig p) (progArgs p) Γ t r →
      (evalRE rp d env r).run p = (evalExprD d env e >>= fun v => pure (coerce t v)).run p) :
    ∀ {ts : List Ty} {rs : List RExpr} {es : List Expr},
      FA (fun t r => BOk (progSig p) (progArgs p) Γ t r) ts rs → FA (fun r e => chkE r e = true) rs es →
      (rs.mapM (evalRE rp d env)).run p = (es.mapM (evalExprD d env) >>= fun vs => pure (coerceTs ts vs)).run p
  | [], [], [], .nil, .nil => by simp [coerceTs]
  | t :: ts, r :: rs, e :: es, .cons h1 h2, .cons h3 h4 => by
    simp only [List.mapM_cons]
    calc ((evalRE rp d env r >>= fun v => rs.mapM (evalRE rp d env) >>= fun vs => pure (v :: vs))).run p
        = ((evalExprD d env e >>= fun v => pure (coerce t v)) >>= fun v =>
            rs.mapM (evalRE rp d env) >>= fun vs => pure (v :: vs)).run p :=
          Rust.bind_congr (hBd t r e h3 h1) (fun _ => rfl)
      _ = (evalExprD d env e >>= fun v => rs.mapM (evalRE rp d env) >>= fun vs => pure (coerce t v :: vs)).run p := by
          simp only [bind_assoc, pure_bind]
      _ = (evalExprD d env e >>= fun v =>
            (es.mapM (evalExprD d env) >>= fun ws => pure (coerceTs ts ws)) >>= fun vs => pure (coerce t v :: vs)).run p :=
          Rust.bind_congr rfl (fun v => Rust.bind_congr (mapM_bnd hBd h2 h4) (fun _ => rfl))
      _ = _ := by simp only [bind_assoc, pure_bind, coerceTs]

theorem mapM_eOk {rp : RP} {p : Program} {d : Nat} {env : Env} {Γ : TGam}
    (hE : ∀ r e, chkE r e = true → eOk (progSig p) (progArgs p) Γ r = true →
      (evalRE rp d env r).run p = (evalExprD d env e).run p)
    {rs : List RExpr} {es : List Expr}
    (h : FA (fun r e => chkE r e = true ∧ eOk (progSig p) (progArgs p) Γ r = true) rs es) :
    (rs.mapM (evalRE rp d env)).run p = (es.mapM (evalExprD d env)).run p :=
  mapM_congr (rel := fun r e => chkE r e = true ∧ eOk (progSig p) (progArgs p) Γ r = true)
    (fun a b hab => hE a b hab.1 hab.2) h

theorem mapM_length_ok {p : Program} {d : Nat} {env : Env} {es : List Expr} {s s' : EvalState} {vs : List Val}
    (h : runM (es.mapM (evalExprD d env)) p s = .ok (vs, s')) : vs.length = es.length :=
  (FA_length (mapM_ok_FA h)).symm

theorem progArgs_some {p : Program} {f : Name} {ts : List Ty} (h : progArgs p f = some ts) :
    ∃ dec, p.fns[f]? = some dec ∧ ts = dec.params.map (·.2) := by
  simp only [progArgs, Option.map_eq_some_iff] at h
  obtain ⟨dec, hd, rfl⟩ := h
  exact ⟨dec, hd, rfl⟩

theorem progArgs_none {p : Program} {f : Name} (h : progArgs p f = none) : p.fns[f]? = none := by
  simpa [progArgs] using h

/-- Expressions other than a conversion. -/
theorem E_nc {rp : RP} {p : Program} {d : Nat} (hv : Valid rp p) (IH : Sound rp p d) :
    ∀ Γ env r e, NoCoerce r → EnvT Γ env → chkE r e = true → eOk (progSig p) (progArgs p) Γ r = true →
      (evalRE rp (d + 1) env r).run p = (evalExprD (d + 1) env e).run p := by
  obtain ⟨hE, hBd, hS, hB, hSc, hBo, hCa, hLo⟩ := IH
  intro Γ env r e hnd hT h' ho
  cases r with
  | coerce => exact hnd.elim
  | var x id =>
    cases e <;> simp [chkE] at h'
    subst h'
    simp [evalRE, evalExprD, stripR, convsOf, applyConvs]
  | lit l txt pr =>
    cases e <;> simp [chkE] at h'
    have := litEq_eq _ _ h'
    subst this
    simp [evalRE, evalExprD, stripR, convsOf, applyConvs]
  | field r1 f txt =>
    cases e <;> simp [chkE] at h'
    rename_i e1 g
    obtain ⟨hf, h1⟩ := h'
    subst hf
    unfold eOk at ho
    simp only [evalRE, evalExprD, stripR, convsOf, applyConvs, bind_pure]
    apply Rust.bind_congr (hE _ _ _ _ hT h1 ho)
    intro v; rfl
  | prim op form args =>
    cases e <;> simp [chkE] at h'
    rename_i op' bs
    obtain ⟨ho', h1⟩ := h'
    subst ho'
    unfold eOk at ho
    simp only [Bool.and_eq_true] at ho
    have hfa := esOk_FA h1 ho.2
    by_cases hA : ∃ a b, op = .bool_and ∧ args = [a, b]
    · obtain ⟨a, b, rfl, rfl⟩ := hA
      cases hfa with
      | cons ha hr =>
      cases hr with
      | cons hb hr =>
      cases hr
      rename_i a' b'
      simp only [evalRE, evalExprD, stripR, convsOf, applyConvs, bind_pure]
      apply Rust.bind_congr (hE _ env a a' hT ha.1 ha.2)
      intro v
      apply Rust.bind_congr rfl
      intro c
      cases c
      · rfl
      · simp only [↓reduceIte]
        apply Rust.bind_congr (hE _ env b b' hT hb.1 hb.2)
        intro w; rfl
    by_cases hO : ∃ a b, op = .bool_or ∧ args = [a, b]
    · obtain ⟨a, b, rfl, rfl⟩ := hO
      cases hfa with
      | cons ha hr =>
      cases hr with
      | cons hb hr =>
      cases hr
      rename_i a' b'
      simp only [evalRE, evalExprD, stripR, convsOf, applyConvs, bind_pure]
      apply Rust.bind_congr (hE _ env a a' hT ha.1 ha.2)
      intro v
      apply Rust.bind_congr rfl
      intro c
      cases c
      · simp only [Bool.false_eq_true, ↓reduceIte]
        apply Rust.bind_congr (hE _ env b b' hT hb.1 hb.2)
        intro w; rfl
      · rfl
    have hbs : ∀ a b, ¬ (op = .bool_and ∧ bs = [a, b]) := by
      intro a b ⟨h1, h2⟩; subst h1; subst h2
      cases hfa with
      | cons ha hr => cases hr with
        | cons hb hr => cases hr; exact hA ⟨_, _, rfl, rfl⟩
    have hbs' : ∀ a b, ¬ (op = .bool_or ∧ bs = [a, b]) := by
      intro a b ⟨h1, h2⟩; subst h1; subst h2
      cases hfa with
      | cons ha hr => cases hr with
        | cons hb hr => cases hr; exact hO ⟨_, _, rfl, rfl⟩
    rw [evalRE_prim_gen _ _ _ _ _ _ (fun a b h => hA ⟨a, b, h⟩) (fun a b h => hO ⟨a, b, h⟩),
      evalExprD_prim_gen _ _ _ _ hbs hbs']
    apply Rust.bind_congr (mapM_eOk (hE Γ env · · hT) hfa)
    intro vs; rfl
  | call f id args =>
    cases e <;> simp [chkE] at h'
    rename_i g bs
    obtain ⟨hf, h1⟩ := h'
    subst hf
    unfold eOk at ho
    simp only [evalRE, evalExprD, stripR, convsOf, applyConvs, bind_pure]
    cases hag : progArgs p f with
    | none =>
      simp only [hag] at ho
      have hnone := progArgs_none hag
      have hrp : rp f = none := by
        cases hr : rp f with
        | none => rfl
        | some rf =>
          obtain ⟨dec, hdec, -⟩ := hv f rf hr
          rw [hnone] at hdec; cases hdec
      apply Rust.bind_congr (mapM_eOk (hE Γ env · · hT) (esOk_FA h1 ho))
      intro vs
      simp only [hrp]
      try rfl
    | some ts =>
      simp only [hag, Bool.and_eq_true, beq_iff_eq] at ho
      obtain ⟨hlen, hargs⟩ := ho
      obtain ⟨dec, hdec, rfl⟩ := progArgs_some hag
      have hm := mapM_bnd (fun t r e => hBd Γ env t r e hT) (argsOk_FA hlen hargs) (chkEs_FA' _ _ h1)
      calc _ = ((bs.mapM (evalExprD d env) >>= fun vs => pure (coerceTs (dec.params.map (·.2)) vs)) >>= fun vs =>
              match rp f with
              | some rf => callR rp d rf vs
              | none => do
                let p ← read
                match p.fns[f]? with
                | some dec => callFnD d dec vs
                | none => refuse s!"call of {f.toString}" "no function of that name in the program").run p :=
            Rust.bind_congr hm (fun _ => rfl)
        _ = _ := by
          rw [bind_assoc]
          apply Rust.bind_congr rfl
          intro vs
          simp only [pure_bind]
          cases hrp : rp f with
          | some rf =>
            obtain ⟨dec', hdec', hchk, hbo⟩ := hv f rf hrp
            rw [hdec] at hdec'; cases hdec'
            refine (hCa rf dec _ hchk hbo (stable_coerceTs _ _)).trans ?_
            show (callFnD d dec _).run p = (match p.fns[f]? with
              | some dec => callFnD d dec vs
              | none => refuse s!"call of {f.toString}" "no function of that name in the program").run p
            rw [hdec]; simp only [callFnD_coerceTs]
          | none =>
            show (match p.fns[f]? with
              | some dec => callFnD d dec _
              | none => refuse s!"call of {f.toString}" "no function of that name in the program").run p =
              (match p.fns[f]? with
              | some dec => callFnD d dec vs
              | none => refuse s!"call of {f.toString}" "no function of that name in the program").run p
            rw [hdec]; simp only [callFnD_coerceTs]
  | apply f as =>
    cases e <;> simp [chkE] at h'
    rename_i g bs
    obtain ⟨h1, h2⟩ := h'
    unfold eOk at ho
    simp only [Bool.and_eq_true] at ho
    simp only [evalRE, evalExprD, stripR, convsOf, applyConvs, bind_pure]
    apply Rust.bind_congr (hE _ _ _ _ hT h1 ho.1)
    intro fv
    apply Rust.bind_congr (mapM_eOk (hE Γ env · · hT) (esOk_FA h2 ho.2))
    intro vs; rfl
  | lam ps r ids cv b =>
    cases e <;> simp [chkE] at h'
    rename_i ps' r' b'
    obtain ⟨⟨h1, h2⟩, h3⟩ := h'
    have e1 := paramsEq_eq _ _ h1
    have e2 := tyEq_eq _ _ h2
    have e3 := chkB_toIR b _ h3
    subst e1; subst e2; subst e3
    simp [evalRE, evalExprD, stripR, convsOf, applyConvs]
  | construct ty c how fs =>
    cases e <;> simp [chkE] at h'
    rename_i t' c' as
    obtain ⟨⟨ht, hc⟩, h1⟩ := h'
    subst ht; subst hc
    unfold eOk at ho
    simp only [evalRE, evalExprD, stripR, convsOf, applyConvs, bind_pure]
    apply Rust.bind_congr
    · apply mapM_congr (rel := fun (t : RField) (u : String × Expr) => (match t with
        | .mk f _ r => f = u.1 ∧ chkE r u.2 = true ∧ eOk (progSig p) (progArgs p) Γ r = true))
      · rintro ⟨f, txt, r⟩ ⟨n, e⟩ ⟨hf, he, heo⟩
        simp only at hf
        subst hf
        apply Rust.bind_congr (hE _ _ _ _ hT he heo)
        intro v; rfl
      · exact fsOk_FA h1 ho
    · intro vs; rfl

theorem E_step {rp : RP} {p : Program} {d : Nat} (hv : Valid rp p) (IH : Sound rp p d) :
    ∀ r Γ env e, EnvT Γ env → chkE r e = true → eOk (progSig p) (progArgs p) Γ r = true →
      (evalRE rp (d + 1) env r).run p = (evalExprD (d + 1) env e).run p
  | .coerce arr fn r', Γ, env, e, hT, hc, ho => by
    unfold eOk at ho
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at ho
    obtain ⟨⟨⟨harr, hfn⟩, hst⟩, ho'⟩ := ho
    subst harr
    have hc' : chkE r' e = true := by simpa [chkE] using hc
    rw [evalRE_coerce]
    conv => rhs; rw [← bind_pure (evalExprD (d + 1) env e)]
    apply bind_congr_inv (E_step hv IH r' Γ env e hT hc' ho') (P := Stable (.list .unit))
      (fun s a s' h => stableR_sound _ hT hc' hst h)
    intro v hsv
    rw [convR_list hfn .unit v, hsv]
  | .var .., Γ, env, e, hT, hc, ho => E_nc hv IH Γ env _ e trivial hT hc ho
  | .lit .., Γ, env, e, hT, hc, ho => E_nc hv IH Γ env _ e trivial hT hc ho
  | .call .., Γ, env, e, hT, hc, ho => E_nc hv IH Γ env _ e trivial hT hc ho
  | .prim .., Γ, env, e, hT, hc, ho => E_nc hv IH Γ env _ e trivial hT hc ho
  | .field .., Γ, env, e, hT, hc, ho => E_nc hv IH Γ env _ e trivial hT hc ho
  | .construct .., Γ, env, e, hT, hc, ho => E_nc hv IH Γ env _ e trivial hT hc ho
  | .lam .., Γ, env, e, hT, hc, ho => E_nc hv IH Γ env _ e trivial hT hc ho
  | .apply .., Γ, env, e, hT, hc, ho => E_nc hv IH Γ env _ e trivial hT hc ho

theorem Bd_step {rp : RP} {p : Program} {d : Nat} (hv : Valid rp p) (IH : Sound rp p d) :
    ∀ Γ env t r e, EnvT Γ env → chkE r e = true → BOk (progSig p) (progArgs p) Γ t r →
      (evalRE rp (d + 1) env r).run p = (evalExprD (d + 1) env e >>= fun v => pure (coerce t v)).run p := by
  intro Γ env t r e hT hc hb
  cases r
  case coerce arr fn r' =>
    obtain ⟨hconv, ho⟩ := hb
    have hc' : chkE r' e = true := by simpa [chkE] using hc
    rw [evalRE_coerce]
    cases arr with
    | false =>
      simp only [convAt, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hconv
      obtain ⟨hfn, hcls⟩ := hconv
      apply bind_congr_inv (E_step hv IH r' Γ env e hT hc' ho) (P := fun _ => True) (fun _ _ _ _ => trivial)
      intro v _
      rw [convR_list hfn .unit v, coerce_cls (t := .list .unit) (t' := t) (by rw [hcls]; rfl)]
    | true =>
      simp only [convAt, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hconv
      obtain ⟨⟨hfn, hcls⟩, hseq⟩ := hconv
      apply bind_congr_inv (E_step hv IH r' Γ env e hT hc' ho) (P := fun v => IsList v ∨ IsArr v)
        (fun s a s' h => seqR_sound hc' hseq h)
      intro v hsv
      rw [convR_array hfn .unit hsv, coerce_cls (t := .array .unit) (t' := t) (by rw [hcls]; rfl)]
  all_goals
    obtain ⟨hst, ho⟩ := hb
    rw [bind_pure_fix (fun s a s' h => stableR_sound _ hT hc hst h)]
    exact E_nc hv IH Γ env _ e trivial hT hc ho

/-- An action equal to another followed by a conversion, followed by `K`. -/
theorem bind_conv {α β γ : Type} {x : EvalM α} {y : EvalM β} {c : β → α} {K : α → EvalM γ} {p : Program}
    (hx : x.run p = (y >>= fun v => pure (c v)).run p) :
    (x >>= K).run p = (y >>= fun v => K (c v)).run p := by
  rw [Rust.bind_congr hx (fun _ => rfl)]
  simp only [bind_assoc, pure_bind]

theorem asOk_FA {sig : Name → Option Ty} {args : Name → Option (List Ty)} {Γ : TGam} :
    ∀ {ts : List RAssign} {us : List (String × Expr)}, chkAssign ts us = true → asOk sig args Γ ts = true →
      FA (fun (t : RAssign) (u : String × Expr) => t.x = u.1 ∧ chkE t.e u.2 = true ∧
        eOk sig args Γ t.e = true) ts us
  | [], [], _, _ => .nil
  | .mk x id r :: ts, (n, e) :: us, hc, ho => by
    simp only [chkAssign, Bool.and_eq_true] at hc
    simp only [asOk, Bool.and_eq_true] at ho
    exact .cons ⟨by simpa using hc.1.1, hc.1.2, ho.1.1⟩ (asOk_FA hc.2 ho.2)
  | [], _ :: _, hc, _ | _ :: _, [], hc, _ => by simp [chkAssign] at hc

theorem S_step {rp : RP} {p : Program} {d : Nat} (_hv : Valid rp p) (IH : Sound rp p d) :
    ∀ Γ ret env s st, EnvT Γ env → chkS s st = true → sOk (progSig p) (progArgs p) Γ ret s = true →
      (execStmtR rp (d + 1) env s).run p = (execStmtD (d + 1) env st >>= fun fl => pure (mapF ret fl)).run p := by
  obtain ⟨hE, hBd, hS, hB, hSc, hBo, hCa, hLo⟩ := IH
  intro Γ ret env s st hT h' ho
  cases s with
  | «local» x id ty m e =>
    have hb := sOk_local ho
    cases st <;> simp [chkS] at h' <;> obtain ⟨⟨⟨hm, hx⟩, hty⟩, h1⟩ := h' <;> subst hx <;>
      (have hty := tyEq_eq _ _ hty; subst hty) <;>
      simp only [execStmtR, execStmtD, bind_assoc, pure_bind, mapF] <;>
      (apply Rust.bind_congr rfl; intro _; exact bind_conv (hBd _ _ _ _ _ hT h1 hb))
  | declare x ty =>
    cases st <;> simp [chkS] at h'
    obtain ⟨h1, -⟩ := h'
    subst h1
    simp only [execStmtR, execStmtD, bind_assoc, pure_bind, mapF]
  | assign ts =>
    cases st <;> simp [chkS] at h'
    rename_i us
    unfold sOk at ho
    simp only [execStmtR, execStmtD, bind_assoc, pure_bind, mapF]
    apply Rust.bind_congr rfl; intro _
    apply Rust.bind_congr
    · apply mapM_congr (rel := fun (t : RAssign) (u : String × Expr) => t.x = u.1 ∧ chkE t.e u.2 = true ∧
        eOk (progSig p) (progArgs p) Γ t.e = true)
      · rintro t ⟨n, e⟩ ⟨hx, he, heo⟩
        simp only at hx
        subst hx
        apply Rust.bind_congr (hE _ _ _ _ hT he heo)
        intro v; rfl
      · exact asOk_FA h' ho
    · intro vs; rfl
  | if_ c t e =>
    cases st <;> simp [chkS] at h'
    obtain ⟨⟨h1, h2⟩, h3⟩ := h'
    unfold sOk at ho
    simp only [Bool.and_eq_true] at ho
    obtain ⟨⟨hoc, hot⟩, hoe⟩ := ho
    simp only [execStmtR, execStmtD, bind_assoc]
    apply Rust.bind_congr rfl; intro _
    apply Rust.bind_congr (hE _ _ _ _ hT h1 hoc)
    intro v
    match v with
    | .bool true => exact hSc _ _ _ _ _ _ hT h2 hot
    | .bool false => exact hSc _ _ _ _ _ _ hT h3 hoe
    | .nat _ | .int _ | .uint .. | .sint .. | .float _ | .str _ | .char _ | .unit | .list _ | .array _
    | .opt _ | .exc _ | .prod .. | .map _ | .tmap _ | .rec_ .. | .fn .. | .undef => rfl
  | match_ sc mty arms dflt how =>
    cases st <;> simp [chkS] at h'
    rename_i e mty' arms' d'
    obtain ⟨⟨⟨h1, -⟩, h2⟩, h3⟩ := h'
    unfold sOk at ho
    simp only [Bool.and_eq_true] at ho
    obtain ⟨⟨hosc, hoarms⟩, hod⟩ := ho
    rw [execStmtD_match]
    simp only [execStmtR, bind_assoc]
    apply Rust.bind_congr rfl; intro _
    apply Rust.bind_congr (hE _ _ _ _ hT h1 hosc)
    intro v
    apply Rust.bind_congr rfl
    rintro ⟨c, fs⟩
    dsimp only
    rcases find_rel _ (RArm.isCtor c) (ictor c)
        (by rintro ⟨c1, _, _, _, _⟩ ⟨c2, _, _⟩ ⟨hc, -, -⟩; simp [hc, RArm.isCtor, ictor]) (chkArms_FA' _ _ h2) with
      ⟨hn1, hn2⟩ | ⟨a, b, hf1, hf2, hab⟩
    · rw [hn1, hn2]
      cases dflt with
      | none => cases d' with
        | none => rfl
        | some _ => simp [chkD] at h3
      | some b => cases d' with
        | none => simp [chkD] at h3
        | some b' => exact hSc _ _ _ _ _ _ hT (by simpa [chkD] using h3) (by simpa using hod)
    · rw [hf1, hf2]
      have hmem := List.mem_of_find?_eq_some hf1
      obtain ⟨c1, bs, pat, pre, body⟩ := a
      obtain ⟨c2, bs', body'⟩ := b
      obtain ⟨-, rfl, hb⟩ := hab
      obtain ⟨hbs, hsb⟩ := armsOk_mem hoarms _ hmem
      simp only [bind_assoc]
      refine bind_congr_inv rfl (P := EnvT Γ) (fun s a s' h => binds_EnvT hT hbs (by exact h)) ?_
      intro env' hT'
      exact hSc _ _ _ _ _ _ hT' hb hsb
  | loop _ b =>
    cases st <;> simp [chkS] at h'
    unfold sOk at ho
    simp only [execStmtR, execStmtD]
    exact hLo _ _ _ _ _ hT h' ho
  | continue_ =>
    cases st <;> simp [chkS] at h'
    simp only [execStmtR, execStmtD, pure_bind, mapF]
  | ret imp e =>
    cases st <;> simp [chkS] at h'
    simp only [execStmtR, execStmtD, bind_assoc, pure_bind, mapF]
    exact bind_conv (hBd _ _ _ _ _ hT h' (sOk_ret ho))
  | unreachable tl =>
    cases st <;> simp [chkS] at h'
    rfl

theorem step {rp : RP} {p : Program} {d : Nat} (hv : Valid rp p) (IH : Sound rp p d) :
    Sound rp p (d + 1) := by
  have IHd := IH
  obtain ⟨hE, hBd, hS, hB, hSc, hBo, hCa, hLo⟩ := id IHd
  refine ⟨fun Γ env r e => E_step hv IHd r Γ env e, Bd_step hv IHd, S_step hv IHd, ?_, ?_, ?_, ?_, ?_⟩
  · -- blocks
    intro Γ ret env b sts hT h hs
    cases b with
    | nil => rw [chkB_nil' h]; simp only [execBlockR, execBlockD, pure_bind, mapF]
    | cons s ss =>
      obtain ⟨st, sts', rfl, h1, h2⟩ := chkB_cons' h
      obtain ⟨hs1, hs2⟩ := sOkB_cons hs
      simp only [execBlockR, execBlockD, bind_assoc]
      refine bind_conv (K := fun (fl : Flow) => match fl with
          | .next env' => execBlockR rp d env' ss
          | fl => pure fl) (hS _ _ _ _ _ hT h1 hs1) |>.trans ?_
      refine bind_congr_inv rfl (P := FlowT Γ)
        (fun s a s' h => (inv p Γ d).1 _ _ _ _ _ _ _ _ hT h1 hs1 h) ?_
      intro fl hfl
      cases fl with
      | next e => exact hB _ _ _ _ _ hfl h2 hs2
      | ret v => simp only [mapF, pure_bind]
      | cont e => simp only [mapF, pure_bind]
  · -- scoped blocks
    intro Γ ret outer inner b sts hT h hs
    simp only [scopedBlockR, scopedBlockD, bind_assoc]
    refine bind_conv (K := fun (fl : Flow) => match fl with
        | .next e => pure (Flow.next (e.drop (e.length - outer.length)))
        | .cont e => pure (Flow.cont (e.drop (e.length - outer.length)))
        | .ret v => pure (Flow.ret v)) (hB _ _ _ _ _ hT h hs) |>.trans ?_
    apply Rust.bind_congr rfl
    intro fl
    cases fl <;> simp only [mapF, pure_bind]
  · -- bodies
    intro Γ env ret b sts hT h hs
    simp only [runBodyR, runBodyD]
    refine bind_conv (K := fun (fl : Flow) => match fl with
        | .ret v => (pure v : EvalM Val)
        | .next _ => failWith "a body ended without returning"
        | .cont _ => failWith "continue outside a loop") (hB _ _ _ _ _ hT h hs) |>.trans ?_
    apply Rust.bind_congr rfl
    intro fl
    cases fl <;> rfl
  · -- calls
    intro rf dec vs hchk hbo hst
    simp only [chkFn, Bool.and_eq_true, beq_iff_eq] at hchk
    obtain ⟨⟨⟨hname, hps⟩, hret⟩, hbody⟩ := hchk
    have hps := paramsEq_eq _ _ hps
    have hret := tyEq_eq _ _ hret
    simp only [bindsOk, Bool.and_eq_true, List.all_eq_true] at hbo
    obtain ⟨hgo, hbo⟩ := hbo
    have hT : EnvT (gamOf (progSig p) rf.params rf.body)
        ((rf.params.zip vs).map fun ((n, t), v) => (n, coerce t v)) := by
      intro x v hm t ht
      obtain ⟨⟨⟨n, ty⟩, w⟩, hmz, he⟩ := List.mem_map.mp hm
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have hg := hgo (n, ty) (List.of_mem_zip hmz).1
      simp only [gOk, ht, beq_iff_eq] at hg
      exact (stable_coerce ty w).cls hg.symm
    rw [← hps] at hst
    simp only [callR, callFnD]
    rw [hname, ← hps, ← hret, zip_stable hst]
    apply Rust.bind_congr rfl; intro _
    split
    · apply Rust.bind_congr rfl; intro _
      apply tryCatch_congr
      exact hBo _ _ _ _ _ hT hbody hbo
    · apply tryCatch_congr
      exact hBo _ _ _ _ _ hT hbody hbo
  · -- loops
    intro Γ ret outer b sts hT h hs
    simp only [runLoopR, runLoopD, bind_assoc]
    apply Rust.bind_congr rfl; intro _
    refine bind_conv (K := fun (fl : Flow) => match fl with
        | .ret v => pure (Flow.ret v)
        | .next e | .cont e => runLoopR rp d e b) (hSc _ _ _ _ _ _ hT h hs) |>.trans ?_
    refine bind_congr_inv rfl (P := FlowT Γ)
      (fun s a s' h' => (inv p Γ d).2.2 _ _ _ _ _ _ _ _ _ hT h hs h') ?_
    intro fl hfl
    cases fl with
    | ret v => simp only [mapF, pure_bind]
    | next e => exact hLo _ _ _ _ _ hfl h hs
    | cont e => exact hLo _ _ _ _ _ hfl h hs

theorem sound_zero (rp : RP) (p : Program) : Sound rp p 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ env r e _ _ _; rfl
  · intro _ env t r e _ _ _; rfl
  · intro _ _ env s st _ _ _; rfl
  · intro _ _ env b sts _ h _
    cases b with
    | nil => rw [chkB_nil' h]; simp only [execBlockR, execBlockD, pure_bind, mapF]
    | cons s ss =>
      obtain ⟨st, sts', rfl, -, -⟩ := chkB_cons' h
      rfl
  · intros; rfl
  · intros; rfl
  · intros; rfl
  · intros; rfl

/-- At every depth, the Ruby evaluator and the IR evaluator do the same thing on a checked
tree, in an environment whose locals of `Γ` are stable. -/
theorem sound {rp : RP} {p : Program} (hv : Valid rp p) : ∀ d, Sound rp p d
  | 0 => sound_zero rp p
  | d + 1 => step hv (sound hv d)

/-! ## Lambdas -/

theorem EnvT.empty (env : Env) : EnvT [] env := fun _ _ _ _ ht => by simp at ht

/-- A lambda's parameters, bound and converted as `lamOk` accepts: as the IR binds them. -/
theorem lam_bound {conv : List (String × String)} :
    ∀ {ps : List (String × Ty)} {ids : List String} {args : List Val},
      ps.length = ids.length → ps.length = args.length →
      (∀ x ∈ ps.zip ids, (fun (((_, t), id) : (String × Ty) × String) =>
        if tyCls t == (0, 0) then (conv.lookup id).isNone
        else tyCls t == (1, 0) && match conv.lookup id with
          | some fn => isConvFn fn "as_list"
          | none => false) x = true) →
      (((ps.zip ids).zip args).mapM fun ((((n, _), id), v) : ((String × Ty) × String) × Val) =>
        match conv.lookup id with
        | some fn => do pure (n, ← convR (!isConv fn "as_list", fn) v)
        | none => (pure (n, v) : EvalM (String × Val))) =
        pure ((ps.zip args).map fun ((n, t), v) => (n, coerce t v))
  | [], [], [], _, _, _ => rfl
  | (n, t) :: ps, id :: ids, v :: args, hl1, hl2, hall => by
    have h1 := hall ((n, t), id) (by simp)
    have hrest := lam_bound (ps := ps) (ids := ids) (args := args) (by simpa using hl1)
      (by simpa using hl2) (fun x hx => hall x (by simp [hx]))
    simp only [List.zip_cons_cons, List.mapM_cons, List.map_cons, hrest]
    by_cases h0 : tyCls t = (0, 0)
    · simp only [h0, beq_self_eq_true, ↓reduceIte, Option.isNone_iff_eq_none] at h1
      simp only [h1, pure_bind, coerce_none h0]
    · have h0' : (tyCls t == (0, 0)) = false := by simpa using h0
      simp only [h0', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h1
      obtain ⟨hcls, hfn⟩ := h1
      cases hlk : conv.lookup id with
      | none => simp [hlk] at hfn
      | some fn =>
        simp only [hlk] at hfn
        have hfn' : isConv fn "as_list" = true := hfn
        simp only [hfn', Bool.not_true, convR, ↓reduceIte, pure_bind,
          rbAsList_eq .unit v, coerce_cls (t := .list .unit) (t' := t) (by rw [hcls]; rfl)]
  | [], _ :: _, _, hl1, _, _ | _ :: _, [], _, hl1, _, _ => by simp at hl1
  | [], [], _ :: _, _, hl2, _ | _ :: _, _ :: _, [], _, hl2, _ => by simp at hl2

/-- **A Ruby lambda means its IR closure.** For a lambda the check accepts (`lamOk`, its body
`sOkB` with no local known stable), calling it as Ruby does (`runLamR`) gives what the IR's
application of the closure of its IR body gives: the closure the semantics represents the
lambda value by. -/
theorem ruby_lambda_eq_ir {rp : RP} {p : Program} (hv : Valid rp p) (d : Nat)
    {ps : List (String × Ty)} {ret : Ty} {ids : List String} {conv : List (String × String)}
    {body : List RStmt} {b' : List Stmt} (hc : chkB body b' = true) (hok : lamOk ps ids conv = true)
    (hs : sOkB (progSig p) (progArgs p) [] ret body = true) (env : Env) (args : List Val) :
    (runLamR rp d ps ret ids conv body env args).run p = (applyValD d (.fn ps ret b' env) args).run p := by
  cases d with
  | zero => rfl
  | succ d =>
    simp only [lamOk, Bool.and_eq_true, List.all_eq_true] at hok
    obtain ⟨⟨⟨hl, -⟩, -⟩, hall⟩ := hok
    have hl : ps.length = ids.length := by simpa using hl
    simp only [runLamR, applyValD]
    apply Rust.bind_congr rfl; intro _
    by_cases ha : ps.length = args.length
    · have hne : (ps.length != args.length) = false := by simpa using ha
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have hb := lam_bound (conv := conv) hl ha hall
      simp only at hb
      erw [hb, pure_bind]
      exact (sound hv d).2.2.2.2.2.1 [] _ ret body b' (EnvT.empty _) hc hs
    · have hne : (ps.length != args.length) = true := by simpa using ha
      simp only [hne, ↓reduceIte]
      rfl

/-- **The Ruby AST means what the IR means.** `rf` is a tree `chkFn` accepted against the
declaration `dec` of the program `p`, every binding of which `bindsOk` accepted (whose other
trees, `rp`, are checked the same way): calling `rf` with `fuel` units of work, its arguments
in the form generated code takes them at its parameters' types (`evalCallR`), gives the same
value or the same fault as calling `dec` does, as `Eval.evalCall` does. -/
theorem ruby_eval_eq_ir {rp : RP} {p : Program} (hv : Valid rp p) {rf : RFn} {dec : FnDecl}
    (hdec : p.fns[rf.name]? = some dec) (hchk : chkFn rf dec = true)
    (hbo : bindsOk (progSig p) (progArgs p) rf = true) (args : List Val) (fuel : Nat) :
    evalCallR p rp rf args fuel = evalCall p rf.name args fuel := by
  have hps : rf.params = dec.params := by
    simp only [chkFn, Bool.and_eq_true] at hchk
    exact paramsEq_eq _ _ hchk.1.1.2
  simp only [evalCallR, evalCall, hdec]
  rw [(sound hv _).2.2.2.2.2.2.1 rf dec _ hchk hbo (by rw [hps]; exact stable_coerceTs _ _), hps,
    callFnD_coerceTs]
  rfl

end Correctness.Target.Ruby

/-- info: 'Correctness.Target.Ruby.ruby_eval_eq_ir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Correctness.Target.Ruby.ruby_eval_eq_ir

/-- info: 'Correctness.Target.Ruby.ruby_lambda_eq_ir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Correctness.Target.Ruby.ruby_lambda_eq_ir
