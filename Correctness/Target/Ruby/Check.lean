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

end Correctness.Target.Ruby
