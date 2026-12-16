import Correctness.Passes.Rel.EvalPrim
import Correctness.Eval.Fuel

/-!
# The emitted program returns what the plain program returns (link 2)

`evalCall_rel`: for two programs `q` (the one the backends print) and `p` (the
plain IR link 1 is about) with the same types, if every function of `q` is
either `p`'s or *simulated* by `p`'s (`FnsOk`: a run of its body in `q` that
returns is a run of `p`'s declaration, given that every smaller run of the
evaluator is), then a call of `q` that returns a value returns the same value
in `p`, with some fuel.

By induction on the depth index of the run in `q` (`Inv n`), as the fuel
monotonicity of Correctness/Eval/Fuel.lean: every depth-indexed function of the
evaluator, on the same syntax, is related across the two programs
(`RelAt`), and a call of a function by name runs `q`'s declaration on one
side and `p`'s on the other (`FnsRel`). The primitives are `evalPrim_rel`
(EvalPrim.lean). No hypothesis is left: only runs that return are related, so
neither the arity probes of `evalPrim` (`ProbeZero` in fuel monotonicity) nor
a run that runs out matter.

A pass then needs only its own lemma, for the one function it changed: the
self tail call loop's is Correctness/Passes/TailLoopRel.lean.
-/

namespace Correctness.Passes.Rel

open Leanto.IR Leanto.IR.Eval Correctness.Eval

variable {q p : Program}

/-! ## Fuel-free pieces of the evaluator -/

theorem pi_lookupVar (env : Env) (n : String) : PI q p (lookupVar env n) := by
  unfold lookupVar; pi_match

theorem pi_fieldOf (v : Val) (f : String) : PI q p (fieldOf v f) := by
  unfold fieldOf; pi_match

theorem pi_ctorOf (v : Val) : PI q p (ctorOf v) := by
  unfold ctorOf; pi_match

theorem pi_assignVar (env : Env) (n : String) (v : Val) : PI q p (assignVar env n v) := by
  unfold assignVar
  split
  · exact pi_bind (pi_failWith _) (fun _ => pi_pure _)
  · exact pi_bind (pi_pure _) (fun _ => pi_pure _)

theorem pi_foldlM {α β : Type} (f : β → α → EvalM β) (hf : ∀ b a, PI q p (f b a)) :
    ∀ (xs : List α) (init : β), PI q p (xs.foldlM f init)
  | [], init => by rw [List.foldlM_nil]; exact pi_pure init
  | a :: xs, init => by
    rw [List.foldlM_cons]
    exact pi_bind (hf init a) (fun b => pi_foldlM f hf xs b)

theorem relAt_c {α : Type} {c : EvalM α} (he : Equiv c) (hp : PI q p c) (n : Nat) :
    RelAt q p (fun _ => c) (fun _ => c) n := relAt_const he hp n

/-! ## Depth zero, and one more level -/

theorem rel_fault {α : Type} {X : EvalM α} (h : ∀ s, ∃ e, runM X q s = .error e) (Y : Nat → EvalM α) :
    Rel q p X Y := by
  intro s v s1 hr
  obtain ⟨e, he⟩ := h s
  rw [he] at hr; cases hr

theorem rel_depthExhausted {α : Type} (Y : Nat → EvalM α) : Rel q p (depthExhausted : EvalM α) Y :=
  rel_fault (fun s => ⟨_, runM_depthExhausted q s⟩) Y

/-- From the body at `n` to the family at `n+1`: `X (j+1) = B j` on the `q`
side and `Y (D+1) = C D` on the `p` side. -/
theorem relAt_succ_of {α : Type} {X Y B C : Nat → EvalM α} {n : Nat}
    (h0 : Rel q p (X 0) Y) (hB : RelAt q p B C n)
    (hX : ∀ j, X (j + 1) = B j) (hY : ∀ j, Y (j + 1) = C j) : RelAt q p X Y (n + 1) := by
  intro d hd
  cases d with
  | zero => exact h0
  | succ j =>
    rw [hX j]
    intro s v s1 hr
    obtain ⟨c, m, D0, h⟩ := hB j (by omega) s v s1 hr
    refine ⟨c, m, D0 + 1, fun K D hD => ?_⟩
    obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
    rw [hY D']
    exact h K D' (by omega)

/-! ## The induction -/

section
variable (q p)

/-- Every depth-indexed function of the evaluator, on the same syntax, related
up to `n`. -/
def SameInv (n : Nat) : Prop :=
  (∀ (env : Env) (e : Expr), RelAt q p (fun d => evalExprD d env e) (fun d => evalExprD d env e) n) ∧
  (∀ (dec : FnDecl) (args : List Val), RelAt q p (fun d => callFnD d dec args) (fun d => callFnD d dec args) n) ∧
  (∀ (fv : Val) (args : List Val), RelAt q p (fun d => applyValD d fv args) (fun d => applyValD d fv args) n) ∧
  (∀ (env : Env) (ret : Ty) (body : List Stmt),
    RelAt q p (fun d => runBodyD d env ret body) (fun d => runBodyD d env ret body) n) ∧
  (∀ (outer inner : Env) (b : List Stmt),
    RelAt q p (fun d => scopedBlockD d outer inner b) (fun d => scopedBlockD d outer inner b) n) ∧
  (∀ (env : Env) (stmts : List Stmt),
    RelAt q p (fun d => execBlockD d env stmts) (fun d => execBlockD d env stmts) n) ∧
  (∀ (env : Env) (st : Stmt), RelAt q p (fun d => execStmtD d env st) (fun d => execStmtD d env st) n) ∧
  (∀ (outer : Env) (body : List Stmt),
    RelAt q p (fun d => runLoopD d outer body) (fun d => runLoopD d outer body) n)

/-- A call by name: `q`'s declaration on one side, `p`'s on the other. -/
def FnsRel (n : Nat) : Prop :=
  ∀ (g : Lean.Name) (dq : FnDecl), q.fns[g]? = some dq → ∃ dp, p.fns[g]? = some dp ∧
    ∀ args, RelAt q p (fun d => callFnD d dq args) (fun d => callFnD d dp args) n

def Inv (n : Nat) : Prop := SameInv q p n ∧ FnsRel q p n

/-- What a pass must show of the functions it changed: each function of `q` is
`p`'s, or its calls are related one level up whenever everything is related
up to `n`. -/
def FnsOk : Prop :=
  ∀ (g : Lean.Name) (dq : FnDecl), q.fns[g]? = some dq → ∃ dp, p.fns[g]? = some dp ∧
    (dq = dp ∨ ∀ n, Inv q p n → ∀ args,
      RelAt q p (fun d => callFnD d dq args) (fun d => callFnD d dp args) (n + 1))
end

theorem relAt_mapM_eval {n : Nat} (hE : ∀ (env : Env) (e : Expr),
    RelAt q p (fun d => evalExprD d env e) (fun d => evalExprD d env e) n) (env : Env) (args : List Expr) :
    RelAt q p (fun d => args.mapM (evalExprD d env)) (fun d => args.mapM (evalExprD d env)) n :=
  relAt_mapM (fun a => hE env a) args

theorem relAt_boolOf (v : Val) (n : Nat) : RelAt q p (fun _ => boolOf v) (fun _ => boolOf v) n :=
  relAt_c (equiv_boolOf v) (pi_boolOf v) n

theorem relAt_prim_gen (hL : q.layouts = p.layouts) {n : Nat}
    (hE : ∀ (env : Env) (e : Expr), RelAt q p (fun d => evalExprD d env e) (fun d => evalExprD d env e) n)
    (hA : ∀ (f : Val) (xs : List Val), RelAt q p (fun j => applyValD j f xs) (fun j => applyValD j f xs) n)
    (env : Env) (op : Prim) (args : List Expr) :
    RelAt q p (fun j => do
      let vs ← args.mapM (evalExprD j env)
      evalPrim (applyValD j) op vs) (fun j => do
      let vs ← args.mapM (evalExprD j env)
      evalPrim (applyValD j) op vs) n :=
  relAt_bind (relAt_mapM_eval hE env args) (fun vs => evalPrim_rel hL hA op vs)

theorem relAt_prim_and {n : Nat}
    (hE : ∀ (env : Env) (e : Expr), RelAt q p (fun d => evalExprD d env e) (fun d => evalExprD d env e) n)
    (env : Env) (a b : Expr) :
    RelAt q p (fun j => evalExprD (j + 1) env (.prim .bool_and [a, b]))
      (fun j => evalExprD (j + 1) env (.prim .bool_and [a, b])) n := by
  have e : (fun j => evalExprD (j + 1) env (.prim .bool_and [a, b])) = (fun j : Nat => (do
      if (← boolOf (← evalExprD j env a)) then pure (Val.bool (← boolOf (← evalExprD j env b)))
      else pure (Val.bool false)) : Nat → EvalM Val) := rfl
  rw [e]
  refine relAt_bind (hE env a) (fun va => ?_)
  refine relAt_bind (relAt_boolOf va n) (fun t => ?_)
  cases t with
  | false => exact relAt_pure _ n
  | true => exact relAt_bind (hE env b) (fun vb => relAt_bind (relAt_boolOf vb n) (fun _ => relAt_pure _ n))

theorem relAt_prim_or {n : Nat}
    (hE : ∀ (env : Env) (e : Expr), RelAt q p (fun d => evalExprD d env e) (fun d => evalExprD d env e) n)
    (env : Env) (a b : Expr) :
    RelAt q p (fun j => evalExprD (j + 1) env (.prim .bool_or [a, b]))
      (fun j => evalExprD (j + 1) env (.prim .bool_or [a, b])) n := by
  have e : (fun j => evalExprD (j + 1) env (.prim .bool_or [a, b])) = (fun j : Nat => (do
      if (← boolOf (← evalExprD j env a)) then pure (Val.bool true)
      else pure (Val.bool (← boolOf (← evalExprD j env b)))) : Nat → EvalM Val) := rfl
  rw [e]
  refine relAt_bind (hE env a) (fun va => ?_)
  refine relAt_bind (relAt_boolOf va n) (fun t => ?_)
  cases t with
  | true => exact relAt_pure _ n
  | false => exact relAt_bind (hE env b) (fun vb => relAt_bind (relAt_boolOf vb n) (fun _ => relAt_pure _ n))

theorem relAt_prim_expr (hL : q.layouts = p.layouts) {n : Nat}
    (hE : ∀ (env : Env) (e : Expr), RelAt q p (fun d => evalExprD d env e) (fun d => evalExprD d env e) n)
    (hA : ∀ (f : Val) (xs : List Val), RelAt q p (fun j => applyValD j f xs) (fun j => applyValD j f xs) n)
    (env : Env) (op : Prim) (args : List Expr) :
    RelAt q p (fun j => evalExprD (j + 1) env (.prim op args)) (fun j => evalExprD (j + 1) env (.prim op args)) n := by
  cases op
  all_goals first
    | exact relAt_prim_gen hL hE hA env _ args
    | (rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;>
        first
        | exact relAt_prim_and hE env a b
        | exact relAt_prim_or hE env a b
        | exact relAt_prim_gen hL hE hA env _ _)

theorem step_expr (hL : q.layouts = p.layouts) {n : Nat} (h : Inv q p n) (env : Env) (e : Expr) :
    RelAt q p (fun j => evalExprD (j + 1) env e) (fun j => evalExprD (j + 1) env e) n := by
  obtain ⟨⟨hE, _, hA, _, _, _, _, _⟩, hF⟩ := h
  cases e with
  | var x =>
    simp only [evalExprD]
    exact relAt_c equiv_lookupVar (pi_lookupVar _ _) n
  | lit l =>
    simp only [evalExprD]
    exact relAt_pure _ n
  | call f args =>
    simp only [evalExprD]
    refine relAt_bind (relAt_mapM_eval hE env args) (fun vs => ?_)
    intro d hd s v s1 hr
    rw [runM_bind_ok _ _ q s q s rfl] at hr
    cases hq : q.fns[f]? with
    | none =>
      rw [hq] at hr
      cases hr
    | some dq =>
      rw [hq] at hr
      obtain ⟨dp, hp, hrel⟩ := hF f dq hq
      obtain ⟨c, m, D0, hY⟩ := hrel vs d hd s v s1 hr
      refine ⟨c, m, D0, fun K D hD => ?_⟩
      rw [runM_bind_ok _ _ p _ p _ rfl]
      simp only [hp]
      exact hY K D hD
  | prim op args => exact relAt_prim_expr hL hE hA env op args
  | apply f args =>
    simp only [evalExprD]
    exact relAt_bind (hE env f) (fun fv =>
      relAt_bind (relAt_mapM_eval hE env args) (fun vs => hA fv vs))
  | field x f =>
    simp only [evalExprD]
    exact relAt_bind (hE env x) (fun v => relAt_c equiv_fieldOf (pi_fieldOf _ _) n)
  | construct ty c args =>
    simp only [evalExprD]
    have hG : ∀ x : String × Expr, RelAt q p (fun d => do
        let v ← evalExprD d env x.2
        pure (x.1, v) : Nat → EvalM (String × Val)) (fun d => do
        let v ← evalExprD d env x.2
        pure (x.1, v) : Nat → EvalM (String × Val)) n :=
      fun x => relAt_bind (hE env x.2) (fun v => relAt_pure _ n)
    exact relAt_bind (relAt_mapM hG args) (fun fs => relAt_pure _ n)
  | lambda ps ret body =>
    simp only [evalExprD]
    exact relAt_pure _ n

/-- `if c then failWith msg` before the rest of a block, as `do` elaborates it. -/
theorem relAt_guard {α : Type} {c : Prop} [Decidable c] {msg : String} {K K' : Nat → EvalM α} {n : Nat}
    (hK : RelAt q p K K' n) :
    RelAt q p (fun j => if c then ((failWith msg : EvalM PUnit) >>= fun _ => K j)
        else ((pure PUnit.unit : EvalM PUnit) >>= fun _ => K j))
      (fun j => if c then ((failWith msg : EvalM PUnit) >>= fun _ => K' j)
        else ((pure PUnit.unit : EvalM PUnit) >>= fun _ => K' j)) n := by
  apply relAt_ite
  · exact relAt_bind (relAt_throw _ n) (fun _ => hK)
  · exact relAt_bind (relAt_pure _ n) (fun _ => hK)

theorem relAt_tick (n : Nat) : RelAt q p (fun _ => tick) (fun _ => tick) n :=
  relAt_c equiv_tick pi_tick n

theorem relAt_try_path {α : Type} {X Y : Nat → EvalM α} {n : Nat} (hX : RelAt q p X Y n) (nm : String) :
    RelAt q p (fun d => tryCatch (X d) (fun e => throw { e with path := e.path ++ [nm] }))
      (fun d => tryCatch (Y d) (fun e => throw { e with path := e.path ++ [nm] })) n :=
  fun d hd => rel_try (hX d hd) (fun e s r h => by cases h)

/-- A call of a given declaration (the body, one level down). -/
theorem relAt_callBody {n : Nat} (hR : ∀ (env : Env) (ret : Ty) (body : List Stmt),
      RelAt q p (fun d => runBodyD d env ret body) (fun d => runBodyD d env ret body) n)
    (dq dp : FnDecl) (args : List Val) (hps : dq.params = dp.params) (hret : dq.ret = dp.ret)
    (hnm : dq.name = dp.name)
    (hB : ∀ env, RelAt q p (fun d => runBodyD d env dq.ret dq.body) (fun d => runBodyD d env dp.ret dp.body) n) :
    RelAt q p (fun j => callFnD (j + 1) dq args) (fun j => callFnD (j + 1) dp args) n := by
  simp only [callFnD]
  rw [hps, hnm]
  refine relAt_bind (relAt_tick n) (fun _ => ?_)
  exact relAt_guard (relAt_try_path (hB _) _)

theorem step_call {n : Nat} (h : Inv q p n) (dec : FnDecl) (args : List Val) :
    RelAt q p (fun j => callFnD (j + 1) dec args) (fun j => callFnD (j + 1) dec args) n :=
  relAt_callBody h.1.2.2.2.1 dec dec args rfl rfl rfl (fun env => h.1.2.2.2.1 env _ _)

theorem step_apply {n : Nat} (h : Inv q p n) (fv : Val) (args : List Val) :
    RelAt q p (fun j => applyValD (j + 1) fv args) (fun j => applyValD (j + 1) fv args) n := by
  obtain ⟨⟨_, _, _, hR, _, _, _, _⟩, _⟩ := h
  cases fv with
  | fn ps ret body env =>
    simp only [applyValD]
    refine relAt_bind (relAt_tick n) (fun _ => ?_)
    exact relAt_guard (hR _ _ _)
  | _ => simp only [applyValD]; exact relAt_throw _ n

theorem step_runBody {n : Nat} (h : Inv q p n) (env : Env) (ret : Ty) (body : List Stmt) :
    RelAt q p (fun j => runBodyD (j + 1) env ret body) (fun j => runBodyD (j + 1) env ret body) n := by
  obtain ⟨⟨_, _, _, _, _, hB, _, _⟩, _⟩ := h
  simp only [runBodyD]
  refine relAt_bind (hB env body) (fun fl => ?_)
  cases fl with
  | next e => exact relAt_throw _ n
  | ret v => exact relAt_pure _ n
  | cont e => exact relAt_throw _ n

theorem step_scoped {n : Nat} (h : Inv q p n) (outer inner : Env) (b : List Stmt) :
    RelAt q p (fun j => scopedBlockD (j + 1) outer inner b) (fun j => scopedBlockD (j + 1) outer inner b) n := by
  obtain ⟨⟨_, _, _, _, _, hB, _, _⟩, _⟩ := h
  simp only [scopedBlockD]
  refine relAt_bind (hB inner b) (fun fl => ?_)
  cases fl with
  | next e => exact relAt_pure _ n
  | cont e => exact relAt_pure _ n
  | ret v => exact relAt_pure _ n

theorem step_execBlock {n : Nat} (h : Inv q p n) (env : Env) (stmts : List Stmt) :
    RelAt q p (fun j => execBlockD (j + 1) env stmts) (fun j => execBlockD (j + 1) env stmts) n := by
  obtain ⟨⟨_, _, _, _, _, hB, hX, _⟩, _⟩ := h
  cases stmts with
  | nil => simp only [execBlockD]; exact relAt_pure _ n
  | cons st rest =>
    simp only [execBlockD]
    refine relAt_bind (hX env st) (fun fl => ?_)
    cases fl with
    | next env' => exact hB env' rest
    | ret v => exact relAt_pure _ n
    | cont e => exact relAt_pure _ n

theorem step_loop {n : Nat} (h : Inv q p n) (outer : Env) (body : List Stmt) :
    RelAt q p (fun j => runLoopD (j + 1) outer body) (fun j => runLoopD (j + 1) outer body) n := by
  obtain ⟨⟨_, _, _, _, hS, _, _, hL⟩, _⟩ := h
  simp only [runLoopD]
  refine relAt_bind (relAt_tick n) (fun _ => ?_)
  refine relAt_bind (hS outer outer body) (fun fl => ?_)
  cases fl with
  | next e => exact hL e body
  | cont e => exact hL e body
  | ret v => exact relAt_pure _ n

theorem pi_bindFields (c : String) (fs : List (String × Val)) (binds : List (String × String)) (env : Env) :
    PI q p (binds.foldlM (init := env) fun env (f, l) =>
      match fs.lookup f with
      | some v => pure ((l, v) :: env)
      | none => failWith s!"a match on {c} binds {f}, which it does not have") :=
  pi_foldlM _ (fun b a => by obtain ⟨f, l⟩ := a; dsimp only; pi_match) binds env

theorem step_stmt {n : Nat} (h : Inv q p n) (env : Env) (st : Stmt) :
    RelAt q p (fun j => execStmtD (j + 1) env st) (fun j => execStmtD (j + 1) env st) n := by
  obtain ⟨⟨hE, _, _, _, hS, hB, _, hL⟩, _⟩ := h
  cases st with
  | let_ x ty e =>
    simp only [execStmtD]
    refine relAt_bind (relAt_tick n) (fun _ => ?_)
    exact relAt_bind (hE env e) (fun v => relAt_pure _ n)
  | declare x ty =>
    simp only [execStmtD]
    exact relAt_bind (relAt_tick n) (fun _ => relAt_pure _ n)
  | var_ x ty e =>
    simp only [execStmtD]
    refine relAt_bind (relAt_tick n) (fun _ => ?_)
    exact relAt_bind (hE env e) (fun v => relAt_pure _ n)
  | assign ts =>
    simp only [execStmtD]
    have hG : ∀ x : String × Expr, RelAt q p (fun d => do
        let v ← evalExprD d env x.2
        pure (x.1, v) : Nat → EvalM (String × Val)) (fun d => do
        let v ← evalExprD d env x.2
        pure (x.1, v) : Nat → EvalM (String × Val)) n :=
      fun x => relAt_bind (hE env x.2) (fun v => relAt_pure _ n)
    refine relAt_bind (relAt_tick n) (fun _ => ?_)
    refine relAt_bind (relAt_mapM hG ts) (fun vs => ?_)
    exact relAt_bind (relAt_c (equiv_foldlM _ (fun b a => equiv_assignVar) vs env)
      (pi_foldlM _ (fun b a => pi_assignVar _ _ _) vs env) n) (fun env' => relAt_pure _ n)
  | match_ scrut ty arms dflt =>
    simp only [execStmtD]
    refine relAt_bind (relAt_tick n) (fun _ => ?_)
    refine relAt_bind (hE env scrut) (fun v => ?_)
    refine relAt_bind (relAt_c equiv_ctorOf (pi_ctorOf _) n) (fun cf => ?_)
    obtain ⟨c, fs⟩ := cf
    generalize hfind : arms.find? (fun | .mk ctor _ _ => ctor == c) = o
    cases o with
    | some arm =>
      cases arm with
      | mk ctor binds body =>
        refine relAt_bind (relAt_c (equiv_foldlM _ (fun b a => by obtain ⟨f, l⟩ := a; exact equiv_bindField _ l f b _ (equiv_throw _)) binds env)
          (pi_bindFields c fs binds env) n) (fun env' => ?_)
        exact hS env env' body
    | none =>
      cases dflt with
      | some b => exact hS env env b
      | none => exact relAt_throw _ n
  | if_ c t e =>
    simp only [execStmtD]
    refine relAt_bind (relAt_tick n) (fun _ => ?_)
    refine relAt_bind (hE env c) (fun v => ?_)
    cases v with
    | bool b => cases b with
      | true => exact hS env env t
      | false => exact hS env env e
    | _ => exact relAt_throw _ n
  | loop body => simp only [execStmtD]; exact hL env body
  | continue_ => simp only [execStmtD]; exact relAt_pure _ n
  | return_ e =>
    simp only [execStmtD]
    exact relAt_bind (hE env e) (fun v => relAt_pure _ n)
  | unreachable_ => simp only [execStmtD]; exact relAt_throw _ n

/-! ## The induction -/

theorem sameInv_zero : SameInv q p 0 := by
  have z : ∀ {α : Type} {X Y : Nat → EvalM α}, X 0 = depthExhausted → RelAt q p X Y 0 := by
    intro α X Y h d hd
    have : d = 0 := by omega
    subst this
    rw [h]; exact rel_depthExhausted Y
  refine ⟨fun env e => z rfl, fun dec args => z rfl, fun fv args => z rfl, fun env ret body => z rfl,
    fun o i b => z rfl, ?_, fun env st => z rfl, fun o b => z rfl⟩
  intro env stmts
  cases stmts with
  | nil =>
    intro d hd
    have : d = 0 := by omega
    subst this
    exact rel_of_eq (rel_pure _) (fun D => by cases D <;> rfl)
  | cons st rest => exact z rfl

theorem sameInv_succ (hL : q.layouts = p.layouts) {n : Nat} (h : Inv q p n) : SameInv q p (n + 1) := by
  refine ⟨fun env e => relAt_succ_of (by exact rel_depthExhausted _) (step_expr hL h env e) (fun j => rfl) (fun j => rfl),
    fun dec args => relAt_succ_of (by exact rel_depthExhausted _) (step_call h dec args) (fun j => rfl) (fun j => rfl),
    fun fv args => relAt_succ_of (by exact rel_depthExhausted _) (step_apply h fv args) (fun j => rfl) (fun j => rfl),
    fun env ret body => relAt_succ_of (by exact rel_depthExhausted _) (step_runBody h env ret body) (fun j => rfl) (fun j => rfl),
    fun o i b => relAt_succ_of (by exact rel_depthExhausted _) (step_scoped h o i b) (fun j => rfl) (fun j => rfl), ?_,
    fun env st => relAt_succ_of (by exact rel_depthExhausted _) (step_stmt h env st) (fun j => rfl) (fun j => rfl),
    fun o b => relAt_succ_of (by exact rel_depthExhausted _) (step_loop h o b) (fun j => rfl) (fun j => rfl)⟩
  intro env stmts
  cases stmts with
  | nil =>
    intro d hd
    exact rel_of_eq (by cases d <;> exact rel_pure _) (fun D => by cases D <;> rfl)
  | cons st rest =>
    exact relAt_succ_of (by exact rel_depthExhausted _) (step_execBlock h env (st :: rest)) (fun j => rfl) (fun j => rfl)

theorem inv_all (hL : q.layouts = p.layouts) (hF : FnsOk q p) : ∀ n, Inv q p n
  | 0 => ⟨sameInv_zero, fun g dq hq => by
      obtain ⟨dp, hp, _⟩ := hF g dq hq
      exact ⟨dp, hp, fun args d hd => by
        have : d = 0 := by omega
        subst this
        exact rel_depthExhausted _⟩⟩
  | n + 1 => by
    have ih := inv_all hL hF n
    have hS := sameInv_succ hL ih
    refine ⟨hS, fun g dq hq => ?_⟩
    obtain ⟨dp, hp, hor⟩ := hF g dq hq
    refine ⟨dp, hp, ?_⟩
    rcases hor with rfl | hstep
    · exact hS.2.1 dq
    · exact hstep n ih

/-! ## The entry point -/

theorem depthBound_ge (prog : Program) (f : Nat) : f ≤ depthBound prog f := by
  unfold depthBound
  have : f + 1 ≤ (f + 1) * (prog.nodes + 8) := Nat.le_mul_of_pos_right _ (by omega)
  omega

/-- **The emitted program returns what the plain program returns**: on two
programs with the same types whose functions agree up to `FnsOk`, a call of
`q` that returns a value returns the same value in `p`, with some fuel. -/
theorem evalCall_rel (hL : q.layouts = p.layouts) (hF : FnsOk q p) (f : Lean.Name) (args : List Val)
    (fuel : Nat) (v : Val) (h : evalCall q f args fuel = .ok v) :
    ∃ fuel', evalCall p f args fuel' = .ok v := by
  cases hq : q.fns[f]? with
  | none =>
    rw [evalCall_none q f args fuel hq] at h
    unfold evalCall at h
    rw [hq] at h
    cases h
  | some dq =>
    rw [evalCall_some q f args fuel dq hq] at h
    cases hr : runM (callFnD (depthBound q fuel) dq args) q { fuel := fuel } with
    | error e => rw [hr] at h; cases h
    | ok r =>
      obtain ⟨v', s1⟩ := r
      rw [hr] at h
      have hv : v' = v := by cases h; rfl
      subst hv
      obtain ⟨dp, hp, hrel⟩ := (inv_all hL hF (depthBound q fuel)).2 f dq hq
      obtain ⟨c, m, D0, hY⟩ := hrel args (depthBound q fuel) (Nat.le_refl _) _ _ _ hr
      refine ⟨fuel + D0 + c, ?_⟩
      rw [evalCall_some p f args _ dp hp]
      have e1 := hY D0 (depthBound p (fuel + D0 + c)) (by have := depthBound_ge p (fuel + D0 + c); omega)
      have hs : shiftS ({ fuel := fuel } : EvalState) (D0 + c) = { fuel := fuel + D0 + c } := by
        simp only [shiftS, Nat.add_assoc]
      rw [hs] at e1
      rw [e1]
      rfl

end Correctness.Passes.Rel

/-- info: 'Correctness.Passes.Rel.evalCall_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Correctness.Passes.Rel.evalCall_rel
