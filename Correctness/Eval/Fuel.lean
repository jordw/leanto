import Correctness.Eval.PrimsEvalPrim

/-!
# Fuel monotonicity of the Core IR evaluator (proposals/proofs-0.8.md, M1)

Statements (`fuel_mono_state`, `evalCall_mono`): a run of the evaluator that does
not run out of fuel gives the same value, the same fault and the same heap with
any larger fuel. The depth index (`depthBound`) grows with the fuel too, so it
does not change the outcome.

Proof shape: induction on the depth index. `Inv n` says each depth-indexed
function is `GoodAt` up to index `n`. The step `n` to `n+1` unfolds one level
(`goodAt_succ_of`) and reduces each arm to the combinators, using `Inv n` for
every call one level down.

The primitives (`evalPrim`, `Leanto/IR/EvalPrim.lean`, 296 arms) are `GoodAt`
in the depth index of their closure calls: `evalPrim_good`
(`PrimsArms*.lean`, `PrimsDispatch.lean`, `PrimsEvalPrim.lean`). The one
hypothesis left is `ProbeZero` (`PrimsEvalPrim.lean`): on placeholder arguments,
the arms at depth zero do not run out of depth (the probes of `evalPrim`'s
handler). Every other step is proved.
-/

namespace Correctness.Eval

open Leanto.IR Leanto.IR.Eval

/-! ## Helper actions: fuel-free -/

theorem runM_depthExhausted {α : Type} (p : Program) (s : EvalState) :
    runM (depthExhausted : EvalM α) p s = .error
      { kind := .failed, msg := "fuel exhausted (a non-terminating evaluation, or a budget too small)" } :=
  rfl

theorem equiv_lookupVar {env : Env} {n : String} : Equiv (lookupVar env n) := by
  unfold lookupVar
  repeat' split
  all_goals first | exact equiv_throw _ | exact equiv_pure _

theorem equiv_fieldOf {v : Val} {f : String} : Equiv (fieldOf v f) := by
  unfold fieldOf
  repeat' split
  all_goals first | exact equiv_throw _ | exact equiv_pure _

/-- A family that is the same action at every depth is `GoodAt` at depth zero. -/
theorem goodAt_zero_fuel {α : Type} {F : Nat → EvalM α} (h : F 0 = depthExhausted) :
    GoodAt F 0 := by
  intro d d' p s k hdn _ hNF
  have hd : d = 0 := by omega
  subst hd
  exfalso
  have hr : runM (F 0) p s = .error
      { kind := .failed, msg := "fuel exhausted (a non-terminating evaluation, or a budget too small)" } := by
    rw [h]
    exact runM_depthExhausted p s
  exact hNF _ hr (by simp [IsFuelFault])


theorem equiv_assignVar {env : Env} {n : String} {v : Val} : Equiv (assignVar env n v) := by
  unfold assignVar
  repeat' split
  all_goals first | exact equiv_throw _ | exact equiv_pure _ | skip

theorem equiv_ctorOf {v : Val} : Equiv (ctorOf v) := by
  unfold ctorOf
  repeat' split
  all_goals first | exact equiv_throw _ | exact equiv_pure _

theorem equiv_ite_fail {c : Prop} [Decidable c] (msg : String) :
    Equiv (if c then failWith msg else pure (PUnit.unit : PUnit)) := by
  split
  · exact equiv_throw _
  · exact equiv_pure _

/-- A `match` on a value whose `bool` arms are `GoodAt` and whose other arms are
fuel-free: `GoodAt` (the shape of `execStmtD`'s `if`). -/
theorem goodAt_match_bool {α : Type} (v : Val) (G1 G2 : Nat → EvalM α) (c : Val → EvalM α) {n : Nat}
    (h1 : GoodAt G1 n) (h2 : GoodAt G2 n) (hc : ∀ w, Equiv (c w)) :
    GoodAt (fun j => match v with
      | .bool true => G1 j
      | .bool false => G2 j
      | w => c w) n := by
  cases v with
  | bool b =>
    cases b with
    | true => exact h1
    | false => exact h2
  | _ => exact goodAt_const (hc _) n

/-- A `match` on a fixed `Option` whose `some` arm is `GoodAt` and whose `none`
arm is fuel-free. -/
theorem goodAt_match_option {α β : Type} (o : Option β) (G : Nat → β → EvalM α) (c : EvalM α) {n : Nat}
    (hG : ∀ b, GoodAt (fun j => G j b) n) (hc : Equiv c) :
    GoodAt (fun j => match o with
      | some b => G j b
      | none => c) n := by
  cases o with
  | some b => exact hG b
  | none => exact goodAt_const hc n

/-- An `if` between two `GoodAt` families. -/
theorem goodAt_ite {α : Type} {c : Prop} [Decidable c] {X Y : Nat → EvalM α} {n : Nat}
    (hX : GoodAt X n) (hY : GoodAt Y n) : GoodAt (fun j => if c then X j else Y j) n := by
  by_cases h : c
  · simp only [h, if_true]
    exact hX
  · simp only [h, if_false]
    exact hY

/-- A `do`-guard `if c then failWith msg` with the rest of the block (`K`)
inlined into both branches, as `do` notation elaborates it. -/
theorem goodAt_guard {α : Type} {c : Prop} [Decidable c] {msg : String} {K : Nat → EvalM α} {n : Nat}
    (hK : GoodAt K n) :
    GoodAt (fun j => if c then ((failWith msg : EvalM PUnit) >>= fun _ => K j)
      else ((pure PUnit.unit : EvalM PUnit) >>= fun _ => K j)) n := by
  apply goodAt_ite
  · exact goodAt_bind (goodAt_const (equiv_throw _) n) (fun _ => hK)
  · exact goodAt_bind (goodAt_const (equiv_pure _) n) (fun _ => hK)

/-- A field lookup whose miss is fuel-free. -/
theorem equiv_bindField (fs : List (String × Val)) (l f : String) (env : Env)
    (msg : EvalM Env) (hmsg : Equiv msg) :
    Equiv (match fs.lookup f with
      | some v => pure ((l, v) :: env)
      | none => msg) := by
  split
  · exact equiv_pure _
  · exact hmsg

/-- The induction hypothesis: every depth-indexed function is `GoodAt` up to `n`. -/
def Inv (n : Nat) : Prop :=
  (∀ (env : Env) (e : Expr), GoodAt (fun d => evalExprD d env e) n) ∧
  (∀ (dec : FnDecl) (args : List Val), GoodAt (fun d => callFnD d dec args) n) ∧
  (∀ (fv : Val) (args : List Val), GoodAt (fun d => applyValD d fv args) n) ∧
  (∀ (env : Env) (ret : Ty) (body : List Stmt), GoodAt (fun d => runBodyD d env ret body) n) ∧
  (∀ (outer inner : Env) (b : List Stmt), GoodAt (fun d => scopedBlockD d outer inner b) n) ∧
  (∀ (env : Env) (stmts : List Stmt), GoodAt (fun d => execBlockD d env stmts) n) ∧
  (∀ (env : Env) (st : Stmt), GoodAt (fun d => execStmtD d env st) n) ∧
  (∀ (outer : Env) (body : List Stmt), GoodAt (fun d => runLoopD d outer body) n)

/-- A primitive with its operands evaluated first, then the primitive (the
strict case of `evalExprD`). -/
theorem goodAt_prim_gen (hZ : ProbeZero) {n : Nat}
    (hE : ∀ (env : Env) (e : Expr), GoodAt (fun d => evalExprD d env e) n)
    (hA : ∀ (f : Val) (xs : List Val), GoodAt (fun j => applyValD j f xs) n)
    (env : Env) (op : Prim) (args : List Expr) :
    GoodAt (fun j => do
      let vs ← args.mapM (evalExprD j env)
      evalPrim (applyValD j) op vs) n :=
  goodAt_bind (goodAt_mapM (fun a => hE env a) args) (fun vs => evalPrim_good hZ hA op vs)

/-- Lean's `&&` on two operands: the second runs only when the first is `true`
(`evalExprD`'s `bool_and` arm). -/
theorem goodAt_prim_and {n : Nat}
    (hE : ∀ (env : Env) (e : Expr), GoodAt (fun d => evalExprD d env e) n) (env : Env) (a b : Expr) :
    GoodAt (fun j => evalExprD (j + 1) env (.prim .bool_and [a, b])) n := by
  have e : (fun j => evalExprD (j + 1) env (.prim .bool_and [a, b])) = (fun j : Nat => (do
      if (← boolOf (← evalExprD j env a)) then pure (Val.bool (← boolOf (← evalExprD j env b)))
      else pure (Val.bool false)) : Nat → EvalM Val) := rfl
  rw [e]
  refine goodAt_bind (hE env a) (fun va => ?_)
  refine goodAt_bind (goodAt_const (equiv_boolOf va) n) (fun t => ?_)
  cases t with
  | false => exact goodAt_const (equiv_pure _) n
  | true =>
    exact goodAt_bind (hE env b) (fun vb =>
      goodAt_bind (goodAt_const (equiv_boolOf vb) n) (fun _ => goodAt_const (equiv_pure _) n))

/-- Lean's `||` on two operands: the second runs only when the first is `false`
(`evalExprD`'s `bool_or` arm). -/
theorem goodAt_prim_or {n : Nat}
    (hE : ∀ (env : Env) (e : Expr), GoodAt (fun d => evalExprD d env e) n) (env : Env) (a b : Expr) :
    GoodAt (fun j => evalExprD (j + 1) env (.prim .bool_or [a, b])) n := by
  have e : (fun j => evalExprD (j + 1) env (.prim .bool_or [a, b])) = (fun j : Nat => (do
      if (← boolOf (← evalExprD j env a)) then pure (Val.bool true)
      else pure (Val.bool (← boolOf (← evalExprD j env b)))) : Nat → EvalM Val) := rfl
  rw [e]
  refine goodAt_bind (hE env a) (fun va => ?_)
  refine goodAt_bind (goodAt_const (equiv_boolOf va) n) (fun t => ?_)
  cases t with
  | true => exact goodAt_const (equiv_pure _) n
  | false =>
    exact goodAt_bind (hE env b) (fun vb =>
      goodAt_bind (goodAt_const (equiv_boolOf vb) n) (fun _ => goodAt_const (equiv_pure _) n))

/-- A primitive application: `evalExprD`'s `prim` case, in every case of the
primitive (the two short-circuit ones, and the strict rest). -/
theorem goodAt_prim_expr (hZ : ProbeZero) {n : Nat}
    (hE : ∀ (env : Env) (e : Expr), GoodAt (fun d => evalExprD d env e) n)
    (hA : ∀ (f : Val) (xs : List Val), GoodAt (fun j => applyValD j f xs) n)
    (env : Env) (op : Prim) (args : List Expr) :
    GoodAt (fun j => evalExprD (j + 1) env (.prim op args)) n := by
  cases op
  all_goals first
    | exact goodAt_prim_gen hZ hE hA env _ args
    | (rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;>
        first
        | exact goodAt_prim_and hE env a b
        | exact goodAt_prim_or hE env a b
        | exact goodAt_prim_gen hZ hE hA env _ _)

/-- The depth-`n+1` body of an expression: `evalExprD (j+1)` is `GoodAt n`. -/
theorem step_expr (hZ : ProbeZero) {n : Nat} (h : Inv n) (env : Env) (e : Expr) :
    GoodAt (fun j => evalExprD (j + 1) env e) n := by
  obtain ⟨hE, hC, hA, _, _, _, _, _⟩ := h
  cases e with
  | var x =>
    simp only [evalExprD]
    exact goodAt_const equiv_lookupVar n
  | lit l =>
    simp only [evalExprD]
    exact goodAt_const (equiv_pure _) n
  | call f args =>
    simp only [evalExprD]
    refine goodAt_bind (goodAt_mapM (fun a => hE env a) args) (fun vs => ?_)
    refine goodAt_bind (goodAt_const equiv_read n) (fun p => ?_)
    generalize p.fns[f]? = o
    cases o with
    | some dec => exact hC dec vs
    | none => exact goodAt_const (equiv_throw _) n
  | prim op args => exact goodAt_prim_expr hZ hE hA env op args
  | apply f args =>
    simp only [evalExprD]
    exact goodAt_bind (hE env f) (fun fv =>
      goodAt_bind (goodAt_mapM (fun a => hE env a) args) (fun vs => hA fv vs))
  | field x f =>
    simp only [evalExprD]
    exact goodAt_bind (hE env x) (fun v => goodAt_const equiv_fieldOf n)
  | construct ty c args =>
    simp only [evalExprD]
    have hG : ∀ x : String × Expr, GoodAt (fun d => do
        let v ← evalExprD d env x.2
        pure (x.1, v) : Nat → EvalM (String × Val)) n :=
      fun x => goodAt_bind (hE env x.2) (fun v => goodAt_const (equiv_pure _) n)
    exact goodAt_bind (goodAt_mapM hG args) (fun fs => goodAt_const (equiv_pure _) n)
  | lambda ps ret body =>
    simp only [evalExprD]
    exact goodAt_const (equiv_pure _) n


theorem step_call {n : Nat} (h : Inv n) (dec : FnDecl) (args : List Val) :
    GoodAt (fun j => callFnD (j + 1) dec args) n := by
  obtain ⟨_, _, _, hR, _, _, _, _⟩ := h
  simp only [callFnD]
  refine goodAt_bind (goodAt_const equiv_tick n) (fun _ => ?_)
  exact goodAt_guard (goodAt_try (hR _ _ _) (fun e => { e with path := e.path ++ [dec.name.toString] })
    (by intro e; simp [IsFuelFault]))

theorem step_apply {n : Nat} (h : Inv n) (fv : Val) (args : List Val) :
    GoodAt (fun j => applyValD (j + 1) fv args) n := by
  obtain ⟨_, _, _, hR, _, _, _, _⟩ := h
  cases fv with
  | fn ps ret body env =>
    simp only [applyValD]
    refine goodAt_bind (goodAt_const equiv_tick n) (fun _ => ?_)
    exact goodAt_guard (hR _ _ _)
  | _ => simp only [applyValD]; exact goodAt_const (equiv_throw _) n

theorem step_runBody {n : Nat} (h : Inv n) (env : Env) (ret : Ty) (body : List Stmt) :
    GoodAt (fun j => runBodyD (j + 1) env ret body) n := by
  obtain ⟨_, _, _, _, _, hB, _, _⟩ := h
  simp only [runBodyD]
  refine goodAt_bind (hB env body) (fun fl => ?_)
  cases fl with
  | next e => exact goodAt_const (equiv_throw _) n
  | ret v => exact goodAt_const (equiv_pure _) n
  | cont e => exact goodAt_const (equiv_throw _) n

theorem step_scoped {n : Nat} (h : Inv n) (outer inner : Env) (b : List Stmt) :
    GoodAt (fun j => scopedBlockD (j + 1) outer inner b) n := by
  obtain ⟨_, _, _, _, _, hB, _, _⟩ := h
  simp only [scopedBlockD]
  refine goodAt_bind (hB inner b) (fun fl => ?_)
  cases fl with
  | next e => exact goodAt_const (equiv_pure _) n
  | cont e => exact goodAt_const (equiv_pure _) n
  | ret v => exact goodAt_const (equiv_pure _) n

theorem step_execBlock {n : Nat} (h : Inv n) (env : Env) (stmts : List Stmt) :
    GoodAt (fun j => execBlockD (j + 1) env stmts) n := by
  obtain ⟨_, _, _, _, _, hB, hX, _⟩ := h
  cases stmts with
  | nil => simp only [execBlockD]; exact goodAt_const (equiv_pure _) n
  | cons st rest =>
    simp only [execBlockD]
    refine goodAt_bind (hX env st) (fun fl => ?_)
    cases fl with
    | next env' => exact hB env' rest
    | ret v => exact goodAt_const (equiv_pure _) n
    | cont e => exact goodAt_const (equiv_pure _) n

theorem step_loop {n : Nat} (h : Inv n) (outer : Env) (body : List Stmt) :
    GoodAt (fun j => runLoopD (j + 1) outer body) n := by
  obtain ⟨_, _, _, _, hS, _, _, hL⟩ := h
  simp only [runLoopD]
  refine goodAt_bind (goodAt_const equiv_tick n) (fun _ => ?_)
  refine goodAt_bind (hS outer outer body) (fun fl => ?_)
  cases fl with
  | next e => exact hL e body
  | cont e => exact hL e body
  | ret v => exact goodAt_const (equiv_pure _) n

theorem step_stmt {n : Nat} (h : Inv n) (env : Env) (st : Stmt) :
    GoodAt (fun j => execStmtD (j + 1) env st) n := by
  obtain ⟨hE, _, _, _, hS, hB, _, hL⟩ := h
  cases st with
  | let_ x ty e =>
    simp only [execStmtD]
    refine goodAt_bind (goodAt_const equiv_tick n) (fun _ => ?_)
    exact goodAt_bind (hE env e) (fun v => goodAt_const (equiv_pure _) n)
  | declare x ty =>
    simp only [execStmtD]
    exact goodAt_bind (goodAt_const equiv_tick n) (fun _ => goodAt_const (equiv_pure _) n)
  | var_ x ty e =>
    simp only [execStmtD]
    refine goodAt_bind (goodAt_const equiv_tick n) (fun _ => ?_)
    exact goodAt_bind (hE env e) (fun v => goodAt_const (equiv_pure _) n)
  | assign ts =>
    simp only [execStmtD]
    have hG : ∀ x : String × Expr, GoodAt (fun d => do
        let v ← evalExprD d env x.2
        pure (x.1, v) : Nat → EvalM (String × Val)) n :=
      fun x => goodAt_bind (hE env x.2) (fun v => goodAt_const (equiv_pure _) n)
    refine goodAt_bind (goodAt_const equiv_tick n) (fun _ => ?_)
    refine goodAt_bind (goodAt_mapM hG ts) (fun vs => ?_)
    exact goodAt_bind (goodAt_const (equiv_foldlM _ (fun b a => equiv_assignVar) vs env) n)
      (fun env' => goodAt_const (equiv_pure _) n)
  | match_ scrut ty arms dflt =>
    simp only [execStmtD]
    refine goodAt_bind (goodAt_const equiv_tick n) (fun _ => ?_)
    refine goodAt_bind (hE env scrut) (fun v => ?_)
    refine goodAt_bind (goodAt_const (equiv_ctorOf) n) (fun cf => ?_)
    obtain ⟨c, fs⟩ := cf
    generalize hfind : arms.find? (fun | .mk ctor _ _ => ctor == c) = o
    cases o with
    | some arm =>
      cases arm with
      | mk ctor binds body =>
        refine goodAt_bind (goodAt_const (equiv_foldlM _ (fun b a => by obtain ⟨f, l⟩ := a; exact equiv_bindField _ l f b _ (equiv_throw _)) binds env) n) (fun env' => ?_)
        exact hS env env' body
    | none =>
      cases dflt with
      | some b => exact hS env env b
      | none => exact goodAt_const (equiv_throw _) n
  | if_ c t e =>
    simp only [execStmtD]
    refine goodAt_bind (goodAt_const equiv_tick n) (fun _ => ?_)
    refine goodAt_bind (hE env c) (fun v => ?_)
    exact goodAt_match_bool v (fun d => scopedBlockD d env env t) (fun d => scopedBlockD d env env e)
      (fun w => failWith s!"an if on {w.describe}") (hS env env t) (hS env env e) (fun w => equiv_throw _)
  | loop body => simp only [execStmtD]; exact hL env body
  | continue_ => simp only [execStmtD]; exact goodAt_const (equiv_pure _) n
  | return_ e =>
    simp only [execStmtD]
    exact goodAt_bind (hE env e) (fun v => goodAt_const (equiv_pure _) n)
  | unreachable_ => simp only [execStmtD]; exact goodAt_const (equiv_throw _) n


/-- The base: every family is `GoodAt` at depth zero (a fault, or the empty block). -/
theorem inv_zero : Inv 0 := by
  refine ⟨fun env e => goodAt_zero_fuel rfl, fun dec args => goodAt_zero_fuel rfl,
    fun fv args => goodAt_zero_fuel rfl, fun env ret body => goodAt_zero_fuel rfl,
    fun o i b => goodAt_zero_fuel rfl, ?_, fun env st => goodAt_zero_fuel rfl,
    fun o b => goodAt_zero_fuel rfl⟩
  intro env stmts
  cases stmts with
  | nil =>
    have hf : (fun d => execBlockD d env []) = fun _ => (pure (.next env) : EvalM Flow) :=
      funext fun d => by simp [execBlockD]
    rw [hf]
    exact goodAt_const (equiv_pure _) 0
  | cons st rest => exact goodAt_zero_fuel rfl

/-- The step: every family is `GoodAt` up to `n+1`, from `Inv n`. -/
theorem inv_succ (hZ : ProbeZero) {n : Nat} (h : Inv n) : Inv (n + 1) := by
  refine ⟨fun env e => goodAt_succ_of (goodAt_zero_fuel rfl) (step_expr hZ h env e) (fun j => rfl),
    fun dec args => goodAt_succ_of (goodAt_zero_fuel rfl) (step_call h dec args) (fun j => rfl),
    fun fv args => goodAt_succ_of (goodAt_zero_fuel rfl) (step_apply h fv args) (fun j => rfl),
    fun env ret body => goodAt_succ_of (goodAt_zero_fuel rfl) (step_runBody h env ret body) (fun j => rfl),
    fun o i b => goodAt_succ_of (goodAt_zero_fuel rfl) (step_scoped h o i b) (fun j => rfl), ?_,
    fun env st => goodAt_succ_of (goodAt_zero_fuel rfl) (step_stmt h env st) (fun j => rfl),
    fun o b => goodAt_succ_of (goodAt_zero_fuel rfl) (step_loop h o b) (fun j => rfl)⟩
  intro env stmts
  cases stmts with
  | nil =>
    have hf : (fun d => execBlockD d env []) = fun _ => (pure (.next env) : EvalM Flow) :=
      funext fun d => by simp [execBlockD]
    rw [hf]
    exact goodAt_const (equiv_pure _) (n + 1)
  | cons st rest =>
    exact goodAt_succ_of (goodAt_zero_fuel rfl) (step_execBlock h env (st :: rest)) (fun j => rfl)

/-- Every depth index: the induction. -/
theorem inv_all (hZ : ProbeZero) : ∀ n, Inv n
  | 0 => inv_zero
  | n + 1 => inv_succ hZ (inv_all hZ n)

/-! ## The entry point -/

theorem runM_callFn (d : FnDecl) (args : List Val) (p : Program) (s : EvalState) :
    runM (callFn d args) p s = runM (callFnD (depthBound p s.fuel) d args) p s := by
  unfold callFn
  rw [runM_bind_ok read _ p s p s rfl, runM_bind_ok get _ p s s s (runM_get p s)]

theorem depthBound_mono (p : Program) {f g : Nat} (h : f ≤ g) : depthBound p f ≤ depthBound p g := by
  unfold depthBound
  exact Nat.mul_le_mul_right _ (by omega)

/-- Fuel monotonicity of a call of the entry point, from a state (heap included):
a run that does not run out of fuel gives the same result and final heap with
`k` more fuel. (Conditional on `ProbeZero`, see the module comment.) -/
theorem fuel_mono_state (hZ : ProbeZero) (d : FnDecl) (args : List Val) (p : Program)
    (s : EvalState) (k : Nat) (hNF : NF (runM (callFn d args) p s)) :
    runM (callFn d args) p (shiftS s k) = shiftR (runM (callFn d args) p s) k := by
  rw [runM_callFn] at hNF ⊢
  have hle : depthBound p s.fuel ≤ depthBound p (shiftS s k).fuel := by
    simp only [shiftS]
    exact depthBound_mono p (by omega)
  exact (inv_all hZ (depthBound p s.fuel)).2.1 d args (depthBound p s.fuel)
    (depthBound p (shiftS s k).fuel) p s k (Nat.le_refl _) hle hNF

/-- The value `evalCall` returns from a run: the final state is dropped. -/
def projV : Res Val → Except Fault Val
  | .ok (v, _) => .ok v
  | .error e => .error e

theorem projV_shiftR (X : Res Val) (k : Nat) : projV (shiftR X k) = projV X := by
  cases X with
  | error e => rfl
  | ok x => obtain ⟨v, s1⟩ := x; rfl

theorem evalCall_some (p : Program) (f : Lean.Name) (args : List Val) (fuel : Nat) (d : FnDecl)
    (hf : p.fns[f]? = some d) :
    evalCall p f args fuel = projV (runM (callFnD (depthBound p fuel) d args) p { fuel := fuel }) := by
  unfold evalCall
  rw [hf]
  rfl

theorem evalCall_none (p : Program) (f : Lean.Name) (args : List Val) (fuel : Nat)
    (hf : p.fns[f]? = none) : evalCall p f args fuel = evalCall p f args 0 := by
  unfold evalCall
  rw [hf]

/-- A run at fuel `m ≥ n` is the run at `n`, with its final fuel shifted by `m - n`. -/
theorem callRun_mono (hZ : ProbeZero) (d : FnDecl) (args : List Val) (p : Program) {n m : Nat}
    (hnm : n ≤ m) (hNFn : NF (runM (callFnD (depthBound p n) d args) p { fuel := n })) :
    runM (callFnD (depthBound p m) d args) p { fuel := m } =
      shiftR (runM (callFnD (depthBound p n) d args) p { fuel := n }) (m - n) := by
  have hG := (inv_all hZ (depthBound p n)).2.1 d args (depthBound p n) (depthBound p m)
    p { fuel := n } (m - n) (Nat.le_refl _) (depthBound_mono p hnm) hNFn
  have hs : shiftS ({ fuel := n } : EvalState) (m - n) = { fuel := m } := by
    simp only [shiftS]
    rw [show n + (m - n) = m by omega]
  rw [hs] at hG
  exact hG

/-- Fuel monotonicity of the entry point `evalCall` (the ir lane's call): a result
that is not out of fuel at fuel `n` is the same result at any fuel `m ≥ n`.
Conditional on `ProbeZero` (see the module comment). -/
theorem evalCall_mono (hZ : ProbeZero) (p : Program) (f : Lean.Name) (args : List Val) (n m : Nat)
    (hnm : n ≤ m) (r : Except Fault Val) (hr : evalCall p f args n = r)
    (hNF : ∀ e, r = .error e → ¬ IsFuelFault e) :
    evalCall p f args m = r := by
  subst hr
  cases hf : p.fns[f]? with
  | none => rw [evalCall_none p f args m hf, evalCall_none p f args n hf]
  | some d =>
    rw [evalCall_some p f args m d hf, evalCall_some p f args n d hf]
    have hNFn : NF (runM (callFnD (depthBound p n) d args) p { fuel := n }) := by
      intro e he
      apply hNF e
      rw [evalCall_some p f args n d hf, he]
      rfl
    rw [callRun_mono hZ d args p hnm hNFn, projV_shiftR]

end Correctness.Eval
