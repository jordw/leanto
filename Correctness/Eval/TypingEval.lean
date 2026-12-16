import Correctness.Eval.TypingInv

/-!
# The evaluator keeps types (part (b) of the typing invariant)

For a set of functions that each pass the check (`FnsOk`) and that the
program runs as the check saw them (`ProgOk`), every evaluation function
keeps `HasTy`, at every instance `ρ` of the type parameters the check kept
rigid: an expression the check types `s` evaluates to a value of
`s.substF ρ` (`EvalTy.expr`), a block's flow is typed (`FlowTy`), a call
returns a value of its declared return type's instance, and so on. The proof
is one induction on the depth index (`evalTy`), with a lemma per evaluation
function and form.
-/

namespace Correctness.Eval.Typing

open Leanto.IR Leanto.IR.Eval Leanto.IR.Typing Correctness.Eval

/-- The program runs the functions the check saw, under their names. -/
def ProgOk (E : Typing.Env) (p : Program) : Prop :=
  ∀ (f : Lean.Name) (dec : FnDecl), E.fns[f]? = some dec → p.fns[f]? = some dec

/-- Every function the check saw passes it: a call-closed set, since the
check refuses a call of a function it has not got. -/
def FnsOk (E : Typing.Env) : Prop :=
  ∀ (f : Lean.Name) (dec : FnDecl), E.fns[f]? = some dec → checkFn E dec = .ok ()

variable {E : Typing.Env}

/-- A value a body returns, after the body's `coerce` to its return type. -/
def RetTy (E : Typing.Env) (ρ : String → Ty) (ret : Ty) (v : Val) : Prop :=
  HasTy E (coerce ret v) (ret.substF ρ)

/-- A block's flow: its environment extends the one it started in (`Γ`). -/
def FlowTy (E : Typing.Env) (ρ : String → Ty) (ret : Ty) (Γ : Cx) : Flow → Prop
  | .next e | .cont e => ∃ Δ, EnvTy E e (CxAt ρ (Δ ++ Γ))
  | .ret v => RetTy E ρ ret v

/-- A scoped block's flow: its own bindings dropped. -/
def ScopeTy (E : Typing.Env) (ρ : String → Ty) (ret : Ty) (Γ : Cx) : Flow → Prop
  | .next e | .cont e => EnvTy E e (CxAt ρ Γ)
  | .ret v => RetTy E ρ ret v

/-- A statement's flow, followed by `rest`: the context the check goes on in. -/
def StmtTy (E : Typing.Env) (ρ : String → Ty) (ret : Ty) (Γ : Cx) (rest : List Stmt) : Flow → Prop
  | .next e => ∃ Δ, EnvTy E e (CxAt ρ (Δ ++ Γ)) ∧ checkBlock E (Δ ++ Γ) ret rest = .ok ()
  | .cont e => EnvTy E e (CxAt ρ Γ)
  | .ret v => RetTy E ρ ret v

/-- What the evaluation functions keep, at depth index `d`. -/
structure EvalTy (E : Typing.Env) (d : Nat) : Prop where
  expr : ∀ env Γ ρ exp e s, infer E Γ exp e = .ok s → EnvTy E env (CxAt ρ Γ) →
    Post (ProgOk E) (evalExprD d env e) (fun v => HasTy E v (s.substF ρ))
  call : ∀ dec ρ args, checkFn E dec = .ok () →
    Pw (fun (pt : String × Ty) v => HasTy E (coerce pt.2 v) (pt.2.substF ρ)) dec.params args →
    Post (ProgOk E) (callFnD d dec args) (fun v => HasTy E v (dec.ret.substF ρ))
  apply : ApOk (ProgOk E) E (applyValD d)
  body : ∀ env Γ ρ ret b, checkBlock E Γ ret b = .ok () → EnvTy E env (CxAt ρ Γ) →
    Post (ProgOk E) (runBodyD d env ret b) (fun v => HasTy E v (ret.substF ρ))
  scope : ∀ outer inner Γ Δ ρ ret b, checkBlock E (Δ ++ Γ) ret b = .ok () →
    EnvTy E outer (CxAt ρ Γ) → EnvTy E inner (CxAt ρ (Δ ++ Γ)) →
    Post (ProgOk E) (scopedBlockD d outer inner b) (ScopeTy E ρ ret Γ)
  block : ∀ env Γ ρ ret b, checkBlock E Γ ret b = .ok () → EnvTy E env (CxAt ρ Γ) →
    Post (ProgOk E) (execBlockD d env b) (FlowTy E ρ ret Γ)
  stmt : ∀ env Γ ρ ret st rest, checkBlock E Γ ret (st :: rest) = .ok () → EnvTy E env (CxAt ρ Γ) →
    Post (ProgOk E) (execStmtD d env st) (StmtTy E ρ ret Γ rest)
  loop : ∀ env Γ ρ ret b, checkBlock E Γ ret b = .ok () → EnvTy E env (CxAt ρ Γ) →
    Post (ProgOk E) (runLoopD d env b) (ScopeTy E ρ ret Γ)

/-! ## Depth 0 -/

theorem post_depthExhausted {L : Program → Prop} {α : Type} {Q : α → Prop} :
    Post L (depthExhausted : EvalM α) Q := post_failWith _

theorem evalTy_zero : EvalTy E 0 where
  expr _ _ _ _ _ _ _ _ := by rw [evalExprD]; exact post_depthExhausted
  call _ _ _ _ _ := by rw [callFnD]; exact post_depthExhausted
  apply _ _ _ _ _ _ := by rw [applyValD]; exact post_depthExhausted
  body _ _ _ _ _ _ _ := by rw [runBodyD]; exact post_depthExhausted
  scope _ _ _ _ _ _ _ _ _ _ := by rw [scopedBlockD]; exact post_depthExhausted
  block env Γ ρ ret b _ henv := by
    cases b with
    | nil => rw [execBlockD]; exact post_pure ⟨[], henv⟩
    | cons _ _ => rw [execBlockD]; exact post_depthExhausted
  stmt _ _ _ _ _ _ _ _ := by rw [execStmtD]; exact post_depthExhausted
  loop _ _ _ _ _ _ _ := by rw [runLoopD]; exact post_depthExhausted

/-! ## Calls -/

theorem checkFn_ok {dec : FnDecl} (h : checkFn E dec = .ok ()) :
    E.declsOk = true ∧ checkBlock E dec.params dec.ret dec.body = .ok () := by
  unfold checkFn at h
  cases hd : E.declsOk
  · rw [hd] at h; cases h
  · rw [hd] at h; exact ⟨rfl, h⟩

/-- A call's parameters, bound to its arguments `coerce`d to their types. -/
theorem envTy_params {ρ : String → Ty} : ∀ {ps : List (String × Ty)} {args : List Val},
    Pw (fun (pt : String × Ty) v => HasTy E (coerce pt.2 v) (pt.2.substF ρ)) ps args →
    EnvTy E ((ps.zip args).map fun ((n, t), v) => (n, coerce t v)) (CxAt ρ ps)
  | [], [], .nil => .nil
  | (_, _) :: _, _ :: _, .cons h hs => .cons h (envTy_params hs)

/-- A closure's parameters, bound to arguments of their types. -/
theorem envTy_closure {ρ : String → Ty} : ∀ {ps : List (String × Ty)} {args : List Val},
    All2 (fun t v => HasTy E v t) ((ps.map (·.2)).map (Ty.substF ρ)) args →
    EnvTy E ((ps.zip args).map fun ((n, t), v) => (n, coerce t v)) (CxAt ρ ps)
  | [], _, h => by rw [All2.nil_inv h]; exact .nil
  | (_, t) :: _, _, h => by
    obtain ⟨v, vs, rfl, hv, hvs⟩ := All2.cons_inv h
    exact .cons (by rw [coerce_id hv]; exact hv) (envTy_closure hvs)

theorem pw_length {α β : Type} {R : α → β → Prop} : ∀ {as : List α} {bs : List β}, Pw R as bs →
    as.length = bs.length
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons _ h => by simp [pw_length h]

theorem all2_length {R : Ty → Val → Prop} : ∀ {ts : List Ty} {vs : List Val}, All2 R ts vs →
    ts.length = vs.length
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons _ h => by simp [all2_length h]

/-! ## Bodies, blocks and loops -/

section succ
variable {d : Nat} (ih : EvalTy E d)
include ih

theorem body_succ (env : List (String × Val)) (Γ : Cx) (ρ : String → Ty) (ret : Ty) (b : List Stmt)
    (hb : checkBlock E Γ ret b = .ok ()) (henv : EnvTy E env (CxAt ρ Γ)) :
    Post (ProgOk E) (runBodyD (d + 1) env ret b) (fun v => HasTy E v (ret.substF ρ)) := by
  rw [runBodyD]
  refine post_bind (ih.block env Γ ρ ret b hb henv) fun fl hfl => ?_
  cases fl with
  | ret v => exact post_pure hfl
  | next _ => exact post_failWith _
  | cont _ => exact post_failWith _

theorem scope_succ (outer inner : List (String × Val)) (Γ Δ : Cx) (ρ : String → Ty) (ret : Ty)
    (b : List Stmt) (hb : checkBlock E (Δ ++ Γ) ret b = .ok ()) (ho : EnvTy E outer (CxAt ρ Γ))
    (hi : EnvTy E inner (CxAt ρ (Δ ++ Γ))) :
    Post (ProgOk E) (scopedBlockD (d + 1) outer inner b) (ScopeTy E ρ ret Γ) := by
  rw [scopedBlockD]
  refine post_bind (ih.block inner (Δ ++ Γ) ρ ret b hb hi) fun fl hfl => ?_
  have trim : ∀ e, (∃ Δ', EnvTy E e (CxAt ρ (Δ' ++ (Δ ++ Γ)))) →
      EnvTy E (e.drop (e.length - outer.length)) (CxAt ρ Γ) := by
    intro e ⟨Δ', he⟩
    rw [← List.append_assoc, CxAt_append] at he
    exact he.trim ho
  cases fl with
  | ret v => exact post_pure hfl
  | next e => exact post_pure (trim e hfl)
  | cont e => exact post_pure (trim e hfl)

theorem loop_succ (env : List (String × Val)) (Γ : Cx) (ρ : String → Ty) (ret : Ty) (b : List Stmt)
    (hb : checkBlock E Γ ret b = .ok ()) (henv : EnvTy E env (CxAt ρ Γ)) :
    Post (ProgOk E) (runLoopD (d + 1) env b) (ScopeTy E ρ ret Γ) := by
  rw [runLoopD]
  refine post_bind_any fun _ => ?_
  refine post_bind (ih.scope env env Γ [] ρ ret b hb henv henv) fun fl hfl => ?_
  cases fl with
  | ret v => exact post_pure hfl
  | next e => exact ih.loop e Γ ρ ret b hb hfl
  | cont e => exact ih.loop e Γ ρ ret b hb hfl

theorem block_succ (env : List (String × Val)) (Γ : Cx) (ρ : String → Ty) (ret : Ty) (b : List Stmt)
    (hb : checkBlock E Γ ret b = .ok ()) (henv : EnvTy E env (CxAt ρ Γ)) :
    Post (ProgOk E) (execBlockD (d + 1) env b) (FlowTy E ρ ret Γ) := by
  cases b with
  | nil => rw [execBlockD]; exact post_pure ⟨[], henv⟩
  | cons st rest =>
    rw [execBlockD]
    refine post_bind (ih.stmt env Γ ρ ret st rest hb henv) fun fl hfl => ?_
    cases fl with
    | next e =>
      obtain ⟨Δ, he, hr⟩ := hfl
      refine post_mono (ih.block e (Δ ++ Γ) ρ ret rest hr he) fun fl h => ?_
      cases fl with
      | ret v => exact h
      | next e' => obtain ⟨Δ', h⟩ := h; exact ⟨Δ' ++ Δ, by rwa [List.append_assoc]⟩
      | cont e' => obtain ⟨Δ', h⟩ := h; exact ⟨Δ' ++ Δ, by rwa [List.append_assoc]⟩
    | ret v => exact post_pure hfl
    | cont e => exact post_pure ⟨[], hfl⟩

theorem call_succ (dec : FnDecl) (ρ : String → Ty) (args : List Val) (hc : checkFn E dec = .ok ())
    (ha : Pw (fun (pt : String × Ty) v => HasTy E (coerce pt.2 v) (pt.2.substF ρ)) dec.params args) :
    Post (ProgOk E) (callFnD (d + 1) dec args) (fun v => HasTy E v (dec.ret.substF ρ)) := by
  rw [callFnD]
  refine post_bind_any fun _ => ?_
  have hb := (checkFn_ok hc).2
  have hrun := ih.body _ dec.params ρ dec.ret dec.body hb (envTy_params ha)
  split
  · exact post_bind_any fun _ => post_tryCatch hrun fun _ => post_throw _
  · exact post_tryCatch hrun fun _ => post_throw _

theorem apply_succ : ApOk (ProgOk E) E (applyValD (d + 1)) := by
  intro f ts r xs hf hxs
  cases hf with
  | fn Γ ρ henv hchk =>
    rw [applyValD]
    refine post_bind_any fun _ => ?_
    have hbound := envTy_closure hxs
    have hrun := ih.body _ (Γ ++ _) ρ _ _ hchk (by rw [CxAt_append]; exact henv.append hbound)
    split
    · exact post_bind_any fun _ => hrun
    · exact hrun

end succ

end Correctness.Eval.Typing
