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

/-! ## Expressions: helpers -/

theorem post_read {L : Program → Prop} {β : Type} {g : Program → EvalM β} {Q : β → Prop}
    (h : ∀ p, L p → Post L (g p) Q) : Post L (read >>= g) Q := by
  intro p hp s a s' hr
  rw [runM_read_bind] at hr
  exact h p hp p hp s a s' hr

theorem post_mapM_pw {L : Program → Prop} {α β γ : Type} {f : α → EvalM β} {R : α → γ → Prop}
    {Q : γ → β → Prop} (hf : ∀ a c, R a c → Post L (f a) (Q c)) :
    ∀ {as : List α} {cs : List γ}, Pw R as cs → Post L (as.mapM f) (fun bs => Pw Q cs bs)
  | [], [], .nil => by rw [List.mapM_nil]; exact post_pure .nil
  | _ :: _, _ :: _, .cons h hs => by
    rw [List.mapM_cons]
    exact post_bind (hf _ _ h) fun b hb => post_bind (post_mapM_pw hf hs) fun bs hbs => post_pure (.cons hb hbs)

theorem all2_of_pw {ρ : String → Ty} : ∀ {ts : List Ty} {vs : List Val},
    Pw (fun t v => HasTy E v (t.substF ρ)) ts vs → All2 (fun t v => HasTy E v t) (ts.map (Ty.substF ρ)) vs
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h hs => .cons h (all2_of_pw hs)

theorem lookup_map_snd {g : Ty → Ty} {f : String} :
    ∀ l : List (String × Ty), (l.map fun p => (p.1, g p.2)).lookup f = (l.lookup f).map g
  | [] => rfl
  | (n, t) :: l => by
    simp only [List.map_cons, List.lookup]
    cases f == n
    · exact lookup_map_snd l
    · rfl

theorem CxAt_lookup_map (ρ : String → Ty) (Γ : Cx) (n : String) :
    (CxAt ρ Γ).lookup n = (Γ.lookup n).map (Ty.substF ρ) := lookup_map_snd Γ

theorem lit_hasTy {Γ : Cx} {exp : Option Ty} {l : Lit} {s : Ty} (ρ : String → Ty)
    (h : infer E Γ exp (.lit l) = .ok s) : HasTy E (litVal l) (s.substF ρ) := by
  cases l with
  | nat n => rw [infer] at h; cases h; exact .nat n
  | str x => rw [infer] at h; cases h; exact .str x
  | char c => rw [infer] at h; cases h; exact .char c
  | bool b => rw [infer] at h; cases h; exact .bool b
  | unit => rw [infer] at h; cases h; exact .unit
  | float x => rw [infer] at h; cases h; exact .float _
  | sint b i =>
    rw [infer] at h
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact .sint b i hc.1.1 ⟨hc.1.2, hc.2⟩
    · cases h

theorem field_hasTy {L : Program → Prop} (hd : E.declsOk = true) {ρ : String → Ty} {t s : Ty}
    {f : String} {v : Val} (hv : HasTy E v (t.substF ρ)) (hf : FieldTy E t f s) :
    Post L (fieldOf v f) (fun w => HasTy E w (s.substF ρ)) := by
  rcases hf with ⟨b, rfl, rfl⟩ | ⟨a, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨n, as, rfl, hfs⟩
  · cases hv with
    | prod hx _ => exact post_pure hx
  · cases hv with
    | prod _ hy => exact post_pure hy
  · cases hv with
    | n53 n _ => exact post_pure (.nat n)
  · cases hv with
    | i53 i _ => exact post_pure (.int i)
  · cases hv with
    | @rec_ _ c vfs _ decl hc _ hvf =>
      obtain ⟨decl0, h0, hl⟩ := hfs c
      have h1 := ctorFields_substF ρ hd h0
      simp only [Ty.substF] at h1
      rw [h1] at hc
      cases hc
      simp only [fieldOf]
      split
      · rename_i w hw
        exact post_pure (hvf f w _ hw (by rw [lookup_map_snd, hl]; rfl))
      · exact post_failWith _

/-- A constructor's or an assignment's named values, each of the type its
name has (`G`). -/
theorem post_named {L : Program → Prop} {env : List (String × Val)} {ρ : String → Ty} {G : String → Option Ty}
    {d : Nat} {Γ : Cx}
    (hx : ∀ e s, InfOk E Γ e s → Post L (evalExprD d env e) (fun v => HasTy E v (s.substF ρ))) :
    ∀ {args : List (String × Expr)}, (∀ p ∈ args, ∃ t, G p.1 = some t ∧ InfOk E Γ p.2 t) →
      Post L (args.mapM fun (n, e) => do pure (n, ← evalExprD d env e))
        (fun vs => vs.map (·.1) = args.map (·.1) ∧ ∀ q ∈ vs, ∃ t, G q.1 = some t ∧ HasTy E q.2 (t.substF ρ))
  | [], _ => by rw [List.mapM_nil]; exact post_pure ⟨rfl, fun _ h => nomatch h⟩
  | (n, e) :: args, h => by
    rw [List.mapM_cons]
    obtain ⟨t, ht, hi⟩ := h (n, e) (List.mem_cons_self ..)
    have hpair : Post L (do pure (n, ← evalExprD d env e))
        (fun q => q.1 = n ∧ HasTy E q.2 (t.substF ρ)) :=
      post_bind (hx e t hi) fun v hv => post_pure ⟨rfl, hv⟩
    refine post_bind hpair fun q ⟨hq, hv⟩ => ?_
    obtain ⟨n', v⟩ := q
    dsimp only at hq hv
    subst hq
    refine post_bind (post_named hx fun p hp => h p (List.mem_cons_of_mem _ hp)) fun vs ⟨hn, hvs⟩ => post_pure ⟨?_, ?_⟩
    · simp [hn]
    · intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact ⟨t, ht, hv⟩
      · exact hvs q hq

theorem lookup_isSome_of_mem {α : Type} {k : String} : ∀ {l : List (String × α)}, k ∈ l.map (·.1) →
    (l.lookup k).isSome
  | [], h => nomatch h
  | (n, _) :: l, h => by
    simp only [List.lookup]
    cases hk : (k == n)
    · simp only [List.map_cons, List.mem_cons] at h
      rcases h with rfl | h
      · simp at hk
      · exact lookup_isSome_of_mem h
    · rfl

theorem mem_of_lookup {α : Type} {k : String} {w : α} : ∀ {l : List (String × α)}, l.lookup k = some w →
    (k, w) ∈ l
  | [], h => nomatch h
  | (n, x) :: l, h => by
    simp only [List.lookup] at h
    cases hk : (k == n)
    · rw [hk] at h; exact List.mem_cons_of_mem _ (mem_of_lookup h)
    · rw [hk] at h; cases h; rw [beq_iff_eq.1 hk]; exact List.mem_cons_self ..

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

omit ih in
/-- A numeral, at any depth that does not run out. -/
theorem post_natLit {L : Program → Prop} (d : Nat) (env : List (String × Val)) (n : Nat) :
    Post L (evalExprD d env (.lit (.nat n))) (fun v => v = .nat n) := by
  cases d with
  | zero => rw [evalExprD]; exact post_depthExhausted
  | succ d => rw [evalExprD]; exact post_pure rfl

/-- A primitive's operands, evaluated: each an operand of its type (`ArgTy`),
at the instance `ρ`. -/
theorem operands_argTy {env : List (String × Val)} {Γ : Cx} {ρ : String → Ty} {op : Prim}
    {args : List Expr} {ts : List Ty} (henv : EnvTy E env (CxAt ρ Γ)) (h : Pw (OpOk E Γ op) args ts) :
    Post (ProgOk E) (args.mapM (evalExprD d env)) (fun vs => All2 (ArgTy E op) (ts.map (Ty.substF ρ)) vs) := by
  have hpw := post_mapM_pw (f := evalExprD d env) (Q := fun t v => ArgTy E op (t.substF ρ) v)
    (fun e t ho => by
      rcases ho with ⟨exp, hi⟩ | ⟨n, rfl, hl⟩
      · exact post_mono (ih.expr env Γ ρ exp e t hi henv) fun v hv => .inl hv
      · refine post_mono (post_natLit d env n) fun v hv => ?_
        subst hv
        rcases hl with rfl | ⟨b, o, rfl, rfl⟩ | ⟨b, o, rfl, rfl⟩
        · exact .inl (.index n)
        · exact .inr ⟨n, rfl, .inl ⟨b, o, rfl, rfl⟩⟩
        · exact .inr ⟨n, rfl, .inr ⟨b, o, rfl, rfl⟩⟩) h
  refine post_mono hpw fun vs hvs => ?_
  clear hpw h
  induction hvs with
  | nil => exact .nil
  | cons hv _ ihv => exact .cons hv ihv

omit ih in
theorem sig_bool {op : Prim} {ts : List Ty} {r : Ty} (hop : op = .bool_and ∨ op = .bool_or) (h : Sig op ts r) :
    r = .bool := by
  rcases hop with rfl | rfl <;> cases h <;> rename_i h <;> simp [fixedSig] at h <;> exact h.2.symm

omit ih in
/-- The values of a call's arguments, `coerce`d to their parameters at the
callee's instance. -/
theorem pw_coerce {σ : List (String × Ty)} {ρ : String → Ty} :
    ∀ {ps : List (String × Ty)} {ss : List Ty} {vs : List Val},
    Pw (fun (pt : String × Ty) s' => coerceOk σ s' pt.2 = true) ps ss →
    Pw (fun s v => HasTy E v (s.substF ρ)) ss vs →
    Pw (fun (pt : String × Ty) v => HasTy E (coerce pt.2 v) (pt.2.substF fun n => (lookupSub σ n).substF ρ)) ps vs
  | [], [], [], .nil, .nil => .nil
  | _ :: _, _ :: _, _ :: _, .cons hc hcs, .cons hv hvs => by
    refine .cons ?_ (pw_coerce hcs hvs)
    have := coerce_hasTy hc hv
    rwa [Ty.subst_eq, Ty.substF_substF] at this

theorem expr_succ (hd : E.declsOk = true) (hfns : FnsOk E) (env : List (String × Val)) (Γ : Cx)
    (ρ : String → Ty) (exp : Option Ty) (e : Expr) (s : Ty) (h : infer E Γ exp e = .ok s)
    (henv : EnvTy E env (CxAt ρ Γ)) :
    Post (ProgOk E) (evalExprD (d + 1) env e) (fun v => HasTy E v (s.substF ρ)) := by
  cases e with
  | var n =>
    rw [evalExprD]
    exact post_lookupVar henv (CxAt_lookup ρ Γ n s (infer_var h))
  | lit l => rw [evalExprD]; exact post_pure (lit_hasTy ρ h)
  | call f args =>
    obtain ⟨dec, σ, ss, hdec, hargs, hco, rfl⟩ := infer_call h
    rw [evalExprD]
    refine post_bind (post_mapM_pw (Q := fun s v => HasTy E v (s.substF ρ))
      (fun e s ⟨exp, hi⟩ => ih.expr env Γ ρ exp e s hi henv) hargs) fun vs hvs => ?_
    refine post_read fun p hp => ?_
    rw [hp f dec hdec]
    have := ih.call dec _ vs (hfns f dec hdec) (pw_coerce hco hvs)
    rwa [Ty.subst_eq, Ty.substF_substF]
  | prim op args =>
    obtain ⟨ts, hs, hops, hinh, htm⟩ := infer_prim h
    by_cases hand : ∃ a b, op = .bool_and ∧ args = [a, b]
    · obtain ⟨a, b, rfl, rfl⟩ := hand
      obtain rfl := sig_bool (.inl rfl) hs
      rw [evalExprD]
      refine post_bind_any fun _ => post_bind_any fun c => ?_
      split
      · exact post_bind_any fun _ => post_bind_any fun c => post_pure (.bool _)
      · exact post_pure (.bool _)
    by_cases hor : ∃ a b, op = .bool_or ∧ args = [a, b]
    · obtain ⟨a, b, rfl, rfl⟩ := hor
      obtain rfl := sig_bool (.inr rfl) hs
      rw [evalExprD]
      refine post_bind_any fun _ => post_bind_any fun c => ?_
      split
      · exact post_pure (.bool _)
      · exact post_bind_any fun _ => post_bind_any fun c => post_pure (.bool _)
    rw [evalExprD.eq_7 env d op args (fun a b h1 h2 => hand ⟨a, b, h1, h2⟩)
      (fun a b h1 h2 => hor ⟨a, b, h1, h2⟩)]
    refine post_bind (operands_argTy ih henv hops) fun vs hvs => ?_
    exact evalPrim_hasTy (Sig.substF ρ hs) htm hinh ih.apply vs hvs
  | apply f args =>
    obtain ⟨ts, hf, hargs⟩ := infer_apply h
    have hargs' := checkArgs_ok hargs
    rw [evalExprD]
    refine post_bind (ih.expr env Γ ρ none f _ hf henv) fun fv hfv => ?_
    refine post_bind (post_mapM_pw (Q := fun s v => HasTy E v (s.substF ρ))
      (fun e s ⟨exp, hi⟩ => ih.expr env Γ ρ exp e s hi henv) hargs') fun vs hvs => ?_
    simp only [Ty.substF, Ty.substFs_eq_map] at hfv
    exact ih.apply fv _ _ vs hfv (all2_of_pw hvs)
  | field e f =>
    obtain ⟨t, ht, hf⟩ := infer_field h
    rw [evalExprD]
    exact post_bind (ih.expr env Γ ρ none e t ht henv) fun v hv => field_hasTy hd hv hf
  | construct ty c args =>
    obtain ⟨targs, fs, rfl, hfs, hgiven, hargs⟩ := infer_construct h
    rw [evalExprD]
    refine post_bind (post_named (G := fun n => List.lookup n fs) (fun e s ⟨exp, hi⟩ => ih.expr env Γ ρ exp e s hi henv)
      hargs) fun vals ⟨hn, hvals⟩ => post_pure ?_
    have h1 := ctorFields_substF ρ hd hfs
    simp only [Ty.substF] at h1 ⊢
    refine .rec_ h1 (fun dd hdd => ?_) (fun f w t hw ht => ?_)
    · obtain ⟨d0, hd0, rfl⟩ := List.mem_map.1 hdd
      obtain ⟨e, he⟩ := hgiven d0 hd0
      exact lookup_isSome_of_mem (hn ▸ List.mem_map_of_mem (f := (·.1)) he)
    · obtain ⟨t0, ht0, hw0⟩ := hvals (f, w) (mem_of_lookup hw)
      rw [lookup_map_snd, ht0] at ht
      cases ht
      exact hw0
  | lambda ps r body =>
    obtain ⟨rfl, hb⟩ := infer_lambda h
    rw [evalExprD]
    refine post_pure ?_
    simp only [Ty.substF, Ty.substFs_eq_map]
    exact .fn Γ ρ henv hb

end succ

end Correctness.Eval.Typing
