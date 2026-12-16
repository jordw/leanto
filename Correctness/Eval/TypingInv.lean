import Correctness.Eval.TypingEnv

/-!
# What a passing check says

Inversions of the check (`Leanto.IR.Typing.infer`, `checkBlock`, ...): each
form's `.ok` result, taken apart into the facts the evaluation proof uses.
-/

namespace Correctness.Eval.Typing

open Leanto.IR Leanto.IR.Eval Leanto.IR.Typing

theorem tyM_bind_ok {α β : Type} {m : TyM α} {f : α → TyM β} {b : β} (h : (m >>= f) = .ok b) :
    ∃ a, m = .ok a ∧ f a = .ok b := by
  cases hm : m with
  | error e => rw [hm] at h; cases h
  | ok a => rw [hm] at h; exact ⟨a, rfl, h⟩

/-- A guard: the check went on past it. -/
theorem tyM_guard {β : Type} {c : Bool} {msg : String} {k : Unit → TyM β} {b : β}
    (h : (if c = true then (throw msg : TyM Unit) >>= k else k ()) = .ok b) : c = false ∧ k () = .ok b := by
  cases c
  · exact ⟨rfl, h⟩
  · cases h

variable {E : Typing.Env} {Γ : Cx}

theorem infer_var {exp : Option Ty} {n : String} {s : Ty} (h : infer E Γ exp (.var n) = .ok s) :
    Γ.lookup n = some s := by
  rw [infer] at h
  split at h
  · cases h; assumption
  · cases h

theorem infer_lambda {exp : Option Ty} {ps : List (String × Ty)} {r : Ty} {body : List Stmt} {s : Ty}
    (h : infer E Γ exp (.lambda ps r body) = .ok s) :
    s = .fn (ps.map (·.2)) r ∧ checkBlock E (Γ ++ ps) r body = .ok () := by
  rw [infer] at h
  obtain ⟨u, hu, h⟩ := tyM_bind_ok h
  cases h
  exact ⟨rfl, hu⟩

theorem infer_apply {exp : Option Ty} {f : Expr} {args : List Expr} {s : Ty}
    (h : infer E Γ exp (.apply f args) = .ok s) :
    ∃ ts, infer E Γ none f = .ok (.fn ts s) ∧ checkArgs E Γ args ts = .ok () := by
  rw [infer] at h
  obtain ⟨t, ht, h⟩ := tyM_bind_ok h
  split at h
  · obtain ⟨u, hu, h⟩ := tyM_bind_ok h
    cases h
    exact ⟨_, ht, hu⟩
  · cases h

/-- Two lists related pointwise. -/
inductive Pw {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : Pw R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} : R a b → Pw R as bs → Pw R (a :: as) (b :: bs)

/-- `e` checks at exactly `t` (under some expected type). -/
def InfOk (E : Typing.Env) (Γ : Cx) (e : Expr) (t : Ty) : Prop := ∃ exp, infer E Γ exp e = .ok t

theorem checkArgs_ok : ∀ {args : List Expr} {ts : List Ty}, checkArgs E Γ args ts = .ok () →
    Pw (InfOk E Γ) args ts
  | [], [], _ => .nil
  | e :: es, t :: ts, h => by
    rw [checkArgs] at h
    obtain ⟨s, hs, h1⟩ := tyM_bind_ok h
    obtain ⟨hst, h2⟩ := tyM_guard h1
    have : s = t := Ty.eq_of_eqb (by simpa using hst)
    subst this
    exact .cons ⟨_, hs⟩ (checkArgs_ok h2)
  | [], _ :: _, h | _ :: _, [], h => by simp [checkArgs] at h

theorem inferCall_ok : ∀ {ps : List (String × Ty)} {es : List Expr} {σ0 σ : List (String × Ty)}
    {ss : List Ty}, inferCall E Γ ps es σ0 = .ok (σ, ss) →
    Pw (InfOk E Γ) es ss ∧ ps.length = ss.length
  | [], [], _, _, _, h => by rw [inferCall] at h; cases h; exact ⟨.nil, rfl⟩
  | (_, p) :: ps, e :: es, σ0, σ, ss, h => by
    rw [inferCall] at h
    obtain ⟨s, hs, h⟩ := tyM_bind_ok h
    obtain ⟨_, h⟩ := tyM_guard h
    obtain ⟨r, hr, h⟩ := tyM_bind_ok h
    obtain ⟨σ'', ss'⟩ := r
    cases h
    obtain ⟨h1, h2⟩ := inferCall_ok hr
    exact ⟨.cons ⟨_, hs⟩ h1, by simp [h2]⟩
  | [], _ :: _, _, _, _, h | _ :: _, [], _, _, _, h => by simp [inferCall] at h

theorem forall2_of_zip_all {α β : Type} {R : α → β → Prop} [∀ a b, Decidable (R a b)] :
    ∀ {xs : List α} {ys : List β}, xs.length = ys.length →
      ((xs.zip ys).all fun p => decide (R p.1 p.2)) = true → Pw R xs ys
  | [], [], _, _ => .nil
  | x :: xs, y :: ys, hl, h => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    exact .cons h.1 (forall2_of_zip_all (by simpa using hl) h.2)
  | [], _ :: _, hl, _ | _ :: _, [], hl, _ => by cases hl

theorem infer_call {exp : Option Ty} {f : Lean.Name} {args : List Expr} {s : Ty}
    (h : infer E Γ exp (.call f args) = .ok s) :
    ∃ dec σ ss, E.fns[f]? = some dec ∧ Pw (InfOk E Γ) args ss ∧
      Pw (fun (pt : String × Ty) s' => coerceOk σ s' pt.2 = true) dec.params ss ∧
      s = dec.ret.subst σ := by
  rw [infer] at h
  split at h
  · rename_i dec hdec
    obtain ⟨r, hr, h⟩ := tyM_bind_ok h
    obtain ⟨σ, ss⟩ := r
    obtain ⟨hall, h⟩ := tyM_guard h
    cases h
    obtain ⟨h1, h2⟩ := inferCall_ok hr
    refine ⟨dec, σ, ss, hdec, h1, ?_, rfl⟩
    refine forall2_of_zip_all (R := fun (pt : String × Ty) s' => coerceOk σ s' pt.2 = true) h2 ?_
    simpa using hall
  · cases h

/-- A numeral operand the check takes at the operand's type as it is: an
`index`, or a fixed width's operand of the primitive's width. -/
def LitOp (op : Prim) (t : Ty) (e : Expr) : Prop :=
  ∃ n, e = .lit (.nat n) ∧ (t = .index ∨ (∃ b o, op = .uint b o ∧ t = .uint b) ∨
    (∃ b o, op = .sint b o ∧ t = .sint b))

theorem litOperand_ok {op : Prim} {i : Nat} {e : Expr} {t : Ty} (h : litOperand op i e t = true) :
    LitOp op t e := by
  unfold litOperand at h
  split at h
  · exact ⟨_, rfl, .inl rfl⟩
  · rename_i n b b' o
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, _⟩ := h
    exact ⟨_, rfl, .inr (.inl ⟨_, _, rfl, rfl⟩)⟩
  · rename_i n b b' o
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, _⟩, _⟩ := h
    exact ⟨_, rfl, .inr (.inr ⟨_, _, rfl, rfl⟩)⟩
  · cases h

/-- A primitive's operand at its operand type: checked at it, or a numeral. -/
def OpOk (E : Typing.Env) (Γ : Cx) (op : Prim) (e : Expr) (t : Ty) : Prop := InfOk E Γ e t ∨ LitOp op t e

/-- The pre-inferred operand types (`inferOpt`), each the operand's own. -/
def PreOk (E : Typing.Env) (Γ : Cx) (es : List Expr) (pre : List (Option Ty)) : Prop :=
  ∀ e q, (e, some q) ∈ es.zip pre → infer E Γ none e = .ok q

theorem inferOpt_ok : ∀ {es : List Expr} {pre : List (Option Ty)}, inferOpt E Γ es = .ok pre →
    PreOk E Γ es pre
  | [], pre, _ => by intro e q hm; simp at hm
  | e :: es, pre, h => by
    rw [inferOpt] at h
    obtain ⟨tl, htl, h⟩ := tyM_bind_ok h
    cases h
    intro e' q hm
    simp only [List.zip_cons_cons, List.mem_cons] at hm
    rcases hm with hm | hm
    · simp only [Prod.mk.injEq] at hm
      obtain ⟨rfl, hq⟩ := hm
      split at hq
      · rename_i t ht; cases hq; exact ht
      · cases hq
    · exact inferOpt_ok htl e' q hm

theorem checkOperands_ok {op : Prim} : ∀ {i : Nat} {es : List Expr} {ts : List Ty} {pre : List (Option Ty)},
    checkOperands E Γ op i es ts pre = .ok () → PreOk E Γ es pre → Pw (OpOk E Γ op) es ts
  | _, [], [], _, _, _ => .nil
  | i, e :: es, t :: ts, pre, h, hp => by
    rw [checkOperands] at h
    have hp' : PreOk E Γ es pre.tail := by
      intro e' q hm
      cases pre with
      | nil => simp at hm
      | cons o pre => exact hp e' q (by simp only [List.zip_cons_cons, List.mem_cons]; exact .inr hm)
    have hinf : ∀ (h : (do
        let s ← infer E Γ (some t) e
        if (!s.eqb t) = true then
          (throw (toString "primitive " ++ toString op.name ++ toString ": operand " ++ toString i ++
            toString " is a " ++ toString s.text ++ toString ", not a " ++ toString t.text) : TyM Unit) >>=
            fun _ => checkOperands E Γ op (i + 1) es ts pre.tail
        else checkOperands E Γ op (i + 1) es ts pre.tail) = .ok ()),
        Pw (OpOk E Γ op) (e :: es) (t :: ts) := by
      intro h0
      obtain ⟨s, hs, h1⟩ := tyM_bind_ok h0
      obtain ⟨hst, h2⟩ := tyM_guard h1
      have : s = t := Ty.eq_of_eqb (by simpa using hst)
      subst this
      exact .cons (.inl ⟨_, hs⟩) (checkOperands_ok h2 hp')
    cases hl : litOperand op i e t
    · cases pre with
      | nil => exact hinf (by simpa [hl] using h)
      | cons o pre =>
        cases o with
        | none => exact hinf (by simpa [hl] using h)
        | some q =>
          cases hq : Ty.eqb q t
          · exact hinf (by simpa [hl, hq] using h)
          · have hqt : q = t := Ty.eq_of_eqb hq
            subst hqt
            have h2 : checkOperands E Γ op (i + 1) es ts pre = .ok () := by simpa [hl, hq] using h
            exact .cons (.inl ⟨_, hp e q (by simp)⟩) (checkOperands_ok h2 hp')
    · have h2 : checkOperands E Γ op (i + 1) es ts pre.tail = .ok () := by simpa [hl] using h
      exact .cons (.inr (litOperand_ok hl)) (checkOperands_ok h2 hp')
  | _, [], _ :: _, _, h, _ | _, _ :: _, [], _, h, _ => by simp [checkOperands] at h

theorem infer_prim {exp : Option Ty} {op : Prim} {args : List Expr} {s : Ty}
    (h : infer E Γ exp (.prim op args) = .ok s) :
    ∃ ts, Sig op ts s ∧ Pw (OpOk E Γ op) args ts ∧
      (op = .list_get_bang → E.inhabitedOk = true) ∧ tmapLike op = false := by
  rw [infer] at h
  obtain ⟨pre, hpre, h⟩ := tyM_bind_ok h
  split at h
  · rename_i ts r hs _
    obtain ⟨h1, h⟩ := tyM_guard h
    obtain ⟨h2, h⟩ := tyM_guard h
    obtain ⟨_, h⟩ := tyM_guard h
    obtain ⟨u, hu, h⟩ := tyM_bind_ok h
    cases h
    refine ⟨ts, hs, checkOperands_ok hu (inferOpt_ok hpre), fun hop => ?_, ?_⟩
    · subst hop; simpa [Prim.isGetBang] using h1
    · cases op <;> first | rfl | simp [Prim.isTmap] at h2
  · obtain ⟨x, _, h⟩ := tyM_bind_ok h
    split at h <;> cases h

/-! ## Fields and constructors -/

/-- What a field read's check says of the record's type `t`. -/
def FieldTy (E : Typing.Env) (t : Ty) (f : String) (s : Ty) : Prop :=
  (∃ b, t = .prod s b ∧ f = "fst") ∨ (∃ a, t = .prod a s ∧ f = "snd") ∨
  (t = .bounded false ∧ f = "val" ∧ s = .nat) ∨ (t = .bounded true ∧ f = "val" ∧ s = .int) ∨
  (∃ n as, t = .named n as ∧ ∀ c, ∃ decl, ctorFields E t c = some decl ∧ decl.lookup f = some s)

theorem lookup_map_find {g : Field → Ty} {f : String} {fd : Field} (fs : List Field)
    (h : fs.find? (·.name == f) = some fd) : (fs.map fun x => (x.name, g x)).lookup f = some (g fd) := by
  induction fs with
  | nil => cases h
  | cons x fs ih =>
    simp only [List.find?_cons] at h
    simp only [List.map_cons, List.lookup]
    cases hx : (x.name == f)
    · rw [hx] at h
      have : (f == x.name) = false := by
        rw [beq_eq_false_iff_ne] at hx ⊢; exact Ne.symm hx
      rw [this]
      exact ih h
    · rw [hx] at h
      cases h
      simp [beq_iff_eq.1 hx]

theorem infer_field {exp : Option Ty} {e : Expr} {f : String} {s : Ty}
    (h : infer E Γ exp (.field e f) = .ok s) : ∃ t, infer E Γ none e = .ok t ∧ FieldTy E t f s := by
  rw [infer] at h
  obtain ⟨t, ht, h⟩ := tyM_bind_ok h
  refine ⟨t, ht, ?_⟩
  split at h
  · cases h; exact .inl ⟨_, rfl, rfl⟩
  · cases h; exact .inr (.inl ⟨_, rfl, rfl⟩)
  · cases h; exact .inr (.inr (.inl ⟨rfl, rfl, rfl⟩))
  · cases h; exact .inr (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩)))
  · split at h
    · next n' ps fs hty =>
      split at h
      · cases h
      · next hlen =>
        split at h
        · next fd hfd =>
          cases h
          refine .inr (.inr (.inr (.inr ⟨_, _, rfl, fun c =>
            ⟨_, ?_, lookup_map_find (g := fun x => x.ty.subst (ps.zip _)) _ hfd⟩⟩)))
          simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hlen
          simp [ctorFields, hty, hlen]
        · cases h
    · cases h
  · cases h

/-- Every declared field is given. -/
def FieldsGiven (fs : List (String × Ty)) (args : List (String × Expr)) : Prop :=
  ∀ d ∈ fs, ∃ e, (d.1, e) ∈ args

theorem fieldsGiven_of_names {fs : List (String × Ty)} {args : List (String × Expr)}
    (h : args.map (·.1) = fs.map (·.1)) : FieldsGiven fs args := by
  intro d hd
  have : d.1 ∈ args.map (·.1) := h ▸ List.mem_map_of_mem hd
  obtain ⟨p, hp, hpd⟩ := List.mem_map.1 this
  exact ⟨p.2, hpd ▸ hp⟩

theorem fieldsGiven_of_all {fs : List (String × Ty)} {args : List (String × Expr)}
    (h : (fs.all fun x => args.any (·.1 == x.1)) = true) : FieldsGiven fs args := by
  intro d hd
  have := List.all_eq_true.1 h d hd
  obtain ⟨p, hp, hpd⟩ := List.any_eq_true.1 this
  have : p.1 = d.1 := by simpa using hpd
  exact ⟨p.2, this ▸ hp⟩

theorem checkFields_ok {fs : List (String × Ty)} : ∀ {args : List (String × Expr)},
    checkFields E Γ args fs = .ok () → ∀ p ∈ args, ∃ t, fs.lookup p.1 = some t ∧ InfOk E Γ p.2 t
  | [], _ => fun _ h => nomatch h
  | (n, e) :: rest, h => by
    rw [checkFields] at h
    split at h
    · rename_i t ht
      obtain ⟨s, hs, h1⟩ := tyM_bind_ok h
      obtain ⟨hst, h2⟩ := tyM_guard h1
      have : s = t := Ty.eq_of_eqb (by simpa using hst)
      subst this
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨s, ht, _, hs⟩
      · exact checkFields_ok h2 p hp
    · cases h

theorem infer_construct {exp : Option Ty} {ty : Lean.Name} {c : String} {args : List (String × Expr)} {s : Ty}
    (h : infer E Γ exp (.construct ty c args) = .ok s) :
    ∃ targs fs, s = .named ty targs ∧ ctorFields E (.named ty targs) c = some fs ∧
      FieldsGiven fs args ∧ ∀ p ∈ args, ∃ t, fs.lookup p.1 = some t ∧ InfOk E Γ p.2 t := by
  rw [infer] at h
  obtain ⟨targs, _, h⟩ := tyM_bind_ok h
  split at h
  · rename_i fs hfs
    refine ⟨targs, fs, ?_⟩
    split at h
    · rename_i hne
      split at h
      · cases h
      · rename_i hall
        obtain ⟨u, hu, h⟩ := tyM_bind_ok h
        cases h
        simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at hall
        exact ⟨rfl, hfs, fieldsGiven_of_all hall.2, checkFields_ok hu⟩
    · rename_i heq
      obtain ⟨u, hu, h⟩ := tyM_bind_ok h
      cases h
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at heq
      exact ⟨rfl, hfs, fieldsGiven_of_names heq, checkFields_ok hu⟩
  · cases h

/-! ## Statements -/

variable {ret : Ty} {rest : List Stmt}

theorem checkBlock_let {n : String} {t : Ty} {e : Expr} (h : checkBlock E Γ ret (.let_ n t e :: rest) = .ok ()) :
    ∃ s, infer E Γ (some t) e = .ok s ∧ coerceOk [] s t = true ∧ checkBlock E ((n, t) :: Γ) ret rest = .ok () := by
  rw [checkBlock] at h
  obtain ⟨s, hs, h1⟩ := tyM_bind_ok h
  obtain ⟨hc, h2⟩ := tyM_guard h1
  exact ⟨s, hs, by simpa using hc, h2⟩

theorem checkBlock_var {n : String} {t : Ty} {e : Expr} (h : checkBlock E Γ ret (.var_ n t e :: rest) = .ok ()) :
    ∃ s, infer E Γ (some t) e = .ok s ∧ coerceOk [] s t = true ∧ checkBlock E ((n, t) :: Γ) ret rest = .ok () := by
  rw [checkBlock] at h
  obtain ⟨s, hs, h1⟩ := tyM_bind_ok h
  obtain ⟨hc, h2⟩ := tyM_guard h1
  exact ⟨s, hs, by simpa using hc, h2⟩

theorem checkBlock_declare {n : String} {t : Ty} (h : checkBlock E Γ ret (.declare n t :: rest) = .ok ()) :
    checkBlock E ((n, t) :: Γ) ret rest = .ok () := by
  rw [checkBlock] at h; exact h

theorem checkAssigns_ok : ∀ {ts : List (String × Expr)}, checkAssigns E Γ ts = .ok () →
    ∀ p ∈ ts, ∃ t, Γ.lookup p.1 = some t ∧ InfOk E Γ p.2 t
  | [], _ => fun _ h => nomatch h
  | (n, e) :: rest, h => by
    rw [checkAssigns] at h
    split at h
    · rename_i t ht
      obtain ⟨s, hs, h1⟩ := tyM_bind_ok h
      obtain ⟨hst, h2⟩ := tyM_guard h1
      have : s = t := Ty.eq_of_eqb (by simpa using hst)
      subst this
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨s, ht, _, hs⟩
      · exact checkAssigns_ok h2 p hp
    · cases h

theorem checkBlock_assign {ts : List (String × Expr)} (h : checkBlock E Γ ret (.assign ts :: rest) = .ok ()) :
    (∀ p ∈ ts, ∃ t, Γ.lookup p.1 = some t ∧ InfOk E Γ p.2 t) ∧ checkBlock E Γ ret rest = .ok () := by
  rw [checkBlock] at h
  obtain ⟨u, hu, h⟩ := tyM_bind_ok h
  exact ⟨checkAssigns_ok hu, h⟩

/-- An arm's binders: each a field of the constructor (`fs`), at its type. -/
inductive BindsCx (fs : List (String × Ty)) : Cx → List (String × String) → Cx → Prop where
  | nil {Γ : Cx} : BindsCx fs Γ [] Γ
  | cons {Γ Γ' : Cx} {f l : String} {ft : Ty} {rest : List (String × String)} :
      fs.lookup f = some ft → BindsCx fs ((l, ft) :: Γ) rest Γ' → BindsCx fs Γ ((f, l) :: rest) Γ'

theorem BindsCx.extends {fs : List (String × Ty)} {Γ Γ' : Cx} {bs : List (String × String)}
    (h : BindsCx fs Γ bs Γ') : ∃ Δ, Γ' = Δ ++ Γ := by
  induction h with
  | nil => exact ⟨[], rfl⟩
  | @cons Γ0 _ _ l ft _ _ _ ih =>
    obtain ⟨Δ, rfl⟩ := ih
    exact ⟨Δ ++ [(l, ft)], by simp⟩

theorem foldlM_binds {fs : List (String × Ty)} {g : Cx → String × String → TyM Cx}
    (hg : ∀ Γ f l Γ', g Γ (f, l) = .ok Γ' → ∃ ft, fs.lookup f = some ft ∧ Γ' = (l, ft) :: Γ) :
    ∀ {bs : List (String × String)} {Γ Γ' : Cx}, bs.foldlM g Γ = .ok Γ' → BindsCx fs Γ bs Γ'
  | [], _, _, h => by cases h; exact .nil
  | (f, l) :: bs, Γ, Γ', h => by
    rw [List.foldlM_cons] at h
    obtain ⟨Γ1, h1, h2⟩ := tyM_bind_ok h
    obtain ⟨ft, hft, rfl⟩ := hg _ _ _ _ h1
    exact .cons hft (foldlM_binds hg h2)

theorem checkArms_mem {t : Ty} : ∀ {arms : List Arm}, checkArms E Γ ret t arms = .ok () →
    ∀ c binds body, Arm.mk c binds body ∈ arms →
      ∃ fs Γ', ctorFields E t c = some fs ∧ BindsCx fs Γ binds Γ' ∧ checkBlock E Γ' ret body = .ok ()
  | [], _ => fun _ _ _ h => nomatch h
  | .mk c binds body :: rest, h => by
    rw [checkArms] at h
    split at h
    · rename_i fs hfs
      obtain ⟨Γ', hΓ, h1⟩ := tyM_bind_ok h
      obtain ⟨u, hu, h2⟩ := tyM_bind_ok h1
      intro c' binds' body' hm
      rcases List.mem_cons.1 hm with hm | hm
      · cases hm
        refine ⟨fs, Γ', hfs, foldlM_binds (fun Γ f l Γ' hg => ?_) hΓ, hu⟩
        dsimp only at hg
        split at hg
        · rename_i ft hft; cases hg; exact ⟨ft, hft, rfl⟩
        · cases hg
      · exact checkArms_mem h2 c' binds' body' hm
    · cases h

theorem checkBlock_match {sc : Expr} {t : Ty} {arms : List Arm} {dflt : Option (List Stmt)}
    (h : checkBlock E Γ ret (.match_ sc t arms dflt :: rest) = .ok ()) :
    InfOk E Γ sc t ∧ checkArms E Γ ret t arms = .ok () ∧
      (∀ b, dflt = some b → checkBlock E Γ ret b = .ok ()) ∧ checkBlock E Γ ret rest = .ok () := by
  rw [checkBlock] at h
  obtain ⟨s, hs, h1⟩ := tyM_bind_ok h
  obtain ⟨hst, h2⟩ := tyM_guard h1
  have : s = t := Ty.eq_of_eqb (by simpa using hst)
  subst this
  obtain ⟨u, hu, h3⟩ := tyM_bind_ok h2
  dsimp only at h3
  cases dflt with
  | none =>
    refine ⟨⟨_, hs⟩, hu, ?_, h3⟩
    intro b hb
    cases hb
  | some b =>
    obtain ⟨u', hu', h4⟩ := tyM_bind_ok h3
    exact ⟨⟨_, hs⟩, hu, fun b' hb => by cases hb; exact hu', h4⟩

theorem checkBlock_if {c : Expr} {t e : List Stmt} (h : checkBlock E Γ ret (.if_ c t e :: rest) = .ok ()) :
    InfOk E Γ c .bool ∧ checkBlock E Γ ret t = .ok () ∧ checkBlock E Γ ret e = .ok () ∧
      checkBlock E Γ ret rest = .ok () := by
  rw [checkBlock] at h
  obtain ⟨s, hs, h1⟩ := tyM_bind_ok h
  obtain ⟨hst, h2⟩ := tyM_guard h1
  have : s = .bool := Ty.eq_of_eqb (by simpa using hst)
  subst this
  obtain ⟨u, hu, h3⟩ := tyM_bind_ok h2
  obtain ⟨u', hu', h4⟩ := tyM_bind_ok h3
  exact ⟨⟨_, hs⟩, hu, hu', h4⟩

theorem checkBlock_loop {b : List Stmt} (h : checkBlock E Γ ret (.loop b :: rest) = .ok ()) :
    checkBlock E Γ ret b = .ok () ∧ checkBlock E Γ ret rest = .ok () := by
  rw [checkBlock] at h
  obtain ⟨u, hu, h1⟩ := tyM_bind_ok h
  exact ⟨hu, h1⟩

theorem checkBlock_continue (h : checkBlock E Γ ret (.continue_ :: rest) = .ok ()) :
    checkBlock E Γ ret rest = .ok () := by
  rw [checkBlock] at h; exact h

theorem checkBlock_return {e : Expr} (h : checkBlock E Γ ret (.return_ e :: rest) = .ok ()) :
    ∃ s, infer E Γ (some ret) e = .ok s ∧ coerceOk [] s ret = true ∧ checkBlock E Γ ret rest = .ok () := by
  rw [checkBlock] at h
  obtain ⟨s, hs, h1⟩ := tyM_bind_ok h
  obtain ⟨hc, h2⟩ := tyM_guard h1
  exact ⟨s, hs, by simpa using hc, h2⟩

end Correctness.Eval.Typing
