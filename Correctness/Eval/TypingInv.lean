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

end Correctness.Eval.Typing
