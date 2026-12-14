import Leanto.Backend.RustCheck

/-!
# A Rust tree erased back to the IR it was checked against

A tree (`Leanto/Backend/RustAst.lean`) is the IR with Rust's decorations on:
`.clone()`, `&`, `*`, `Rec::new(..)`, `x += k` for `x = index_add x k`, the tail
expression, how a closure is written. `toIRE`/`toIRB` take the decorations off.
`chkE_toIR` / `chkB_toIR` say what the checker (`Leanto/Backend/RustCheck.lean`)
buys: a tree it accepts against an IR expression or block erases to exactly that
IR. The semantics of a closure (`Sem.lean`) is the IR closure of its erased body,
so a function value computes what the IR's closure computes, and the check is
that the closure's tree is the closure's IR.
-/

namespace Correctness.Target.Rust

open Leanto.IR Leanto.Backend.Rust.Ast
open Lean (Name)

mutual
def toIRE : RExpr → Expr
  | .var x _ => .var x
  | .lit l _ _ => .lit l
  | .clone e => toIRE e
  | .borrow e => toIRE e
  | .deref e => toIRE e
  | .parenDeref e => toIRE e
  | .recCall _ e => toIRE e
  | .call f _ as => .call f (toIREs as)
  | .prim op _ as => .prim op (toIREs as)
  | .field e f _ => .field (toIRE e) f
  | .construct t c _ _ fs => .construct t c (toIRFs fs)
  | .lam ps r b _ => .lambda ps r (toIRB b)
  | .apply f _ as => .apply (toIRE f) (toIREs as)

def toIREs : List RExpr → List Expr
  | [] => []
  | e :: es => toIRE e :: toIREs es

def toIRFs : List RField → List (String × Expr)
  | [] => []
  | .mk f _ _ e :: fs => (f, toIRE e) :: toIRFs fs

def toIRAs : List RAssign → List (String × Expr)
  | [] => []
  | .mk x _ e :: ts => (x, toIRE e) :: toIRAs ts

def toIRS : RStmt → Stmt
  | .let_ x _ ty m _ e => if m then .var_ x ty (toIRE e) else .let_ x ty (toIRE e)
  | .declare x _ ty _ _ => .declare x ty
  | .assign ts => .assign (toIRAs ts)
  | .assignVal ts => .assign (toIRAs ts)
  | .assignJoin _ ts => .assign (toIRAs ts)
  | .addAssign x _ k => .assign [(x, .prim .index_add [.var x, toIRE k])]
  | .if_ _ c t e => .if_ (toIRE c) (toIRB t) (toIRB e)
  | .loop b => .loop (toIRB b)
  | .continue_ => .continue_
  | .ret _ e => .return_ (toIRE e)
  | .unreachable _ => .unreachable_
  | .match_ _ sc ty arms d => .match_ (toIRE sc) ty (toIRArms arms) (toIRD d)

def toIRArms : List RArm → List Arm
  | [] => []
  | .mk c bs _ _ b :: as => .mk c bs (toIRB b) :: toIRArms as

def toIRD : Option (List RStmt) → Option (List Stmt)
  | none => none
  | some b => some (toIRB b)

def toIRB : List RStmt → List Stmt
  | [] => []
  | s :: ss => toIRS s :: toIRB ss
end

theorem tyEq_eq' : ∀ a b : Ty, tyEq a b = true → a = b := by
  intro a
  induction a using Ty.rec (motive_2 := fun l => ∀ m, tysEq l m = true → l = m) with
  | nil => rename_i m h; cases m <;> simp_all [tysEq]
  | cons _ _ ih1 ih2 =>
    rename_i m h; cases m <;> simp_all [tysEq]
    rename_i x xs; obtain ⟨h1, h2⟩ := h
    rw [ih1 _ h1, ih2 _ h2]; simp
  | _ => intro b h; cases b <;> simp_all [tyEq, tysEq] <;> grind

theorem litEq_eq' : ∀ a b : Lit, litEq a b = true → a = b := by
  intro a b h
  cases a <;> cases b <;> simp_all [litEq]

theorem paramsEq_eq : ∀ (a b : List (String × Ty)), paramsEq a b = true → a = b
  | [], [], _ => rfl
  | (x, s) :: as, (y, t) :: bs, h => by
    simp only [paramsEq, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rw [h1, tyEq_eq' _ _ h2, paramsEq_eq as bs h3]
  | [], _ :: _, h | _ :: _, [], h => by simp [paramsEq] at h

theorem addAssign_inv (x i : String) (k : RExpr) (us : List (String × Expr))
    (h : chkS (.addAssign x i k) (.assign us) = true) :
    ∃ k', us = [(x, .prim .index_add [.var x, k'])] ∧ chkE k k' = true := by
  rcases us with _ | ⟨⟨n, e⟩, _ | ⟨u2, us2⟩⟩
  · simp [chkS] at h
  · rcases e with ⟨_⟩ | ⟨_⟩ | ⟨_, _⟩ | ⟨op, args⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
      try (simp [chkS] at h; done)
    rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> try (cases op <;> simp [chkS] at h; done)
    rcases rest with _ | ⟨c, rest⟩
    · cases op <;> try (simp [chkS] at h; done)
      rcases a with ⟨m⟩ | ⟨_⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
        try (simp [chkS] at h; done)
      simp only [chkS, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      subst h1; subst h2
      exact ⟨b, rfl, h3⟩
    · cases op <;> simp [chkS] at h
  · simp [chkS] at h

mutual
theorem chkE_toIR : ∀ (r : RExpr) (e : Expr), chkE r e = true → toIRE r = e
  | .var x _, e, h => by
    cases e <;> simp [chkE] at h
    simp [toIRE, h]
  | .lit l _ _, e, h => by
    cases e <;> simp [chkE] at h
    simp [toIRE, litEq_eq' _ _ h]
  | .clone r, e, h => by simpa [toIRE] using chkE_toIR r e (by simpa [chkE] using h)
  | .borrow r, e, h => by simpa [toIRE] using chkE_toIR r e (by simpa [chkE] using h)
  | .deref r, e, h => by simpa [toIRE] using chkE_toIR r e (by simpa [chkE] using h)
  | .parenDeref r, e, h => by simpa [toIRE] using chkE_toIR r e (by simpa [chkE] using h)
  | .recCall _ r, e, h => by simpa [toIRE] using chkE_toIR r e (by simpa [chkE] using h)
  | .call f _ as, e, h => by
    cases e <;> simp [chkE] at h
    obtain ⟨h1, h2⟩ := h
    simp [toIRE, h1, chkEs_toIR as _ h2]
  | .prim op _ as, e, h => by
    cases e <;> simp [chkE] at h
    obtain ⟨h1, h2⟩ := h
    simp [toIRE, h1, chkEs_toIR as _ h2]
  | .field r f _, e, h => by
    cases e <;> simp [chkE] at h
    obtain ⟨h1, h2⟩ := h
    simp [toIRE, h1, chkE_toIR r _ h2]
  | .construct t c _ _ fs, e, h => by
    cases e <;> simp [chkE] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    simp [toIRE, h1, h2, chkFs_toIR fs _ h3]
  | .apply f _ as, e, h => by
    cases e <;> simp [chkE] at h
    obtain ⟨h1, h2⟩ := h
    simp [toIRE, chkE_toIR f _ h1, chkEs_toIR as _ h2]
  | .lam ps r b _, e, h => by
    cases e <;> simp [chkE] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    simp [toIRE, paramsEq_eq _ _ h1, tyEq_eq' _ _ h2, chkB_toIR b _ h3]

theorem chkEs_toIR : ∀ (rs : List RExpr) (es : List Expr), chkEs rs es = true → toIREs rs = es
  | [], [], _ => rfl
  | r :: rs, e :: es, h => by
    simp only [chkEs, Bool.and_eq_true] at h
    simp [toIREs, chkE_toIR r e h.1, chkEs_toIR rs es h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [chkEs] at h

theorem chkFs_toIR : ∀ (fs : List RField) (es : List (String × Expr)), chkFs fs es = true → toIRFs fs = es
  | [], [], _ => rfl
  | .mk f _ _ r :: fs, (n, e) :: es, h => by
    simp only [chkFs, Bool.and_eq_true, beq_iff_eq] at h
    simp [toIRFs, h.1.1, chkE_toIR r e h.1.2, chkFs_toIR fs es h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [chkFs] at h

theorem chkAssign_toIR : ∀ (ts : List RAssign) (es : List (String × Expr)), chkAssign ts es = true → toIRAs ts = es
  | [], [], _ => rfl
  | .mk x _ r :: ts, (n, e) :: es, h => by
    simp only [chkAssign, Bool.and_eq_true, beq_iff_eq] at h
    have h1 : x = n := h.1.1
    simp [toIRAs, h1, chkE_toIR r e h.1.2, chkAssign_toIR ts es h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [chkAssign] at h

theorem chkS_toIR : ∀ (s : RStmt) (st : Stmt), chkS s st = true → toIRS s = st
  | .let_ x _ ty m _ e, st, h => by
    cases st <;> simp [chkS] at h
    · obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
      subst h0; subst h1
      simp [toIRS, tyEq_eq' _ _ h2, chkE_toIR e _ h3]
    · obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
      subst h0; subst h1
      simp [toIRS, tyEq_eq' _ _ h2, chkE_toIR e _ h3]
  | .declare x _ ty _ _, st, h => by
    cases st <;> simp [chkS] at h
    obtain ⟨h1, h2⟩ := h
    simp [toIRS, h1, tyEq_eq' _ _ h2]
  | .assign ts, st, h => by
    cases st <;> simp [chkS] at h
    simp [toIRS, chkAssign_toIR ts _ h]
  | .assignVal ts, st, h => by
    cases st <;> simp [chkS] at h
    simp [toIRS, chkAssign_toIR ts _ h]
  | .assignJoin _ ts, st, h => by
    cases st <;> simp [chkS] at h
    simp [toIRS, chkAssign_toIR ts _ h]
  | .addAssign x _ k, st, h => by
    cases st <;> (try simp [chkS] at h)
    rename_i us
    obtain ⟨k', h1, h2⟩ := addAssign_inv x _ k us h
    subst h1
    simp [toIRS, chkE_toIR k k' h2]
  | .if_ _ c t e, st, h => by
    cases st <;> simp [chkS] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    simp [toIRS, chkE_toIR c _ h1, chkB_toIR t _ h2, chkB_toIR e _ h3]
  | .loop b, st, h => by
    cases st <;> simp [chkS] at h
    simp [toIRS, chkB_toIR b _ h]
  | .continue_, st, h => by cases st <;> simp [chkS] at h <;> rfl
  | .ret _ e, st, h => by
    cases st <;> simp [chkS] at h
    simp [toIRS, chkE_toIR e _ h]
  | .unreachable _, st, h => by cases st <;> simp [chkS] at h <;> rfl
  | .match_ _ sc ty arms d, st, h => by
    cases st <;> simp [chkS] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    simp [toIRS, chkE_toIR sc _ h1, tyEq_eq' _ _ h2, chkArms_toIR arms _ h3, chkD_toIR d _ h4]

theorem chkArms_toIR : ∀ (rs : List RArm) (es : List Arm), chkArms rs es = true → toIRArms rs = es
  | [], [], _ => rfl
  | .mk c bs _ _ b :: rs, .mk c' bs' b' :: es, h => by
    simp only [chkArms, Bool.and_eq_true, beq_iff_eq] at h
    simp [toIRArms, h.1.1.1, h.1.1.2, chkB_toIR b b' h.1.2, chkArms_toIR rs es h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [chkArms] at h

theorem chkD_toIR : ∀ (d : Option (List RStmt)) (d' : Option (List Stmt)), chkD d d' = true → toIRD d = d'
  | none, none, _ => rfl
  | some b, some b', h => by simp [toIRD, chkB_toIR b b' (by simpa [chkD] using h)]
  | none, some _, h | some _, none, h => by simp [chkD] at h

theorem chkB_toIR : ∀ (b : List RStmt) (sts : List Stmt), chkB b sts = true → toIRB b = sts
  | [], [], _ => rfl
  | s :: ss, st :: sts, h => by
    simp only [chkB, Bool.and_eq_true] at h
    simp [toIRB, chkS_toIR s st h.1, chkB_toIR ss sts h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [chkB] at h
end

end Correctness.Target.Rust
