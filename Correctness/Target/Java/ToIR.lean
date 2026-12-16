import Leanto.Backend.JavaCheck
import Correctness.Target.Rust.ToIR

/-!
# A Java tree erased back to the IR it was checked against

A tree (`Leanto/Backend/JavaAst.lean`) is the IR with Java's decorations on: an
unboxing cast, the written names, a statement's copies of captured locals
(`pre`), a negated `if` (`ifNot`), how a `match` is written, an unwritten
`continue`. `toIRE`/`toIRB` take them off. `chkE_toIR` / `chkB_toIR` say what the
checker (`Leanto/Backend/JavaCheck.lean`) buys: a tree it accepts against an IR
expression or block erases to exactly that IR. The semantics of a lambda
(`Sem.lean`) is the IR closure of its erased body, so a function value computes
what the IR's closure computes.
-/

namespace Correctness.Target.Java

open Leanto.IR Leanto.Backend.Java.Ast
open Leanto.Backend.Rust.Ast (tyEq litEq paramsEq)
open Correctness.Target.Rust (tyEq_eq' litEq_eq' paramsEq_eq)
open Lean (Name)

mutual
def toIRE : JExpr → Expr
  | .var x _ => .var x
  | .known x _ => .var x
  | .lit l _ _ => .lit l
  | .cast _ e => toIRE e
  | .call f _ as => .call f (toIREs as)
  | .prim op _ as => .prim op (toIREs as)
  | .field e f _ => .field (toIRE e) f
  | .construct t c _ _ fs => .construct t c (toIRFs fs)
  | .lam ps r b _ => .lambda ps r (toIRB b)
  | .apply f _ as => .apply (toIRE f) (toIREs as)

def toIREs : List JExpr → List Expr
  | [] => []
  | e :: es => toIRE e :: toIREs es

def toIRFs : List JField → List (String × Expr)
  | [] => []
  | .mk f e :: fs => (f, toIRE e) :: toIRFs fs

def toIRAs : List JAssign → List (String × Expr)
  | [] => []
  | .mk x _ _ e :: ts => (x, toIRE e) :: toIRAs ts

def toIRS : JStmt → Stmt
  | .pre _ s => toIRS s
  | .local x _ ty m _ e => if m then .var_ x ty (toIRE e) else .let_ x ty (toIRE e)
  | .declare x _ ty _ => .declare x ty
  | .assign ts => .assign (toIRAs ts)
  | .if_ c t e => .if_ (toIRE c) (toIRB t) (toIRB e)
  | .ifNot c _ t e => .if_ (toIRE c) (toIRB t) (toIRB e)
  | .loop b => .loop (toIRB b)
  | .continue_ _ => .continue_
  | .ret e => .return_ (toIRE e)
  | .unreachable _ => .unreachable_
  | .match_ sc ty arms d _ => .match_ (toIRE sc) ty (toIRArms arms) (toIRD d)

def toIRArms : List JArm → List Arm
  | [] => []
  | .mk c bs _ _ b :: as => .mk c bs (toIRB b) :: toIRArms as

def toIRD : Option (List JStmt) → Option (List Stmt)
  | none => none
  | some b => some (toIRB b)

def toIRB : List JStmt → List Stmt
  | [] => []
  | s :: ss => toIRS s :: toIRB ss
end

mutual
theorem chkE_toIR : ∀ (r : JExpr) (e : Expr), chkE r e = true → toIRE r = e
  | .var x _, e, h => by
    cases e <;> simp [chkE] at h
    simp [toIRE, h]
  | .known x _, e, h => by
    cases e <;> simp [chkE] at h
    simp [toIRE, h]
  | .lit l _ _, e, h => by
    cases e <;> simp [chkE] at h
    simp [toIRE, litEq_eq' _ _ h]
  | .cast _ r, e, h => by simpa [toIRE] using chkE_toIR r e (by simpa [chkE] using h)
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

theorem chkEs_toIR : ∀ (rs : List JExpr) (es : List Expr), chkEs rs es = true → toIREs rs = es
  | [], [], _ => rfl
  | r :: rs, e :: es, h => by
    simp only [chkEs, Bool.and_eq_true] at h
    simp [toIREs, chkE_toIR r e h.1, chkEs_toIR rs es h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [chkEs] at h

theorem chkFs_toIR : ∀ (fs : List JField) (es : List (String × Expr)), chkFs fs es = true → toIRFs fs = es
  | [], [], _ => rfl
  | .mk f r :: fs, (n, e) :: es, h => by
    simp only [chkFs, Bool.and_eq_true, beq_iff_eq] at h
    simp [toIRFs, h.1.1, chkE_toIR r e h.1.2, chkFs_toIR fs es h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [chkFs] at h

theorem chkAssign_toIR : ∀ (ts : List JAssign) (es : List (String × Expr)), chkAssign ts es = true → toIRAs ts = es
  | [], [], _ => rfl
  | .mk x _ _ r :: ts, (n, e) :: es, h => by
    simp only [chkAssign, Bool.and_eq_true, beq_iff_eq] at h
    have h1 : x = n := h.1.1
    simp [toIRAs, h1, chkE_toIR r e h.1.2, chkAssign_toIR ts es h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [chkAssign] at h

theorem chkS_toIR : ∀ (s : JStmt) (st : Stmt), chkS s st = true → toIRS s = st
  | .pre _ s, st, h => by simpa [toIRS] using chkS_toIR s st (by simpa [chkS] using h)
  | .local x _ ty m _ e, st, h => by
    cases st <;> simp [chkS] at h
    · obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
      subst h0; subst h1
      simp [toIRS, tyEq_eq' _ _ h2, chkE_toIR e _ h3]
    · obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
      subst h0; subst h1
      simp [toIRS, tyEq_eq' _ _ h2, chkE_toIR e _ h3]
  | .declare x _ ty _, st, h => by
    cases st <;> simp [chkS] at h
    obtain ⟨h1, h2⟩ := h
    simp [toIRS, h1, tyEq_eq' _ _ h2]
  | .assign ts, st, h => by
    cases st <;> simp [chkS] at h
    simp [toIRS, chkAssign_toIR ts _ h]
  | .if_ c t e, st, h => by
    cases st <;> simp [chkS] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    simp [toIRS, chkE_toIR c _ h1, chkB_toIR t _ h2, chkB_toIR e _ h3]
  | .ifNot c _ t e, st, h => by
    cases st <;> simp [chkS] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    simp [toIRS, chkE_toIR c _ h1, chkB_toIR t _ h2, chkB_toIR e _ h3]
  | .loop b, st, h => by
    cases st <;> simp [chkS] at h
    simp [toIRS, chkB_toIR b _ h]
  | .continue_ _, st, h => by cases st <;> simp [chkS] at h <;> rfl
  | .ret e, st, h => by
    cases st <;> simp [chkS] at h
    simp [toIRS, chkE_toIR e _ h]
  | .unreachable _, st, h => by cases st <;> simp [chkS] at h <;> rfl
  | .match_ sc ty arms d _, st, h => by
    cases st <;> simp [chkS] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    simp [toIRS, chkE_toIR sc _ h1, tyEq_eq' _ _ h2, chkArms_toIR arms _ h3, chkD_toIR d _ h4]

theorem chkArms_toIR : ∀ (rs : List JArm) (es : List Arm), chkArms rs es = true → toIRArms rs = es
  | [], [], _ => rfl
  | .mk c bs _ _ b :: rs, .mk c' bs' b' :: es, h => by
    simp only [chkArms, Bool.and_eq_true, beq_iff_eq] at h
    simp [toIRArms, h.1.1.1, h.1.1.2, chkB_toIR b b' h.1.2, chkArms_toIR rs es h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [chkArms] at h

theorem chkD_toIR : ∀ (d : Option (List JStmt)) (d' : Option (List Stmt)), chkD d d' = true → toIRD d = d'
  | none, none, _ => rfl
  | some b, some b', h => by simp [toIRD, chkB_toIR b b' (by simpa [chkD] using h)]
  | none, some _, h | some _, none, h => by simp [chkD] at h

theorem chkB_toIR : ∀ (b : List JStmt) (sts : List Stmt), chkB b sts = true → toIRB b = sts
  | [], [], _ => rfl
  | s :: ss, st :: sts, h => by
    simp only [chkB, Bool.and_eq_true] at h
    simp [toIRB, chkS_toIR s st h.1, chkB_toIR ss sts h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [chkB] at h
end

end Correctness.Target.Java
