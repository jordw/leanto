import Leanto.Backend.PyCheck
import Correctness.Target.Rust.ToIR

/-!
# A Python tree erased back to the IR it was checked against

A tree (`Leanto/Backend/PyAst.lean`) is the IR with Python's spelling on: a
template per node, the layout of `if` and `match`, and the conversion of a bound
value (`coerce`, which erases to its operand: the IR converts where it binds).
`toIRE`/`toIRB` take the spelling off. `chkE_toIR` / `chkB_toIR` say what the
checker (`Leanto/Backend/PyCheck.lean`) buys: a tree it accepts against an IR
expression or block erases to exactly that IR, whatever the kinds. The semantics of
a function value (`Sem.lean`) is the IR closure of its erased body.
-/

namespace Correctness.Target.Py

open Leanto.IR Leanto.Backend.Python Leanto.Backend.Python.Ast
open Leanto.Backend.Rust.Ast (tyEq tysEq litEq paramsEq)
open Correctness.Target.Rust (tyEq_eq' litEq_eq' paramsEq_eq)
open Lean (Name)

mutual
def toIRE : PExpr → Expr
  | .var x _ => .var x
  | .lit l _ => .lit l
  | .call f _ as => .call f (toIREs as)
  | .prim op _ _ as => .prim op (toIREs as)
  | .field e f _ => .field (toIRE e) f
  | .construct t c _ fs => .construct t c (toIRFs fs)
  | .lam ps r b _ => .lambda ps r (toIRB b)
  | .apply f _ as => .apply (toIRE f) (toIREs as)
  | .coerce _ _ e => toIRE e

def toIREs : List PExpr → List Expr
  | [] => []
  | e :: es => toIRE e :: toIREs es

def toIRFs : List PField → List (String × Expr)
  | [] => []
  | .mk f e :: fs => (f, toIRE e) :: toIRFs fs

def toIRAs : List PAssign → List (String × Expr)
  | [] => []
  | .mk x _ e :: ts => (x, toIRE e) :: toIRAs ts

def toIRS : PStmt → Stmt
  | .let_ x _ ty m _ e => if m then .var_ x ty (toIRE e) else .let_ x ty (toIRE e)
  | .declare x _ ty _ => .declare x ty
  | .assign ts => .assign (toIRAs ts)
  | .if_ c t e _ => .if_ (toIRE c) (toIRB t) (toIRB e)
  | .loop b => .loop (toIRB b)
  | .continue_ => .continue_
  | .ret e => .return_ (toIRE e)
  | .unreachable _ => .unreachable_
  | .match_ sc ty arms d _ _ => .match_ (toIRE sc) ty (toIRArms arms) (toIRD d)

def toIRArms : List PArm → List Arm
  | [] => []
  | .mk c bs _ _ b :: as => .mk c bs (toIRB b) :: toIRArms as

def toIRD : Option (List PStmt) → Option (List Stmt)
  | none => none
  | some b => some (toIRB b)

def toIRB : List PStmt → List Stmt
  | [] => []
  | s :: ss => toIRS s :: toIRB ss
end

theorem chkArgs_cons (cx : PCx) (t : Ty) (ts : List Ty) (r : PExpr) (rs : List PExpr) (e : Expr) (es : List Expr) :
    chkArgs cx (t :: ts) (r :: rs) (e :: es) = (chkBound cx t r e && chkArgs cx ts rs es) := by
  cases r <;> rfl

theorem chkS_let (cx : PCx) (x id : String) (ty : Ty) (m : Bool) (a : Option String) (e : PExpr)
    (n : String) (ty' : Ty) (e' : Expr) :
    chkS cx (.let_ x id ty m a e) (.let_ n ty' e') =
      (!m && x == n && tyEq ty ty' && (tyKind ty).le (cx.kind x) && chkBound cx ty e e') := by
  cases e <;> rfl

theorem chkS_var (cx : PCx) (x id : String) (ty : Ty) (m : Bool) (a : Option String) (e : PExpr)
    (n : String) (ty' : Ty) (e' : Expr) :
    chkS cx (.let_ x id ty m a e) (.var_ n ty' e') =
      (m && x == n && tyEq ty ty' && (tyKind ty).le (cx.kind x) && chkBound cx ty e e') := by
  cases e <;> rfl

mutual
theorem chkE_toIR : ∀ (cx : PCx) (k : Kind) (r : PExpr) (e : Expr), chkE cx k r e = true → toIRE r = e
  | cx, k, .var x _, e, h => by
    cases e <;> simp [chkE] at h
    simp [toIRE, h.1]
  | cx, k, .lit l _, e, h => by
    cases e <;> simp [chkE] at h
    simp [toIRE, litEq_eq' _ _ h.1]
  | cx, k, .call f _ as, e, h => by
    cases e <;> simp [chkE] at h
    obtain ⟨h1, h2⟩ := h
    subst h1
    split at h2
    · simp only [Bool.and_eq_true] at h2
      simp [toIRE, chkArgs_toIR cx _ as _ h2.2]
    · cases h2
  | cx, k, .prim op _ _ as, e, h => by
    cases e <;> simp [chkE] at h
    obtain ⟨h1, h2⟩ := h
    subst h1
    split at h2
    · split at h2
      · simp [toIRE, chkEsK_toIR cx _ as _ h2]
      · cases h2
    · cases h2
  | cx, k, .field r f _, e, h => by
    cases e <;> simp [chkE] at h
    obtain ⟨⟨-, h1⟩, h2⟩ := h
    simp [toIRE, h1, chkE_toIR cx _ r _ h2]
  | cx, k, .construct t c _ fs, e, h => by
    cases e <;> simp [chkE] at h
    obtain ⟨⟨⟨-, h1⟩, h2⟩, h3⟩ := h
    simp [toIRE, h1, h2, chkFs_toIR cx fs _ h3]
  | cx, k, .apply f _ as, e, h => by
    cases e <;> simp [chkE] at h
    obtain ⟨⟨-, h1⟩, h2⟩ := h
    simp [toIRE, chkE_toIR cx _ f _ h1, chkEsK_toIR cx _ as _ h2]
  | cx, k, .lam ps r b _, e, h => by
    cases e <;> simp [chkE] at h
    obtain ⟨⟨⟨⟨-, h1⟩, h2⟩, -⟩, h3⟩ := h
    simp [toIRE, paramsEq_eq _ _ h1, tyEq_eq' _ _ h2, chkB_toIR _ b _ h3]
  | cx, k, .coerce .., e, h => by
    cases e <;> simp [chkE] at h

theorem chkEsK_toIR : ∀ (cx : PCx) (ks : List Kind) (rs : List PExpr) (es : List Expr),
    chkEsK cx ks rs es = true → toIREs rs = es
  | _, [], [], [], _ => rfl
  | cx, k :: ks, r :: rs, e :: es, h => by
    simp only [chkEsK, Bool.and_eq_true] at h
    simp [toIREs, chkE_toIR cx k r e h.1, chkEsK_toIR cx ks rs es h.2]
  | _, [], [], _ :: _, h | _, [], _ :: _, _, h | _, _ :: _, [], _, h | _, _ :: _, _ :: _, [], h => by
    simp [chkEsK] at h

theorem chkArgs_toIR : ∀ (cx : PCx) (ts : List Ty) (rs : List PExpr) (es : List Expr),
    chkArgs cx ts rs es = true → toIREs rs = es
  | _, [], [], [], _ => rfl
  | cx, t :: ts, r :: rs, e :: es, h => by
    rw [chkArgs_cons, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have : toIRE r = e := by
      cases r
      case coerce t' sp r' =>
        simp only [chkBound, Bool.and_eq_true] at h1
        simp [toIRE, chkE_toIR cx _ r' e h1.2]
      all_goals exact chkE_toIR cx _ _ e (by simpa [chkBound] using h1)
    simp [toIREs, this, chkArgs_toIR cx ts rs es h2]
  | _, [], [], _ :: _, h | _, [], _ :: _, _, h | _, _ :: _, [], _, h | _, _ :: _, _ :: _, [], h => by
    simp [chkArgs] at h

theorem chkFs_toIR : ∀ (cx : PCx) (fs : List PField) (es : List (String × Expr)), chkFs cx fs es = true → toIRFs fs = es
  | _, [], [], _ => rfl
  | cx, .mk f r :: fs, (n, e) :: es, h => by
    simp only [chkFs, Bool.and_eq_true, beq_iff_eq] at h
    simp [toIRFs, h.1.1, chkE_toIR cx _ r e h.1.2, chkFs_toIR cx fs es h.2]
  | _, [], _ :: _, h | _, _ :: _, [], h => by simp [chkFs] at h

theorem chkAssign_toIR : ∀ (cx : PCx) (ts : List PAssign) (es : List (String × Expr)), chkAssign cx ts es = true → toIRAs ts = es
  | _, [], [], _ => rfl
  | cx, .mk x _ r :: ts, (n, e) :: es, h => by
    simp only [chkAssign, Bool.and_eq_true, beq_iff_eq] at h
    simp [toIRAs, h.1.1, chkE_toIR cx _ r e h.1.2, chkAssign_toIR cx ts es h.2]
  | _, [], _ :: _, h | _, _ :: _, [], h => by simp [chkAssign] at h

theorem chkS_toIR : ∀ (cx : PCx) (s : PStmt) (st : Stmt), chkS cx s st = true → toIRS s = st
  | cx, .let_ x id ty m a e, st, h => by
    have hb : ∀ e', chkBound cx ty e e' = true → toIRE e = e' := by
      intro e' h3
      cases e
      case coerce t' sp r' =>
        simp only [chkBound, Bool.and_eq_true] at h3
        simp [toIRE, chkE_toIR cx _ r' e' h3.2]
      all_goals exact chkE_toIR cx _ _ e' (by simpa [chkBound] using h3)
    cases st
    case let_ n ty' e' =>
      rw [chkS_let] at h
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
      obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, -⟩, h3⟩ := h
      subst h0; subst h1
      simp [toIRS, tyEq_eq' _ _ h2, hb _ h3]
    case var_ n ty' e' =>
      rw [chkS_var] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, -⟩, h3⟩ := h
      subst h0; subst h1
      simp [toIRS, tyEq_eq' _ _ h2, hb _ h3]
    all_goals simp [chkS] at h
  | cx, .declare x _ ty _, st, h => by
    cases st <;> simp [chkS] at h
    obtain ⟨h1, h2⟩ := h
    simp [toIRS, h1, tyEq_eq' _ _ h2]
  | cx, .assign ts, st, h => by
    cases st <;> simp [chkS] at h
    simp [toIRS, chkAssign_toIR cx ts _ h]
  | cx, .if_ c t e _, st, h => by
    cases st <;> simp [chkS] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    simp [toIRS, chkE_toIR cx _ c _ h1, chkB_toIR cx t _ h2, chkB_toIR cx e _ h3]
  | cx, .loop b, st, h => by
    cases st <;> simp [chkS] at h
    simp [toIRS, chkB_toIR cx b _ h]
  | cx, .continue_, st, h => by cases st <;> simp [chkS] at h <;> rfl
  | cx, .ret e, st, h => by
    cases st <;> simp [chkS] at h
    simp [toIRS, chkE_toIR cx _ e _ h]
  | cx, .unreachable _, st, h => by cases st <;> simp [chkS] at h <;> rfl
  | cx, .match_ sc ty arms d _ _, st, h => by
    cases st <;> simp [chkS] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    simp [toIRS, chkE_toIR cx _ sc _ h1, tyEq_eq' _ _ h2, chkArms_toIR cx _ arms _ h3, chkD_toIR cx d _ h4]

theorem chkArms_toIR : ∀ (cx : PCx) (sk : Kind) (rs : List PArm) (es : List Arm), chkArms cx sk rs es = true → toIRArms rs = es
  | _, _, [], [], _ => rfl
  | cx, sk, .mk c bs _ _ b :: rs, .mk c' bs' b' :: es, h => by
    simp only [chkArms, Bool.and_eq_true, beq_iff_eq] at h
    simp [toIRArms, h.1.1.1.1, h.1.1.1.2, chkB_toIR cx b b' h.1.2, chkArms_toIR cx sk rs es h.2]
  | _, _, [], _ :: _, h | _, _, _ :: _, [], h => by simp [chkArms] at h

theorem chkD_toIR : ∀ (cx : PCx) (d : Option (List PStmt)) (d' : Option (List Stmt)), chkD cx d d' = true → toIRD d = d'
  | _, none, none, _ => rfl
  | cx, some b, some b', h => by simp [toIRD, chkB_toIR cx b b' (by simpa [chkD] using h)]
  | _, none, some _, h | _, some _, none, h => by simp [chkD] at h

theorem chkB_toIR : ∀ (cx : PCx) (b : List PStmt) (sts : List Stmt), chkB cx b sts = true → toIRB b = sts
  | _, [], [], _ => rfl
  | cx, s :: ss, st :: sts, h => by
    simp only [chkB, Bool.and_eq_true] at h
    simp [toIRB, chkS_toIR cx s st h.1, chkB_toIR cx ss sts h.2]
  | _, [], _ :: _, h | _, _ :: _, [], h => by simp [chkB] at h
end

theorem chkBound_toIR {cx : PCx} {t : Ty} {r : PExpr} {e : Expr} (h : chkBound cx t r e = true) : toIRE r = e := by
  cases r
  case coerce t' sp r' =>
    simp only [chkBound, Bool.and_eq_true] at h
    simp [toIRE, chkE_toIR cx _ r' e h.2]
  all_goals exact chkE_toIR cx _ _ e (by simpa [chkBound] using h)

theorem toIREs_length : ∀ (rs : List PExpr), (toIREs rs).length = rs.length
  | [] => rfl
  | _ :: rs => by simp [toIREs, toIREs_length rs]

end Correctness.Target.Py
