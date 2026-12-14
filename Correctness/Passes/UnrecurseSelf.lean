import Correctness.Passes.UnrecurseExec
import Leanto.Unrecurse

/-!
# Unrecurse: derivations of the original function, self calls included

`ExS lay fd C` is `Ex lay` with one more rule: a call of `fd` itself has the value
`coerce fd.ret w` (as `runBodyD` returns) where `C vs w` says the body returns `w` on the
arguments `vs`. `Rec lay fd n` reads `C` as a derivation of the body with calls nested less
than `n` deep: the original function of the pass is read through it, and the proofs go by
induction on `n`.
-/

namespace Correctness.Passes.UR

open Leanto.IR Leanto.IR.Eval Correctness.Eval Correctness.Passes

/-- `Ex`, and calls of `fd`. -/
inductive ExS (lay : Layouts) (fd : FnDecl) (C : List Val → Val → Prop) : G → O → Prop
  | var {E : Env} {n : String} {v : Val} : E.lookup n = some v → v ≠ .undef →
      ExS lay fd C (.e E (.var n)) (.v v)
  | lit {E : Env} {l : Lit} : ExS lay fd C (.e E (.lit l)) (.v (litVal l))
  | prim {E : Env} {op : Prim} {as : List Expr} {xs : List Val} {x : Val} : Strict op as →
      ExS lay fd C (.l E as) (.vs xs) → PrimV lay op xs x → ((∀ y ∈ xs, DD y) → DD x) →
      ExS lay fd C (.e E (.prim op as)) (.v x)
  | and_t {E : Env} {a b : Expr} {v : Bool} : ExS lay fd C (.e E a) (.v (.bool true)) →
      ExS lay fd C (.e E b) (.v (.bool v)) → ExS lay fd C (.e E (.prim .bool_and [a, b])) (.v (.bool v))
  | and_f {E : Env} {a b : Expr} : ExS lay fd C (.e E a) (.v (.bool false)) →
      ExS lay fd C (.e E (.prim .bool_and [a, b])) (.v (.bool false))
  | or_t {E : Env} {a b : Expr} : ExS lay fd C (.e E a) (.v (.bool true)) →
      ExS lay fd C (.e E (.prim .bool_or [a, b])) (.v (.bool true))
  | or_f {E : Env} {a b : Expr} {v : Bool} : ExS lay fd C (.e E a) (.v (.bool false)) →
      ExS lay fd C (.e E b) (.v (.bool v)) → ExS lay fd C (.e E (.prim .bool_or [a, b])) (.v (.bool v))
  | field {E : Env} {e : Expr} {f : String} {v w : Val} : ExS lay fd C (.e E e) (.v v) →
      fieldOf v f = pure w → ExS lay fd C (.e E (.field e f)) (.v w)
  | construct {E : Env} {ty : Lean.Name} {c : String} {as : List (String × Expr)}
      {vs : List (String × Val)} : ExS lay fd C (.f E as) (.fs vs) →
      ExS lay fd C (.e E (.construct ty c as)) (.v (.rec_ ty c vs))
  | lnil {E : Env} : ExS lay fd C (.l E []) (.vs [])
  | lcons {E : Env} {a : Expr} {as : List Expr} {x : Val} {xs : List Val} :
      ExS lay fd C (.e E a) (.v x) → ExS lay fd C (.l E as) (.vs xs) → ExS lay fd C (.l E (a :: as)) (.vs (x :: xs))
  | fnil {E : Env} : ExS lay fd C (.f E []) (.fs [])
  | fcons {E : Env} {n : String} {a : Expr} {as : List (String × Expr)} {x : Val}
      {xs : List (String × Val)} : ExS lay fd C (.e E a) (.v x) → ExS lay fd C (.f E as) (.fs xs) →
      ExS lay fd C (.f E ((n, a) :: as)) (.fs ((n, x) :: xs))
  | let_ {E : Env} {n : String} {t : Ty} {e : Expr} {x : Val} : ExS lay fd C (.e E e) (.v x) →
      ExS lay fd C (.s E (.let_ n t e)) (.fl (.next ((n, coerce t x) :: E)))
  | var_ {E : Env} {n : String} {t : Ty} {e : Expr} {x : Val} : ExS lay fd C (.e E e) (.v x) →
      ExS lay fd C (.s E (.var_ n t e)) (.fl (.next ((n, coerce t x) :: E)))
  | declare {E : Env} {n : String} {t : Ty} :
      ExS lay fd C (.s E (.declare n t)) (.fl (.next ((n, .undef) :: E)))
  | assign {E : Env} {ts : List (String × Expr)} {vs : List (String × Val)} :
      ExS lay fd C (.f E ts) (.fs vs) → (∀ nv ∈ vs, nv.1 ∈ E.map (·.1)) →
      ExS lay fd C (.s E (.assign ts)) (.fl (.next (assignAll E vs)))
  | if_t {E : Env} {c : Expr} {t e : List Stmt} {fl : Flow} : ExS lay fd C (.e E c) (.v (.bool true)) →
      ExS lay fd C (.b E t) (.fl fl) → ExS lay fd C (.s E (.if_ c t e)) (.fl (trimFlow E fl))
  | if_f {E : Env} {c : Expr} {t e : List Stmt} {fl : Flow} : ExS lay fd C (.e E c) (.v (.bool false)) →
      ExS lay fd C (.b E e) (.fl fl) → ExS lay fd C (.s E (.if_ c t e)) (.fl (trimFlow E fl))
  | match_arm {E : Env} {sc : Expr} {ty : Ty} {arms : List Arm} {d : Option (List Stmt)} {v : Val}
      {c c' : String} {fs : List (String × Val)} {binds : List (String × String)}
      {body : List Stmt} {E' : Env} {fl : Flow} : ExS lay fd C (.e E sc) (.v v) →
      ctorOf v = pure (c, fs) → findArm arms c = some (.mk c' binds body) →
      bindArms fs binds E = some E' → ExS lay fd C (.b E' body) (.fl fl) →
      ExS lay fd C (.s E (.match_ sc ty arms d)) (.fl (trimFlow E fl))
  | match_dflt {E : Env} {sc : Expr} {ty : Ty} {arms : List Arm} {b : List Stmt} {v : Val}
      {c : String} {fs : List (String × Val)} {fl : Flow} : ExS lay fd C (.e E sc) (.v v) →
      ctorOf v = pure (c, fs) → findArm arms c = none → ExS lay fd C (.b E b) (.fl fl) →
      ExS lay fd C (.s E (.match_ sc ty arms (some b))) (.fl (trimFlow E fl))
  | loop {E : Env} {body : List Stmt} {r : Flow} : ExS lay fd C (.lp E body) (.fl r) →
      ExS lay fd C (.s E (.loop body)) (.fl r)
  | cont {E : Env} : ExS lay fd C (.s E .continue_) (.fl (.cont E))
  | ret {E : Env} {e : Expr} {x : Val} : ExS lay fd C (.e E e) (.v x) →
      ExS lay fd C (.s E (.return_ e)) (.fl (.ret x))
  | bnil {E : Env} : ExS lay fd C (.b E []) (.fl (.next E))
  | bnext {E E' : Env} {st : Stmt} {rest : List Stmt} {fl : Flow} :
      ExS lay fd C (.s E st) (.fl (.next E')) → ExS lay fd C (.b E' rest) (.fl fl) →
      ExS lay fd C (.b E (st :: rest)) (.fl fl)
  | bstop {E : Env} {st : Stmt} {rest : List Stmt} {fl : Flow} : ExS lay fd C (.s E st) (.fl fl) →
      (∀ e, fl ≠ .next e) → ExS lay fd C (.b E (st :: rest)) (.fl fl)
  | lp_ret {E : Env} {body : List Stmt} {fl : Flow} {v : Val} : ExS lay fd C (.b E body) (.fl fl) →
      trimFlow E fl = .ret v → ExS lay fd C (.lp E body) (.fl (.ret v))
  | lp_next {E e : Env} {body : List Stmt} {fl r : Flow} : ExS lay fd C (.b E body) (.fl fl) →
      (trimFlow E fl = .next e ∨ trimFlow E fl = .cont e) → ExS lay fd C (.lp e body) (.fl r) →
      ExS lay fd C (.lp E body) (.fl r)
  | call {E : Env} {g : Lean.Name} {as : List Expr} {vs : List Val} {w : Val} : g = fd.name →
      ExS lay fd C (.l E as) (.vs vs) → vs.length = fd.params.length →
      C vs w → ExS lay fd C (.e E (.call g as)) (.v (coerce fd.ret w))

/-- The body of `fd` returns `w` on `vs`, its own calls nested less than `n` deep. -/
def Rec (lay : Layouts) (fd : FnDecl) : Nat → List Val → Val → Prop
  | 0, _, _ => False
  | n + 1, vs, w => ExS lay fd (Rec lay fd n) (.b (bindParams fd.params vs) fd.body) (.fl (.ret w))


mutual
/-- Code whose only calls are calls of `f`, with no closure and no `apply`: `cleanE` with
calls of `f` allowed (and every primitive). -/
def selfE (f : Lean.Name) : Expr → Bool
  | .var _ => true
  | .lit _ => true
  | .call g as => g == f && selfEs f as
  | .prim _ as => selfEs f as
  | .field e _ => selfE f e
  | .construct _ _ as => selfFs f as
  | _ => false

def selfEs (f : Lean.Name) : List Expr → Bool
  | [] => true
  | e :: es => selfE f e && selfEs f es

def selfFs (f : Lean.Name) : List (String × Expr) → Bool
  | [] => true
  | (_, e) :: es => selfE f e && selfFs f es

def selfS (f : Lean.Name) : Stmt → Bool
  | .let_ _ _ e | .var_ _ _ e | .return_ e => selfE f e
  | .declare _ _ | .continue_ | .unreachable_ => true
  | .assign ts => selfFs f ts
  | .if_ c t e => selfE f c && selfB f t && selfB f e
  | .match_ s _ arms d => selfE f s && selfArms f arms &&
      (match d with | some b => selfB f b | none => true)
  | .loop b => selfB f b

def selfB (f : Lean.Name) : List Stmt → Bool
  | [] => true
  | s :: rest => selfS f s && selfB f rest

def selfArms (f : Lean.Name) : List Arm → Bool
  | [] => true
  | .mk _ _ b :: arms => selfB f b && selfArms f arms
end

mutual
/-- No `continue` in the block (in its `if`s, `match`es and loops). -/
def noContB : List Stmt → Bool
  | [] => true
  | s :: rest => noContS s && noContB rest

def noContS : Stmt → Bool
  | .continue_ => false
  | .if_ _ t e => noContB t && noContB e
  | .match_ _ _ arms d => noContArms arms && (match d with | some b => noContB b | none => true)
  | .loop b => noContB b
  | _ => true

def noContArms : List Arm → Bool
  | [] => true
  | .mk _ _ b :: arms => noContB b && noContArms arms
end

/-! ## Helpers (`slf_`) -/

theorem slf_arm_mem {arms : List Arm} {c c' : String} {bs : List (String × String)}
    {body : List Stmt} (h : findArm arms c = some (.mk c' bs body)) : Arm.mk c' bs body ∈ arms :=
  List.mem_of_find?_eq_some h

theorem slf_cleanArms {W : Prim → Bool} : ∀ {arms : List Arm}, cleanArms W arms = true →
    ∀ {c' bs body}, Arm.mk c' bs body ∈ arms → cleanB W body = true
  | [], _, _, _, _, hm => by simp at hm
  | .mk _ _ b :: arms, h, _, _, _, hm => by
    simp only [cleanArms, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hm with he | hm
    · cases he; exact h.1
    · exact slf_cleanArms h.2 hm

theorem slf_noContArms : ∀ {arms : List Arm}, noContArms arms = true →
    ∀ {c' bs body}, Arm.mk c' bs body ∈ arms → noContB body = true
  | [], _, _, _, _, hm => by simp at hm
  | .mk _ _ b :: arms, h, _, _, _, hm => by
    simp only [noContArms, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hm with he | hm
    · cases he; exact h.1
    · exact slf_noContArms h.2 hm

theorem slf_endsArms : ∀ {arms : List Arm}, endsArms arms = true →
    ∀ {c' bs body}, Arm.mk c' bs body ∈ arms → ends body = true
  | [], _, _, _, _, hm => by simp at hm
  | .mk _ _ b :: arms, h, _, _, _, hm => by
    simp only [endsArms, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hm with he | hm
    · cases he; exact h.1
    · exact slf_endsArms h.2 hm

theorem slf_cleanS_match {W : Prim → Bool} {sc : Expr} {ty : Ty} {arms : List Arm}
    {d : Option (List Stmt)} (h : cleanS W (.match_ sc ty arms d) = true) :
    cleanE W sc = true ∧ cleanArms W arms = true ∧ ∀ b, d = some b → cleanB W b = true := by
  cases d <;> simp_all [cleanS]

theorem slf_noContS_match {sc : Expr} {ty : Ty} {arms : List Arm} {d : Option (List Stmt)}
    (h : noContS (.match_ sc ty arms d) = true) :
    noContArms arms = true ∧ ∀ b, d = some b → noContB b = true := by
  cases d <;> simp_all [noContS]

theorem slf_endsStmt_match {sc : Expr} {ty : Ty} {arms : List Arm} {d : Option (List Stmt)}
    (h : endsStmt (.match_ sc ty arms d) = true) :
    endsArms arms = true ∧ ∀ b, d = some b → ends b = true := by
  cases d <;> simp_all [endsStmt]

/-- What `ex_of_exs_clean` proves of each goal. -/
def slf_CM (lay : Layouts) : G → O → Prop
  | .e E x, o => cleanE (fun _ => true) x = true → Ex lay (.e E x) o
  | .l E xs, o => cleanEs (fun _ => true) xs = true → Ex lay (.l E xs) o
  | .f E xs, o => cleanFs (fun _ => true) xs = true → Ex lay (.f E xs) o
  | .s E st, o => cleanS (fun _ => true) st = true → Ex lay (.s E st) o
  | .b E bl, o => cleanB (fun _ => true) bl = true → Ex lay (.b E bl) o
  | .lp E bl, o => cleanB (fun _ => true) bl = true → Ex lay (.lp E bl) o

theorem slf_clean_aux {lay : Layouts} {fd : FnDecl} {C : List Val → Val → Prop} {g : G} {o : O}
    (h : ExS lay fd C g o) : slf_CM lay g o := by
  induction h with
  | var h1 h2 => exact fun _ => .var h1 h2
  | lit => exact fun _ => .lit
  | prim hs _ hp hd ih =>
    intro hc; simp only [cleanE, Bool.and_eq_true] at hc; exact .prim hs (ih hc.2) hp hd
  | and_t _ _ i1 i2 =>
    intro hc; simp only [cleanE, cleanEs, Bool.and_eq_true] at hc
    exact .and_t (i1 hc.2.1) (i2 hc.2.2.1)
  | and_f _ i =>
    intro hc; simp only [cleanE, cleanEs, Bool.and_eq_true] at hc; exact .and_f (i hc.2.1)
  | or_t _ i =>
    intro hc; simp only [cleanE, cleanEs, Bool.and_eq_true] at hc; exact .or_t (i hc.2.1)
  | or_f _ _ i1 i2 =>
    intro hc; simp only [cleanE, cleanEs, Bool.and_eq_true] at hc
    exact .or_f (i1 hc.2.1) (i2 hc.2.2.1)
  | field _ hf i => intro hc; simp only [cleanE] at hc; exact .field (i hc) hf
  | construct _ i => intro hc; simp only [cleanE] at hc; exact .construct (i hc)
  | lnil => exact fun _ => .lnil
  | lcons _ _ i1 i2 =>
    intro hc; simp only [cleanEs, Bool.and_eq_true] at hc; exact .lcons (i1 hc.1) (i2 hc.2)
  | fnil => exact fun _ => .fnil
  | fcons _ _ i1 i2 =>
    intro hc; simp only [cleanFs, Bool.and_eq_true] at hc; exact .fcons (i1 hc.1) (i2 hc.2)
  | let_ _ i => intro hc; simp only [cleanS] at hc; exact .let_ (i hc)
  | var_ _ i => intro hc; simp only [cleanS] at hc; exact .var_ (i hc)
  | declare => exact fun _ => .declare
  | assign _ hm i => intro hc; simp only [cleanS] at hc; exact .assign (i hc) hm
  | if_t _ _ i1 i2 =>
    intro hc; simp only [cleanS, Bool.and_eq_true] at hc; exact .if_t (i1 hc.1.1) (i2 hc.1.2)
  | if_f _ _ i1 i2 =>
    intro hc; simp only [cleanS, Bool.and_eq_true] at hc; exact .if_f (i1 hc.1.1) (i2 hc.2)
  | match_arm _ h2 h3 h4 _ i1 i2 =>
    intro hc; have hc := slf_cleanS_match hc
    exact .match_arm (i1 hc.1) h2 h3 h4 (i2 (slf_cleanArms hc.2.1 (slf_arm_mem h3)))
  | match_dflt _ h2 h3 _ i1 i2 =>
    intro hc; have hc := slf_cleanS_match hc
    exact .match_dflt (i1 hc.1) h2 h3 (i2 (hc.2.2 _ rfl))
  | loop _ i => intro hc; simp only [cleanS] at hc; exact .loop (i hc)
  | cont => exact fun _ => .cont
  | ret _ i => intro hc; simp only [cleanS] at hc; exact .ret (i hc)
  | bnil => exact fun _ => .bnil
  | bnext _ _ i1 i2 =>
    intro hc; simp only [cleanB, Bool.and_eq_true] at hc; exact .bnext (i1 hc.1) (i2 hc.2)
  | bstop _ hn i => intro hc; simp only [cleanB, Bool.and_eq_true] at hc; exact .bstop (i hc.1) hn
  | lp_ret _ ht i => intro hc; exact .lp_ret (i hc) ht
  | lp_next _ ho _ i1 i2 => intro hc; exact .lp_next (i1 hc) ho (i2 hc)
  | call => intro hc; simp [cleanE] at hc

/-- What `ends_ret` proves of each goal. -/
def slf_EM : G → O → Prop
  | .s _ st, .fl fl => noContS st = true →
      (∀ e, fl ≠ .cont e) ∧ (endsStmt st = true → ∃ v, fl = .ret v)
  | .b _ bl, .fl fl => noContB bl = true →
      (∀ e, fl ≠ .cont e) ∧ (ends bl = true → ∃ v, fl = .ret v)
  | .lp _ _, .fl fl => ∃ v, fl = .ret v
  | _, _ => True

theorem slf_trim_ret {E : Env} {fl : Flow} (h1 : ∀ e, fl ≠ .cont e)
    (h2 : ∃ v, fl = .ret v) : (∀ e, trimFlow E fl ≠ .cont e) ∧ ∃ v, trimFlow E fl = .ret v := by
  obtain ⟨v, rfl⟩ := h2; exact ⟨by simp [trimFlow], v, rfl⟩

theorem slf_trim_ncont {E : Env} {fl : Flow} (h1 : ∀ e, fl ≠ .cont e) :
    ∀ e, trimFlow E fl ≠ .cont e := by
  cases fl <;> simp_all [trimFlow]

theorem slf_ends_aux {lay : Layouts} {fd : FnDecl} {C : List Val → Val → Prop} {g : G} {o : O}
    (h : ExS lay fd C g o) : slf_EM g o := by
  induction h with
  | let_ | var_ | declare | assign => intro _; exact ⟨by simp, by simp [endsStmt]⟩
  | ret => intro _; exact ⟨by simp, fun _ => ⟨_, rfl⟩⟩
  | cont => intro hc; simp [noContS] at hc
  | if_t _ _ _ i => 
    intro hc; simp only [noContS, endsStmt, Bool.and_eq_true] at hc ⊢
    exact ⟨slf_trim_ncont (i hc.1).1, fun he => (slf_trim_ret (i hc.1).1 ((i hc.1).2 he.1)).2⟩
  | if_f _ _ _ i => 
    intro hc; simp only [noContS, endsStmt, Bool.and_eq_true] at hc ⊢
    exact ⟨slf_trim_ncont (i hc.2).1, fun he => (slf_trim_ret (i hc.2).1 ((i hc.2).2 he.2)).2⟩
  | match_arm _ _ h3 _ _ _ i =>
    intro hc; have hc := slf_noContS_match hc
    have hb := i (slf_noContArms hc.1 (slf_arm_mem h3))
    exact ⟨slf_trim_ncont hb.1, fun he =>
      (slf_trim_ret hb.1 (hb.2 (slf_endsArms (slf_endsStmt_match he).1 (slf_arm_mem h3)))).2⟩
  | match_dflt _ _ _ _ _ i =>
    intro hc; have hc := slf_noContS_match hc
    have hb := i (hc.2 _ rfl)
    exact ⟨slf_trim_ncont hb.1, fun he =>
      (slf_trim_ret hb.1 (hb.2 ((slf_endsStmt_match he).2 _ rfl))).2⟩
  | loop _ i =>
    intro _; obtain ⟨v, rfl⟩ := i; exact ⟨by simp, fun _ => ⟨v, rfl⟩⟩
  | bnil => intro _; exact ⟨by simp, by simp [ends]⟩
  | @bnext E E' st rest fl _ _ i1 i2 =>
    intro hc; simp only [noContB, Bool.and_eq_true] at hc
    refine ⟨(i2 hc.2).1, fun he => ?_⟩
    cases rest with
    | nil => simp only [ends] at he; obtain ⟨v, hv⟩ := (i1 hc.1).2 he; cases hv
    | cons s2 r => exact (i2 hc.2).2 (by simpa [ends] using he)
  | @bstop E st rest fl _ hn i =>
    intro hc; simp only [noContB, Bool.and_eq_true] at hc
    refine ⟨(i hc.1).1, fun he => ?_⟩
    cases rest with
    | nil => exact (i hc.1).2 (by simpa [ends] using he)
    | cons s2 r =>
      cases fl with
      | ret v => exact ⟨v, rfl⟩
      | next e => exact absurd rfl (hn e)
      | cont e => exact absurd rfl ((i hc.1).1 e)
  | lp_ret _ ht _ => exact ⟨_, rfl⟩
  | lp_next _ _ _ _ i2 => exact i2
  | _ => trivial

/-! ### Counting self calls -/

theorem slf_es_shift (f : Lean.Name) : ∀ (as : List Expr) (n : Nat),
    selfCallsExprs f as n = (selfCallsExprs f as 0).map (n + ·)
  | [], n => by simp [selfCallsExprs]
  | a :: as, n => by
    simp only [selfCallsExprs]
    cases selfCallsExpr f a with
    | none => rfl
    | some k =>
      simp only
      rw [slf_es_shift f as (n + k), slf_es_shift f as (0 + k), Option.map_map]
      congr 1; funext x; simp [Function.comp, Nat.add_assoc]

theorem slf_fs_shift (f : Lean.Name) : ∀ (as : List (String × Expr)) (n : Nat),
    selfCallsFields f as n = (selfCallsFields f as 0).map (n + ·)
  | [], n => by simp [selfCallsFields]
  | (_, a) :: as, n => by
    simp only [selfCallsFields]
    cases selfCallsExpr f a with
    | none => rfl
    | some k =>
      simp only
      rw [slf_fs_shift f as (n + k), slf_fs_shift f as (0 + k), Option.map_map]
      congr 1; funext x; simp [Function.comp, Nat.add_assoc]

theorem slf_es_cons {f : Lean.Name} {a : Expr} {as : List Expr} {m : Nat} :
    selfCallsExprs f (a :: as) 0 = some m ↔
      ∃ k j, selfCallsExpr f a = some k ∧ selfCallsExprs f as 0 = some j ∧ m = k + j := by
  simp only [selfCallsExprs]
  cases selfCallsExpr f a with
  | none => simp
  | some k =>
    simp only [Option.some.injEq, exists_and_left, exists_eq_left']
    rw [slf_es_shift f as (0 + k)]
    cases selfCallsExprs f as 0 <;> simp [eq_comm]

theorem slf_fs_cons {f : Lean.Name} {n : String} {a : Expr} {as : List (String × Expr)} {m : Nat} :
    selfCallsFields f ((n, a) :: as) 0 = some m ↔
      ∃ k j, selfCallsExpr f a = some k ∧ selfCallsFields f as 0 = some j ∧ m = k + j := by
  simp only [selfCallsFields]
  cases selfCallsExpr f a with
  | none => simp
  | some k =>
    simp only [Option.some.injEq, exists_and_left, exists_eq_left']
    rw [slf_fs_shift f as (0 + k)]
    cases selfCallsFields f as 0 <;> simp [eq_comm]

theorem slf_prim_cnt {f : Lean.Name} {op : Prim} {as : List Expr} {m : Nat}
    (h : selfCallsExpr f (.prim op as) = some m) : selfCallsExprs f as 0 = some m := by
  simp only [selfCallsExpr] at h
  split at h
  · cases h
  · exact h

theorem slf_call_cnt {f g : Lean.Name} {as : List Expr} {m : Nat}
    (h : selfCallsExpr f (.call g as) = some m) :
    ∃ n, selfCallsExprs f as 0 = some n ∧ m = if g = f then n + 1 else n := by
  simp only [selfCallsExpr] at h
  cases h' : selfCallsExprs f as 0 with
  | none => simp [h'] at h
  | some n => simp [h'] at h; exact ⟨n, rfl, h.symm⟩

/-- A lazy `&&` / `||` with a count has no self call. -/
theorem slf_lazy {f : Lean.Name} {op : Prim} {a b : Expr} {m : Nat}
    (hop : op = .bool_and ∨ op = .bool_or) (h : selfCallsExpr f (.prim op [a, b]) = some m) :
    m = 0 := by
  have hc := slf_prim_cnt h
  simp only [selfCallsExpr] at h
  split at h
  · cases h
  · rename_i hn
    have hl : anyLazyCall f [a, b] = false := by
      rcases hop with rfl | rfl <;> simp only [Bool.and_eq_true, Bool.or_eq_true, not_and, Bool.not_eq_true] at hn <;>
        exact hn (by first | exact Or.inl rfl | exact Or.inr rfl)
    simp only [anyLazyCall, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hl
    obtain ⟨k, j, hk, hj, rfl⟩ := slf_es_cons.1 hc
    obtain ⟨k', j', hk', hj', rfl⟩ := slf_es_cons.1 hj
    simp [selfCallsExprs] at hj'
    rw [hl.1] at hk; rw [hl.2.1] at hk'
    cases hk; cases hk'; omega

/-! ### Holes of expressions with no self call -/

mutual
theorem slf_zero (f : Lean.Name) (rv : String) : ∀ (e : Expr), selfE f e = true →
    selfCallsExpr f e = some 0 → holeSelf f rv e = (e, none)
  | .var _, _, _ => by simp [holeSelf]
  | .lit _, _, _ => by simp [holeSelf]
  | .call g as, h1, h2 => by
    simp only [selfE, Bool.and_eq_true, beq_iff_eq] at h1
    obtain ⟨n, _, hn⟩ := slf_call_cnt h2
    simp [h1.1] at hn
  | .prim op as, h1, h2 => by
    simp only [selfE] at h1
    simp [holeSelf, slf_zeros f rv as h1 (slf_prim_cnt h2)]
  | .apply _ _, h1, _ => by simp [selfE] at h1
  | .field e x, h1, h2 => by
    simp only [selfE] at h1
    simp only [selfCallsExpr] at h2
    simp [holeSelf, slf_zero f rv e h1 h2]
  | .construct t c as, h1, h2 => by
    simp only [selfE] at h1
    simp only [selfCallsExpr] at h2
    simp [holeSelf, slf_zerof f rv as h1 h2]
  | .lambda _ _ _, h1, _ => by simp [selfE] at h1

theorem slf_zeros (f : Lean.Name) (rv : String) : ∀ (as : List Expr), selfEs f as = true →
    selfCallsExprs f as 0 = some 0 → holesOf f rv as = (as, none)
  | [], _, _ => by simp [holesOf]
  | a :: as, h1, h2 => by
    simp only [selfEs, Bool.and_eq_true] at h1
    obtain ⟨k, j, hk, hj, hkj⟩ := slf_es_cons.1 h2
    have hk0 : k = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hk0 hj0
    simp [holesOf, slf_zero f rv a h1.1 hk, slf_zeros f rv as h1.2 hj]

theorem slf_zerof (f : Lean.Name) (rv : String) : ∀ (as : List (String × Expr)), selfFs f as = true →
    selfCallsFields f as 0 = some 0 → holeFields f rv as = (as, none)
  | [], _, _ => by simp [holeFields]
  | (n, a) :: as, h1, h2 => by
    simp only [selfFs, Bool.and_eq_true] at h1
    obtain ⟨k, j, hk, hj, hkj⟩ := slf_fs_cons.1 h2
    have hk0 : k = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hk0 hj0
    simp [holeFields, slf_zero f rv a h1.1 hk, slf_zerof f rv as h1.2 hj]
end

theorem slf_holesOf_len (f : Lean.Name) (rv : String) : ∀ (as : List Expr),
    (holesOf f rv as).1.length = as.length
  | [] => by simp [holesOf]
  | a :: as => by
    simp only [holesOf]
    rcases holeSelf f rv a with ⟨a', _ | args⟩
    · simp [slf_holesOf_len f rv as]
    · simp

/-! ### Derivations of expressions with no self call, and a name they do not read -/

theorem slf_two {f : Lean.Name} {a b : Expr} (h : selfCallsExprs f [a, b] 0 = some 0) :
    selfCallsExpr f a = some 0 ∧ selfCallsExpr f b = some 0 := by
  obtain ⟨k, j, hk, hj, hkj⟩ := slf_es_cons.1 h
  obtain ⟨k', j', hk', hj', hkj'⟩ := slf_es_cons.1 hj
  have : k = 0 := by omega
  have : k' = 0 := by omega
  subst_vars; exact ⟨hk, hk'⟩

/-- What `slf_zero_ex` proves of each goal. -/
def slf_ZM (lay : Layouts) (f : Lean.Name) : G → O → Prop
  | .e E x, o => selfE f x = true → selfCallsExpr f x = some 0 → Ex lay (.e E x) o
  | .l E xs, o => selfEs f xs = true → selfCallsExprs f xs 0 = some 0 → Ex lay (.l E xs) o
  | .f E xs, o => selfFs f xs = true → selfCallsFields f xs 0 = some 0 → Ex lay (.f E xs) o
  | _, _ => True

/-- A derivation of code with no self call is an `Ex` one. -/
theorem slf_zero_ex {lay : Layouts} {fd : FnDecl} {C : List Val → Val → Prop} {g : G} {o : O}
    (h : ExS lay fd C g o) : slf_ZM lay fd.name g o := by
  induction h with
  | var h1 h2 => exact fun _ _ => .var h1 h2
  | lit => exact fun _ _ => .lit
  | prim hs _ hp hd ih =>
    intro h1 h2; simp only [selfE] at h1; exact .prim hs (ih h1 (slf_prim_cnt h2)) hp hd
  | and_t _ _ i1 i2 =>
    intro h1 h2; simp only [selfE, selfEs, Bool.and_eq_true] at h1
    have hc := slf_two (slf_prim_cnt h2); exact .and_t (i1 h1.1 hc.1) (i2 h1.2.1 hc.2)
  | and_f _ i =>
    intro h1 h2; simp only [selfE, selfEs, Bool.and_eq_true] at h1
    have hc := slf_two (slf_prim_cnt h2); exact .and_f (i h1.1 hc.1)
  | or_t _ i =>
    intro h1 h2; simp only [selfE, selfEs, Bool.and_eq_true] at h1
    have hc := slf_two (slf_prim_cnt h2); exact .or_t (i h1.1 hc.1)
  | or_f _ _ i1 i2 =>
    intro h1 h2; simp only [selfE, selfEs, Bool.and_eq_true] at h1
    have hc := slf_two (slf_prim_cnt h2); exact .or_f (i1 h1.1 hc.1) (i2 h1.2.1 hc.2)
  | field _ hf i =>
    intro h1 h2; simp only [selfE] at h1; simp only [selfCallsExpr] at h2; exact .field (i h1 h2) hf
  | construct _ i =>
    intro h1 h2; simp only [selfE] at h1; simp only [selfCallsExpr] at h2; exact .construct (i h1 h2)
  | lnil => exact fun _ _ => .lnil
  | lcons _ _ i1 i2 =>
    intro h1 h2; simp only [selfEs, Bool.and_eq_true] at h1
    obtain ⟨k, j, hk, hj, hkj⟩ := slf_es_cons.1 h2
    have : k = 0 := by omega
    have : j = 0 := by omega
    subst_vars; exact .lcons (i1 h1.1 hk) (i2 h1.2 hj)
  | fnil => exact fun _ _ => .fnil
  | fcons _ _ i1 i2 =>
    intro h1 h2; simp only [selfFs, Bool.and_eq_true] at h1
    obtain ⟨k, j, hk, hj, hkj⟩ := slf_fs_cons.1 h2
    have : k = 0 := by omega
    have : j = 0 := by omega
    subst_vars; exact .fcons (i1 h1.1 hk) (i2 h1.2 hj)
  | call hg =>
    intro _ h2; obtain ⟨n, _, hn⟩ := slf_call_cnt h2; simp [hg] at hn
  | _ => trivial

/-- What `slf_weak` proves of each goal. -/
def slf_WM (lay : Layouts) (rv : String) (u : Val) : G → O → Prop
  | .e E x, o => rv ∉ refsE x → Ex lay (.e ((rv, u) :: E) x) o
  | .l E xs, o => rv ∉ refsEs xs → Ex lay (.l ((rv, u) :: E) xs) o
  | .f E xs, o => rv ∉ refsFs xs → Ex lay (.f ((rv, u) :: E) xs) o
  | _, _ => True

/-- An expression evaluates the same with a binding of a name it does not read in front. -/
theorem slf_weak {lay : Layouts} (rv : String) (u : Val) {g : G} {o : O} (h : Ex lay g o) :
    slf_WM lay rv u g o := by
  induction h with
  | @var E n v h1 h2 =>
    intro hr; simp only [refsE, List.mem_singleton] at hr
    exact .var (by rw [lookup_ne n rv (Ne.symm hr)]; exact h1) h2
  | lit => exact fun _ => .lit
  | prim hs _ hp hd ih => intro hr; simp only [refsE] at hr; exact .prim hs (ih hr) hp hd
  | and_t _ _ i1 i2 =>
    intro hr; simp only [refsE, refsEs, List.mem_append, not_or] at hr
    exact .and_t (i1 hr.1) (i2 hr.2.1)
  | and_f _ i =>
    intro hr; simp only [refsE, refsEs, List.mem_append, not_or] at hr; exact .and_f (i hr.1)
  | or_t _ i =>
    intro hr; simp only [refsE, refsEs, List.mem_append, not_or] at hr; exact .or_t (i hr.1)
  | or_f _ _ i1 i2 =>
    intro hr; simp only [refsE, refsEs, List.mem_append, not_or] at hr
    exact .or_f (i1 hr.1) (i2 hr.2.1)
  | field _ hf i => intro hr; simp only [refsE] at hr; exact .field (i hr) hf
  | construct _ i => intro hr; simp only [refsE] at hr; exact .construct (i hr)
  | lnil => exact fun _ => .lnil
  | lcons _ _ i1 i2 =>
    intro hr; simp only [refsEs, List.mem_append, not_or] at hr; exact .lcons (i1 hr.1) (i2 hr.2)
  | fnil => exact fun _ => .fnil
  | fcons _ _ i1 i2 =>
    intro hr; simp only [refsFs, List.mem_append, not_or] at hr; exact .fcons (i1 hr.1) (i2 hr.2)
  | _ => trivial

/-! ### The hole of an expression with one self call -/

/-- The self call's arguments evaluate to `vs`, the call (`C`) gives `w`, and `P` holds of
every defined value equal to `coerce fd.ret w`. -/
def slf_HC (lay : Layouts) (fd : FnDecl) (C : List Val → Val → Prop) (E : Env)
    (args : List Expr) (P : Val → Prop) : Prop :=
  ∃ vs w, Ex lay (.l E args) (.vs vs) ∧ vs.length = fd.params.length ∧ C vs w ∧
    ∀ u, u = coerce fd.ret w → u ≠ .undef → P u

/-- What `slf_hole` proves of each goal. -/
def slf_HM (lay : Layouts) (fd : FnDecl) (C : List Val → Val → Prop) (rv : String) :
    G → O → Prop
  | .e E x, o => selfE fd.name x = true → selfCallsExpr fd.name x = some 1 → rv ∉ refsE x →
      ∃ x' args, holeSelf fd.name rv x = (x', some args) ∧
        slf_HC lay fd C E args (fun u => Ex lay (.e ((rv, u) :: E) x') o)
  | .l E xs, o => selfEs fd.name xs = true → selfCallsExprs fd.name xs 0 = some 1 →
      rv ∉ refsEs xs → ∃ xs' args, holesOf fd.name rv xs = (xs', some args) ∧
        slf_HC lay fd C E args (fun u => Ex lay (.l ((rv, u) :: E) xs') o)
  | .f E xs, o => selfFs fd.name xs = true → selfCallsFields fd.name xs 0 = some 1 →
      rv ∉ refsFs xs → ∃ xs' args, holeFields fd.name rv xs = (xs', some args) ∧
        slf_HC lay fd C E args (fun u => Ex lay (.f ((rv, u) :: E) xs') o)
  | _, _ => True

theorem slf_hole {lay : Layouts} {fd : FnDecl} {C : List Val → Val → Prop} (rv : String)
    {g : G} {o : O} (h : ExS lay fd C g o) : slf_HM lay fd C rv g o := by
  induction h with
  | var => intro _ h2; simp [selfCallsExpr] at h2
  | lit => intro _ h2; simp [selfCallsExpr] at h2
  | @prim E op as xs x hs _ hp hd ih =>
    intro h1 h2 h3; simp only [selfE] at h1; simp only [refsE] at h3
    obtain ⟨xs', args, hh, vs, w, ha, hlen, hC, hk⟩ := ih h1 (slf_prim_cnt h2) h3
    refine ⟨.prim op xs', args, by simp [holeSelf, hh], vs, w, ha, hlen, hC,
      fun u hu hne => .prim ?_ (hk u hu hne) hp hd⟩
    have hl := slf_holesOf_len fd.name rv as
    rw [hh] at hl
    unfold Strict at hs ⊢; rwa [hl]
  | and_t => intro _ h2; exact absurd (slf_lazy (.inl rfl) h2) (by omega)
  | and_f => intro _ h2; exact absurd (slf_lazy (.inl rfl) h2) (by omega)
  | or_t => intro _ h2; exact absurd (slf_lazy (.inr rfl) h2) (by omega)
  | or_f => intro _ h2; exact absurd (slf_lazy (.inr rfl) h2) (by omega)
  | @field E e f v w' _ hf ih =>
    intro h1 h2 h3; simp only [selfE] at h1; simp only [selfCallsExpr] at h2
    simp only [refsE] at h3
    obtain ⟨x', args, hh, vs, w, ha, hlen, hC, hk⟩ := ih h1 h2 h3
    exact ⟨.field x' f, args, by simp [holeSelf, hh], vs, w, ha, hlen, hC,
      fun u hu hne => .field (hk u hu hne) hf⟩
  | @construct E ty c as vs' _ ih =>
    intro h1 h2 h3; simp only [selfE] at h1; simp only [selfCallsExpr] at h2
    simp only [refsE] at h3
    obtain ⟨x', args, hh, vs, w, ha, hlen, hC, hk⟩ := ih h1 h2 h3
    exact ⟨.construct ty c x', args, by simp [holeSelf, hh], vs, w, ha, hlen, hC,
      fun u hu hne => .construct (hk u hu hne)⟩
  | lnil => intro _ h2; simp [selfCallsExprs] at h2
  | @lcons E a as x xs ha hl ia il =>
    intro h1 h2 h3; simp only [selfEs, Bool.and_eq_true] at h1
    simp only [refsEs, List.mem_append, not_or] at h3
    obtain ⟨k, j, hk, hj, hkj⟩ := slf_es_cons.1 h2
    rcases (by omega : (k = 0 ∧ j = 1) ∨ (k = 1 ∧ j = 0)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨xs', args, hh, vs, w, hA, hlen, hC, hP⟩ := il h1.2 hj h3.2
      refine ⟨a :: xs', args, by simp [holesOf, slf_zero fd.name rv a h1.1 hk, hh],
        vs, w, hA, hlen, hC, fun u hu hne => .lcons ?_ (hP u hu hne)⟩
      exact slf_weak rv u ((slf_zero_ex ha) h1.1 hk) h3.1
    · obtain ⟨a', args, hh, vs, w, hA, hlen, hC, hP⟩ := ia h1.1 hk h3.1
      refine ⟨a' :: as, args, by simp [holesOf, hh],
        vs, w, hA, hlen, hC, fun u hu hne => .lcons (hP u hu hne) ?_⟩
      exact slf_weak rv u ((slf_zero_ex hl) h1.2 hj) h3.2
  | fnil => intro _ h2; simp [selfCallsFields] at h2
  | @fcons E n a as x xs ha hl ia il =>
    intro h1 h2 h3; simp only [selfFs, Bool.and_eq_true] at h1
    simp only [refsFs, List.mem_append, not_or] at h3
    obtain ⟨k, j, hk, hj, hkj⟩ := slf_fs_cons.1 h2
    rcases (by omega : (k = 0 ∧ j = 1) ∨ (k = 1 ∧ j = 0)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨xs', args, hh, vs, w, hA, hlen, hC, hP⟩ := il h1.2 hj h3.2
      refine ⟨(n, a) :: xs', args, by simp [holeFields, slf_zero fd.name rv a h1.1 hk, hh],
        vs, w, hA, hlen, hC, fun u hu hne => .fcons ?_ (hP u hu hne)⟩
      exact slf_weak rv u ((slf_zero_ex ha) h1.1 hk) h3.1
    · obtain ⟨a', args, hh, vs, w, hA, hlen, hC, hP⟩ := ia h1.1 hk h3.1
      refine ⟨(n, a') :: as, args, by simp [holeFields, hh],
        vs, w, hA, hlen, hC, fun u hu hne => .fcons (hP u hu hne) ?_⟩
      exact slf_weak rv u ((slf_zero_ex hl) h1.2 hj) h3.2
  | @call E g as vs w hg hl hlen hC _ =>
    intro h1 h2 _
    simp only [selfE, Bool.and_eq_true] at h1
    obtain ⟨n, hn, hn1⟩ := slf_call_cnt h2
    simp only [hg, ite_true] at hn1
    have : n = 0 := by omega
    subst this
    refine ⟨.var rv, as, by simp [holeSelf, hg], vs, w, (slf_zero_ex hl) h1.2 hn, hlen, hC,
      fun u hu hne => ?_⟩
    subst hu
    exact .var (lookup_eq rv _ E) hne
  | _ => trivial

theorem exs_of_ex {lay : Layouts} {fd : FnDecl} {C : List Val → Val → Prop} {g : G} {o : O} (h : Ex lay g o) :
    ExS lay fd C g o := by
  induction h with
  | var h1 h2 => exact .var h1 h2
  | lit => exact .lit
  | prim hs _ hp hd ih => exact .prim hs ih hp hd
  | and_t _ _ i1 i2 => exact .and_t i1 i2
  | and_f _ i => exact .and_f i
  | or_t _ i => exact .or_t i
  | or_f _ _ i1 i2 => exact .or_f i1 i2
  | field _ hf i => exact .field i hf
  | construct _ i => exact .construct i
  | lnil => exact .lnil
  | lcons _ _ i1 i2 => exact .lcons i1 i2
  | fnil => exact .fnil
  | fcons _ _ i1 i2 => exact .fcons i1 i2
  | let_ _ i => exact .let_ i
  | var_ _ i => exact .var_ i
  | declare => exact .declare
  | assign _ hm i => exact .assign i hm
  | if_t _ _ i1 i2 => exact .if_t i1 i2
  | if_f _ _ i1 i2 => exact .if_f i1 i2
  | match_arm _ h2 h3 h4 _ i1 i2 => exact .match_arm i1 h2 h3 h4 i2
  | match_dflt _ h2 h3 _ i1 i2 => exact .match_dflt i1 h2 h3 i2
  | loop _ i => exact .loop i
  | cont => exact .cont
  | ret _ i => exact .ret i
  | bnil => exact .bnil
  | bnext _ _ i1 i2 => exact .bnext i1 i2
  | bstop _ hn i => exact .bstop i hn
  | lp_ret _ ht i => exact .lp_ret i ht
  | lp_next _ ho _ i1 i2 => exact .lp_next i1 ho i2

/-- A derivation of call-free code uses no call rule. -/
theorem ex_of_exs_clean {lay : Layouts} {fd : FnDecl} {C : List Val → Val → Prop} :
    (∀ E x v, ExS lay fd C (.e E x) (.v v) → cleanE (fun _ => true) x = true → Ex lay (.e E x) (.v v)) ∧
    (∀ E bl fl, ExS lay fd C (.b E bl) (.fl fl) → cleanB (fun _ => true) bl = true →
      Ex lay (.b E bl) (.fl fl)) := by
  exact ⟨fun E x v h hc => slf_clean_aux h hc, fun E bl fl h hc => slf_clean_aux h hc⟩

/-- A block that `ends` (and has no `continue`) never falls through: its flow is a return. -/
theorem ends_ret {lay : Layouts} {fd : FnDecl} {C : List Val → Val → Prop} :
    ∀ E bl fl, ExS lay fd C (.b E bl) (.fl fl) → ends bl = true → noContB bl = true → ∃ v, fl = .ret v := by
  intro E bl fl h he hn
  exact ((slf_ends_aux h) hn).2 he

/-- The self call of an expression with one: its arguments, the callee's run, and the
expression with the call replaced by `rv` holding the call's value. -/
theorem hole_expr {lay : Layouts} {fd : FnDecl} {C : List Val → Val → Prop} (rv : String) :
    ∀ E e v, ExS lay fd C (.e E e) (.v v) → selfE fd.name e = true →
      selfCallsExpr fd.name e = some 1 → ∀ e' args, holeSelf fd.name rv e = (e', some args) →
      rv ∉ keys E → rv ∉ refsE e →
      ∃ vs w, Ex lay (.l E args) (.vs vs) ∧ vs.length = fd.params.length ∧
        C vs w ∧
        ∀ u, u = coerce fd.ret w → u ≠ .undef → Ex lay (.e ((rv, u) :: E) e') (.v v) := by
  intro E e v h h1 h2 e' args hh _ hr
  obtain ⟨x', args', hh', vs, w, hA, hlen, hC, hP⟩ := slf_hole rv h h1 h2 hr
  rw [hh] at hh'
  cases hh'
  exact ⟨vs, w, hA, hlen, hC, hP⟩

end Correctness.Passes.UR
