import Correctness.Target.Go.Sem
import Correctness.Target.Rust.Check

/-!
# The Go tree checker is sound against the IR evaluator

`chkFn gf d = true` (Leanto/Backend/GoCheck.lean) means the tree `gf` and the
IR declaration `d` are the same program up to Go's spelling. This file proves
what that buys: run from the same state and at the same depth, the Go
evaluator (`Sem.lean`) and the IR evaluator do exactly the same thing, value,
faults, fuel and heap included. The plumbing lemmas (`Rust.bind_congr`, `FA`,
`mapM_congr`, ...) are the Rust proof's.
-/

namespace Correctness.Target.Go

open Leanto.IR Leanto.IR.Eval Leanto.Backend.Go Leanto.Backend.Go.Ast
open Leanto.Backend.Rust.Ast (tyEq tysEq litEq paramsEq)
open Correctness.Target.Rust (FA tryCatch_congr mapM_congr tyEq_eq litEq_eq find_rel evalExprD_prim_gen ictor execStmtD_match params_eq paramsEq_eq)
open Lean (Name)

/-! ## The relations the check stands for -/

theorem chkEs_FA : ∀ (rs : List GExpr) (es : List Expr), chkEs rs es = true →
    FA (fun r e => chkE r e = true) rs es
  | [], [], _ => .nil
  | r :: rs, e :: es, h => by
    simp only [chkEs, Bool.and_eq_true] at h
    exact .cons h.1 (chkEs_FA rs es h.2)
  | [], _ :: _, h | _ :: _, [], h => by simp [chkEs] at h

theorem chkFs_FA : ∀ (fs : List GField) (es : List (String × Expr)), chkFs fs es = true →
    FA (fun (t : GField) (u : String × Expr) => (match t with | .mk f r => f = u.1 ∧ chkE r u.2 = true)) fs es
  | [], [], _ => .nil
  | .mk f r :: fs, (n, e) :: es, h => by
    simp only [chkFs, Bool.and_eq_true] at h
    exact .cons ⟨by simpa using h.1.1, h.1.2⟩ (chkFs_FA fs es h.2)
  | [], _ :: _, h | _ :: _, [], h => by simp [chkFs] at h

theorem chkAssign_FA : ∀ (ts : List GAssign) (us : List (String × Expr)), chkAssign ts us = true →
    FA (fun (t : GAssign) (u : String × Expr) => t.x = u.1 ∧ chkE t.e u.2 = true) ts us
  | [], [], _ => .nil
  | .mk x i r :: ts, (n, e) :: us, h => by
    simp only [chkAssign, Bool.and_eq_true] at h
    exact .cons ⟨by simpa [GAssign.x] using h.1.1, by simpa [GAssign.e] using h.1.2⟩ (chkAssign_FA ts us h.2)
  | [], _ :: _, h | _ :: _, [], h => by simp [chkAssign] at h

theorem chkArms_FA : ∀ (rs : List GArm) (es : List Arm), chkArms rs es = true →
    FA (fun (a : GArm) (b : Arm) => match a, b with
      | .mk c bs _ _ body, .mk c' bs' body' => c = c' ∧ bs = bs' ∧ chkB body body' = true) rs es
  | [], [], _ => .nil
  | .mk c bs pat pre b :: rs, .mk c' bs' b' :: es, h => by
    simp only [chkArms, Bool.and_eq_true, beq_iff_eq] at h
    exact .cons ⟨h.1.1.1, h.1.1.2, h.1.2⟩ (chkArms_FA rs es h.2)
  | [], _ :: _, h | _ :: _, [], h => by simp [chkArms] at h

/-! ## Primitives other than the lazy `&&` and `||` -/

theorem evalGE_prim_gen (gp : GP) (d : Nat) (env : Env) (op : Prim) (form) (args : List GExpr)
    (h1 : ∀ a b, ¬ (op = .bool_and ∧ args = [a, b]))
    (h2 : ∀ a b, ¬ (op = .bool_or ∧ args = [a, b])) :
    evalGE gp (d+1) env (.prim op form args) = (do
      let vs ← args.mapM (evalGE gp d env)
      evalPrim (applyValD d) op vs) := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩
  · (rw [evalGE]; all_goals (try (intro _ _ _ hb; simp at hb)))
  · (rw [evalGE]; all_goals (try (intro _ _ _ hb; simp at hb)))
  · cases op <;> first | (rw [evalGE]; all_goals (try (intro _ _ ha _; cases ha)); done) | exact absurd ⟨rfl, rfl⟩ (h1 a b) | exact absurd ⟨rfl, rfl⟩ (h2 a b)
  · (rw [evalGE]; all_goals (try (intro _ _ _ hb; simp at hb)))

/-- The functions that have a tree are the program's, checked. -/
def Valid (gp : GP) (p : Program) : Prop :=
  ∀ f gf, gp f = some gf →
    ∃ dec, p.fns[f]? = some dec ∧ chkFn gf dec = true

/-! ## The induction on the depth index -/

def Sound (gp : GP) (p : Program) (d : Nat) : Prop :=
  (∀ env r e, chkE r e = true → (evalGE gp d env r).run p = (evalExprD d env e).run p) ∧
  (∀ env s st, chkS s st = true → (execStmtG gp d env s).run p = (execStmtD d env st).run p) ∧
  (∀ env b sts, chkB b sts = true → (execBlockG gp d env b).run p = (execBlockD d env sts).run p) ∧
  (∀ outer inner b sts, chkB b sts = true →
    (scopedBlockG gp d outer inner b).run p = (scopedBlockD d outer inner sts).run p) ∧
  (∀ env ret b sts, chkB b sts = true →
    (runBodyG gp d env ret b).run p = (runBodyD d env ret sts).run p) ∧
  (∀ gf dec vs, chkFn gf dec = true →
    (callG gp d gf vs).run p = (callFnD d dec vs).run p) ∧
  (∀ outer b sts, chkB b sts = true → (runLoopG gp d outer b).run p = (runLoopD d outer sts).run p)

theorem E_step {gp : GP} {p : Program} {d : Nat} (hv : Valid gp p) (IH : Sound gp p d) :
    ∀ env r e, chkE r e = true →
      (evalGE gp (d + 1) env r).run p = (evalExprD (d + 1) env e).run p := by
  obtain ⟨hE, hS, hB, hSc, hBo, hCa, hLo⟩ := IH
  intro env r e h'
  cases r with
  | var x id =>
    cases e <;> simp [chkE] at h'
    subst h'
    simp [evalGE, evalExprD]
  | lit l sp =>
    cases e <;> simp [chkE] at h'
    have := litEq_eq _ _ h'
    subst this
    simp [evalGE, evalExprD]
  | field r1 f sp =>
    cases e <;> simp [chkE] at h'
    rename_i e1 g
    obtain ⟨hf, h1⟩ := h'
    subst hf
    simp only [evalGE, evalExprD]
    apply Rust.bind_congr (hE _ _ _ h1)
    intro v; rfl
  | prim op form args =>
    cases e <;> simp [chkE] at h'
    rename_i op' bs
    obtain ⟨ho, h1⟩ := h'
    subst ho
    have hfa := chkEs_FA _ _ h1
    by_cases hA : ∃ a b, op = .bool_and ∧ args = [a, b]
    · obtain ⟨a, b, rfl, rfl⟩ := hA
      cases hfa with
      | cons ha hr =>
      cases hr with
      | cons hb hr =>
      cases hr
      rename_i a' b'
      simp only [evalGE, evalExprD]
      apply Rust.bind_congr (hE env a a' ha)
      intro v
      apply Rust.bind_congr rfl
      intro c
      cases c
      · rfl
      · simp only [↓reduceIte]
        apply Rust.bind_congr (hE env b b' hb)
        intro w; rfl
    by_cases hO : ∃ a b, op = .bool_or ∧ args = [a, b]
    · obtain ⟨a, b, rfl, rfl⟩ := hO
      cases hfa with
      | cons ha hr =>
      cases hr with
      | cons hb hr =>
      cases hr
      rename_i a' b'
      simp only [evalGE, evalExprD]
      apply Rust.bind_congr (hE env a a' ha)
      intro v
      apply Rust.bind_congr rfl
      intro c
      cases c
      · simp only [Bool.false_eq_true, ↓reduceIte]
        apply Rust.bind_congr (hE env b b' hb)
        intro w; rfl
      · rfl
    have hbs : ∀ a b, ¬ (op = .bool_and ∧ bs = [a, b]) := by
      intro a b ⟨h1, h2⟩; subst h1; subst h2
      cases hfa with
      | cons ha hr => cases hr with
        | cons hb hr => cases hr; exact hA ⟨_, _, rfl, rfl⟩
    have hbs' : ∀ a b, ¬ (op = .bool_or ∧ bs = [a, b]) := by
      intro a b ⟨h1, h2⟩; subst h1; subst h2
      cases hfa with
      | cons ha hr => cases hr with
        | cons hb hr => cases hr; exact hO ⟨_, _, rfl, rfl⟩
    rw [evalGE_prim_gen _ _ _ _ _ _ (fun a b h => hA ⟨a, b, h⟩) (fun a b h => hO ⟨a, b, h⟩),
      evalExprD_prim_gen _ _ _ _ hbs hbs']
    apply Rust.bind_congr (mapM_congr (rel := fun r e => chkE r e = true) (fun a b hab => hE env a b hab) hfa)
    intro vs; rfl
  | call f sp args =>
    cases e <;> simp [chkE] at h'
    rename_i g bs
    obtain ⟨hf, h1⟩ := h'
    subst hf
    simp only [evalGE, evalExprD]
    apply Rust.bind_congr (mapM_congr (rel := fun r e => chkE r e = true) (fun a b hab => hE env a b hab) (chkEs_FA _ _ h1))
    intro vs
    cases hgp : gp f with
    | none => rfl
    | some gf =>
      obtain ⟨dec, hdec, hchk⟩ := hv f gf hgp
      refine Eq.trans (hCa gf dec vs hchk) ?_
      show _ = (match p.fns[f]? with
        | some dec => callFnD d dec vs
        | none => refuse s!"call of {f.toString}" "no function of that name in the program").run p
      rw [hdec]
  | apply f sp as =>
    cases e <;> simp [chkE] at h'
    rename_i g bs
    obtain ⟨h1, h2⟩ := h'
    simp only [evalGE, evalExprD]
    apply Rust.bind_congr (hE _ _ _ h1)
    intro fv
    apply Rust.bind_congr (mapM_congr (rel := fun r e => chkE r e = true) (fun a b hab => hE env a b hab) (chkEs_FA _ _ h2))
    intro vs; rfl
  | lam ps r b hd =>
    cases e <;> simp [chkE] at h'
    rename_i ps' r' b'
    obtain ⟨⟨h1, h2⟩, h3⟩ := h'
    have e1 := paramsEq_eq _ _ h1
    have e2 := tyEq_eq _ _ h2
    have e3 := chkB_toIR b _ h3
    subst e1; subst e2; subst e3
    simp [evalGE, evalExprD]
  | construct ty c sp fs =>
    cases e <;> simp [chkE] at h'
    rename_i t' c' as
    obtain ⟨⟨ht, hc⟩, h1⟩ := h'
    subst ht; subst hc
    simp only [evalGE, evalExprD]
    apply Rust.bind_congr
    · apply mapM_congr (rel := fun (t : GField) (u : String × Expr) => (match t with | .mk f r => f = u.1 ∧ chkE r u.2 = true))
      · rintro ⟨f, r⟩ ⟨n, e⟩ ⟨hf, he⟩
        simp only at hf
        subst hf
        apply Rust.bind_congr (hE _ _ _ he)
        intro v; rfl
      · exact chkFs_FA _ _ h1
    · intro vs; rfl

theorem S_step {gp : GP} {p : Program} {d : Nat} (_hv : Valid gp p) (IH : ∀ k ≤ d, Sound gp p k) :
    ∀ env s st, chkS s st = true →
      (execStmtG gp (d + 1) env s).run p = (execStmtD (d + 1) env st).run p := by
  obtain ⟨hE, hS, hB, hSc, hBo, hCa, hLo⟩ := IH d (Nat.le_refl d)
  intro env s st h
  cases s with
  | let_ x id ty m zero e =>
    cases st <;> simp [chkS] at h <;> obtain ⟨⟨⟨hm, hx⟩, hty⟩, h1⟩ := h <;> subst hm <;> subst hx <;>
      (have hty := tyEq_eq _ _ hty; subst hty) <;>
      simp only [execStmtG, execStmtD] <;>
      (apply Rust.bind_congr rfl; intro _; apply Rust.bind_congr (hE _ _ _ h1); intro v; rfl)
  | declare x id ty tt =>
    cases st <;> simp [chkS] at h
    obtain ⟨h1, -⟩ := h
    subst h1
    rfl
  | assign ts =>
    cases st <;> simp [chkS] at h
    rename_i us
    simp only [execStmtG, execStmtD]
    apply Rust.bind_congr rfl; intro _
    apply Rust.bind_congr
    · apply mapM_congr (rel := fun (t : GAssign) (u : String × Expr) => t.x = u.1 ∧ chkE t.e u.2 = true)
      · rintro t ⟨n, e⟩ ⟨hx, he⟩
        simp only at hx
        subst hx
        apply Rust.bind_congr (hE _ _ _ he)
        intro v; rfl
      · exact chkAssign_FA _ _ h
    · intro vs; rfl
  | if_ c t e n =>
    cases st <;> simp [chkS] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    simp only [execStmtG, execStmtD]
    apply Rust.bind_congr rfl; intro _
    apply Rust.bind_congr (hE _ _ _ h1)
    intro v
    match v with
    | .bool true => exact hSc _ _ _ _ h2
    | .bool false => exact hSc _ _ _ _ h3
    | .nat _ | .int _ | .uint .. | .sint .. | .float _ | .str _ | .char _ | .unit | .list _ | .array _
    | .opt _ | .exc _ | .prod .. | .map _ | .tmap _ | .rec_ .. | .fn .. | .undef => rfl
  | match_ sc mty arms dflt fm un =>
    cases st <;> simp [chkS] at h
    rename_i e mty' arms' d'
    obtain ⟨⟨⟨h1, -⟩, h2⟩, h3⟩ := h
    rw [execStmtD_match]
    simp only [execStmtG]
    apply Rust.bind_congr rfl; intro _
    apply Rust.bind_congr (hE _ _ _ h1)
    intro v
    apply Rust.bind_congr rfl
    rintro ⟨c, fs⟩
    dsimp only
    rcases find_rel _ (GArm.isCtor c) (ictor c)
        (by rintro ⟨c1, _, _, _, _⟩ ⟨c2, _, _⟩ ⟨hc, -, -⟩; simp [hc, GArm.isCtor, ictor]) (chkArms_FA _ _ h2) with
      ⟨hn1, hn2⟩ | ⟨a, b, hf1, hf2, hab⟩
    · rw [hn1, hn2]
      cases dflt with
      | none => cases d' with
        | none => rfl
        | some _ => simp [chkD] at h3
      | some b => cases d' with
        | none => simp [chkD] at h3
        | some b' => exact hSc _ _ _ _ (by simpa [chkD] using h3)
    · rw [hf1, hf2]
      obtain ⟨c1, bs, pat, pre, body⟩ := a
      obtain ⟨c2, bs', body'⟩ := b
      obtain ⟨-, rfl, hb⟩ := hab
      simp only
      apply Rust.bind_congr rfl
      intro env'
      exact hSc _ _ _ _ hb
  | loop b =>
    cases st <;> simp [chkS] at h
    simp only [execStmtG, execStmtD]
    exact hLo _ _ _ h
  | continue_ =>
    cases st <;> simp [chkS] at h
    rfl
  | ret e =>
    cases st <;> simp [chkS] at h
    simp only [execStmtG, execStmtD]
    apply Rust.bind_congr (hE _ _ _ h)
    intro v; rfl
  | unreachable sp =>
    cases st <;> simp [chkS] at h
    rfl

theorem chkB_nil {sts : List Stmt} (h : chkB [] sts = true) : sts = [] := by
  cases sts <;> simp_all [chkB]

theorem chkB_cons {s : GStmt} {ss : List GStmt} {sts : List Stmt} (h : chkB (s :: ss) sts = true) :
    ∃ st sts', sts = st :: sts' ∧ chkS s st = true ∧ chkB ss sts' = true := by
  cases sts with
  | nil => simp [chkB] at h
  | cons st sts' =>
    simp only [chkB, Bool.and_eq_true] at h
    exact ⟨st, sts', rfl, h.1, h.2⟩

theorem step {gp : GP} {p : Program} {d : Nat} (hv : Valid gp p) (IH : ∀ k ≤ d, Sound gp p k) :
    Sound gp p (d + 1) := by
  have IHd := IH d (Nat.le_refl d)
  obtain ⟨hE, hS, hB, hSc, hBo, hCa, hLo⟩ := id IHd
  refine ⟨E_step hv IHd, S_step hv IH, ?_, ?_, ?_, ?_, ?_⟩
  · intro env b sts h
    cases b with
    | nil => rw [chkB_nil h]; rfl
    | cons s ss =>
      obtain ⟨st, sts', rfl, h1, h2⟩ := chkB_cons h
      simp only [execBlockG, execBlockD]
      apply Rust.bind_congr (hS _ _ _ h1)
      intro fl
      cases fl with
      | next env' => exact hB _ _ _ h2
      | ret v => rfl
      | cont e => rfl
  · intro outer inner b sts h
    simp only [scopedBlockG, scopedBlockD]
    apply Rust.bind_congr (hB _ _ _ h)
    intro fl; rfl
  · intro env ret b sts h
    simp only [runBodyG, runBodyD]
    apply Rust.bind_congr (hB _ _ _ h)
    intro fl; rfl
  · intro gf dec vs hchk
    simp only [chkFn, Bool.and_eq_true, beq_iff_eq] at hchk
    obtain ⟨⟨⟨⟨hname, hlen⟩, hps⟩, hret⟩, hbody⟩ := hchk
    have hps := params_eq _ _ (by simpa using hlen) hps
    have hret := tyEq_eq _ _ hret
    simp only [callG, callFnD]
    rw [hname, hps, hret]
    apply Rust.bind_congr rfl; intro _
    split
    · apply Rust.bind_congr rfl; intro _
      apply tryCatch_congr
      exact hBo _ _ _ _ hbody
    · apply tryCatch_congr
      exact hBo _ _ _ _ hbody
  · intro outer b sts h
    simp only [runLoopG, runLoopD]
    apply Rust.bind_congr rfl; intro _
    apply Rust.bind_congr (hSc _ _ _ _ h)
    intro fl
    cases fl with
    | ret v => rfl
    | next e => exact hLo _ _ _ h
    | cont e => exact hLo _ _ _ h

theorem sound_zero (gp : GP) (p : Program) : Sound gp p 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro env r e _; rfl
  · intro env s st _; rfl
  · intro env b sts h
    cases b with
    | nil => rw [chkB_nil h]; rfl
    | cons s ss =>
      obtain ⟨st, sts', rfl, -, -⟩ := chkB_cons h
      rfl
  · intro _ _ _ _ _; rfl
  · intro _ _ _ _ _; rfl
  · intros; rfl
  · intros; rfl

/-- At every depth, the Go evaluator and the IR evaluator do the same thing
on a checked tree. -/
theorem sound {gp : GP} {p : Program} (hv : Valid gp p) : ∀ d, Sound gp p d := by
  have : ∀ d, ∀ k ≤ d, Sound gp p k := by
    intro d
    induction d with
    | zero => intro k hk; have : k = 0 := by omega
              subst this; exact sound_zero gp p
    | succ d ih =>
      intro k hk
      rcases Nat.lt_or_ge k (d + 1) with h | h
      · exact ih k (by omega)
      · have : k = d + 1 := by omega
        subst this; exact step hv ih
  exact fun d => this d d (Nat.le_refl d)

/-- **The Go AST means what the IR means.** `gf` is a tree `chkFn` accepted
against the declaration `dec` of the program `p` (whose other trees, `gp`, are
checked the same way): calling `gf` with `fuel` units of work gives the same
value or the same fault as calling `dec` does, as `Eval.evalCall` does. -/
theorem go_eval_eq_ir {gp : GP} {p : Program} (hv : Valid gp p) {gf : GFn} {dec : FnDecl}
    (hdec : p.fns[gf.name]? = some dec) (hchk : chkFn gf dec = true)
    (args : List Val) (fuel : Nat) :
    evalCallG p gp gf args fuel = evalCall p gf.name args fuel := by
  simp only [evalCallG, evalCall, hdec]
  rw [(sound hv _).2.2.2.2.2.1 gf dec args hchk]
  rfl

end Correctness.Target.Go

/-- info: 'Correctness.Target.Go.go_eval_eq_ir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Correctness.Target.Go.go_eval_eq_ir
