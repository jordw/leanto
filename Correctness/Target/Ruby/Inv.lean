import Correctness.Target.Ruby.Bind
import Correctness.Target.TS.Loops

/-!
# Ruby: the IR keeps the locals of `Γ` stable

`RubyCheck.bindsOk` names the locals `Γ` whose every value is stable at their type
(`Bind.lean`, `EnvT`). This file proves it of the IR's execution of a body the check
accepted: a statement, a block or a scoped block run from an environment whose `Γ` locals
are stable ends in one whose `Γ` locals are stable (`inv`). A `let` or a `var` binds through
`coerce` at a type of its local's class (`gOk`), an assignment of a `Γ` local assigns a
value `stableR` accepts (`stableR_sound`), a `match` binds no local of `Γ`.
-/

namespace Correctness.Target.Ruby

open Leanto.IR Leanto.IR.Eval Leanto.Backend.Ruby.Ast Correctness.Eval
open Lean (Name)

/-- How a statement ends, its environment's `Γ` locals stable. -/
def FlowT (Γ : TGam) : Flow → Prop
  | .next e | .cont e => EnvT Γ e
  | .ret _ => True

theorem FlowT.trim {Γ : TGam} {outer : Env} {fl : Flow} (h : FlowT Γ fl) :
    FlowT Γ (Correctness.Target.TS.trimF outer fl) := by
  cases fl <;> simp only [Correctness.Target.TS.trimF, FlowT] at h ⊢
  · exact h.drop _
  · exact h.drop _

/-- Assignments of values stable at the types `Γ` gives their targets keep `Γ` stable. -/
theorem assigns_EnvT {Γ : TGam} {p : Program} :
    ∀ {vs : List (String × Val)} {env env' : Env} {s s' : EvalState}, EnvT Γ env →
      (∀ q ∈ vs, ∀ t, Γ.lookup q.1 = some t → Stable t q.2) →
      runM (vs.foldlM (fun env (q : String × Val) => assignVar env q.1 q.2) env) p s = .ok (env', s') →
      EnvT Γ env'
  | [], env, env', s, s', hT, _, h => by
    simp only [List.foldlM_nil] at h
    obtain ⟨rfl, -⟩ := runM_pure_ok' h
    exact hT
  | q :: vs, env, env', s, s', hT, hq, h => by
    simp only [List.foldlM_cons] at h
    obtain ⟨e1, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
    exact assigns_EnvT (hT.assign (hq q (by simp)) h1) (fun q' hm => hq q' (by simp [hm])) h2

/-- A `match`'s bindings, of locals not in `Γ`, keep `Γ` stable. -/
theorem binds_EnvT {Γ : TGam} {p : Program} {c : String} {fs : List (String × Val)} :
    ∀ {bs : List (String × String)} {env env' : Env} {s s' : EvalState}, EnvT Γ env →
      (∀ q ∈ bs, Γ.lookup q.2 = none) →
      runM (bs.foldlM (init := env) fun env (f, l) =>
            match fs.lookup f with
            | some v => pure ((l, v) :: env)
            | none => failWith s!"a match on {c} binds {f}, which it does not have") p s = .ok (env', s') →
      EnvT Γ env'
  | [], env, env', s, s', hT, _, h => by
    simp only [List.foldlM_nil] at h
    obtain ⟨rfl, -⟩ := runM_pure_ok' h
    exact hT
  | (f, l) :: bs, env, env', s, s', hT, hq, h => by
    simp only [List.foldlM_cons] at h
    obtain ⟨e1, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
    have hl : Γ.lookup l = none := hq (f, l) (by simp)
    have he1 : EnvT Γ e1 := by
      split at h1
      · obtain ⟨rfl, -⟩ := runM_pure_ok' h1
        exact hT.cons (fun t ht => by simp [hl] at ht)
      · exact (runM_failWith_ne h1).elim
    exact binds_EnvT he1 (fun q hm => hq q (by simp [hm])) h2

/-- What an assignment statement assigns: each target, and a value of its right side. -/
theorem assign_vals {p : Program} {d : Nat} {env : Env} :
    ∀ {us : List (String × Expr)} {vs : List (String × Val)} {s s' : EvalState},
      runM (us.mapM fun q => do pure (q.1, ← evalExprD d env q.2) : EvalM (List (String × Val))) p s =
        .ok (vs, s') →
      Rust.FA (fun (u : String × Expr) (q : String × Val) =>
        q.1 = u.1 ∧ ∃ s1 s2, runM (evalExprD d env u.2) p s1 = .ok (q.2, s2)) us vs
  | [], vs, s, s', h => by
    simp only [List.mapM_nil] at h
    obtain ⟨rfl, -⟩ := runM_pure_ok' h
    exact .nil
  | u :: us, vs, s, s', h => by
    simp only [List.mapM_cons] at h
    obtain ⟨q, s1, hq, h⟩ := runM_bind_inv _ _ _ _ _ _ h
    obtain ⟨ws, s2, hws, h⟩ := runM_bind_inv _ _ _ _ _ _ h
    obtain ⟨rfl, -⟩ := runM_pure_ok' h
    obtain ⟨v, s3, hv, hq⟩ := runM_bind_inv _ _ _ _ _ _ hq
    obtain ⟨rfl, -⟩ := runM_pure_ok' hq
    exact .cons ⟨rfl, _, _, hv⟩ (assign_vals hws)

theorem asOk_vals {p : Program} {args : Name → Option (List Ty)} {Γ : TGam} {d : Nat} {env : Env}
    (hT : EnvT Γ env) :
    ∀ {ts : List RAssign} {us : List (String × Expr)} {vs : List (String × Val)},
      chkAssign ts us = true → asOk (progSig p) args Γ ts = true →
      Rust.FA (fun (u : String × Expr) (q : String × Val) =>
        q.1 = u.1 ∧ ∃ s1 s2, runM (evalExprD d env u.2) p s1 = .ok (q.2, s2)) us vs →
      ∀ q ∈ vs, ∀ t, Γ.lookup q.1 = some t → Stable t q.2
  | [], [], [], _, _, .nil => by simp
  | .mk x _ r :: ts, (n, e) :: us, q :: vs, hc, ha, .cons ⟨hq1, s1, s2, hv⟩ hrest => by
    simp only [chkAssign, Bool.and_eq_true, beq_iff_eq] at hc
    simp only [asOk, Bool.and_eq_true] at ha
    obtain ⟨⟨hx, hce⟩, hcs⟩ := hc
    obtain ⟨⟨-, hst⟩, has⟩ := ha
    intro q' hm t ht
    rcases List.mem_cons.mp hm with rfl | hm
    · rw [hq1, ← hx] at ht
      have ht' : Γ.lookup x = some t := ht
      rw [ht'] at hst
      exact stableR_sound _ hT hce hst hv
    · exact asOk_vals hT hcs has hrest q' hm t ht
  | [], _ :: _, _, hc, _, _ | _ :: _, [], _, hc, _, _ => by simp [chkAssign] at hc

theorem armsOk_mem {sig : Name → Option Ty} {args : Name → Option (List Ty)} {Γ : TGam} {ret : Ty} :
    ∀ {arms : List RArm}, armsOk sig args Γ ret arms = true → ∀ a ∈ arms,
      (match a with
       | .mk _ bs _ _ b => (∀ q ∈ bs, Γ.lookup q.2 = none) ∧ sOkB sig args Γ ret b = true)
  | [], _, a, hm => by simp at hm
  | .mk c bs pat pre b :: as, h, a, hm => by
    simp only [armsOk, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨hb, hs⟩, hr⟩ := h
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨fun q hq => by simpa using hb q hq, hs⟩
    · exact armsOk_mem hr a hm

theorem chkArms_FA' : ∀ (rs : List RArm) (es : List Arm), chkArms rs es = true →
    Rust.FA (fun (a : RArm) (b : Arm) => match a, b with
      | .mk c bs _ _ body, .mk c' bs' body' => c = c' ∧ bs = bs' ∧ chkB body body' = true) rs es
  | [], [], _ => .nil
  | .mk c bs pat pre b :: rs, .mk c' bs' b' :: es, h => by
    simp only [chkArms, Bool.and_eq_true, beq_iff_eq] at h
    exact .cons ⟨h.1.1.1, h.1.1.2, h.1.2⟩ (chkArms_FA' rs es h.2)
  | [], _ :: _, h | _ :: _, [], h => by simp [chkArms] at h

theorem ictor_eq (c : String) : (fun | Arm.mk ctor _ _ => ctor == c : Arm → Bool) = Rust.ictor c := by
  funext a; cases a; rfl

/-- The invariant at depth `d`. -/
def InvAt (p : Program) (Γ : TGam) (d : Nat) : Prop :=
  (∀ args ret env s st fl σ σ', EnvT Γ env → chkS s st = true → sOk (progSig p) args Γ ret s = true →
    runM (execStmtD d env st) p σ = .ok (fl, σ') → FlowT Γ fl) ∧
  (∀ args ret env b sts fl σ σ', EnvT Γ env → chkB b sts = true → sOkB (progSig p) args Γ ret b = true →
    runM (execBlockD d env sts) p σ = .ok (fl, σ') → FlowT Γ fl) ∧
  (∀ args ret outer inner b sts fl σ σ', EnvT Γ inner → chkB b sts = true →
    sOkB (progSig p) args Γ ret b = true →
    runM (scopedBlockD d outer inner sts) p σ = .ok (fl, σ') → FlowT Γ fl)

theorem inv_zero (p : Program) (Γ : TGam) : InvAt p Γ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro args ret env s st fl σ σ' _ _ _ h
    exact (runM_failWith_ne (by simpa [execStmtD, depthExhausted] using h)).elim
  · intro args ret env b sts fl σ σ' hT _ _ h
    cases sts with
    | nil =>
      simp only [execBlockD] at h
      obtain ⟨rfl, -⟩ := runM_pure_ok' h
      exact hT
    | cons => exact (runM_failWith_ne (by simpa [execBlockD, depthExhausted] using h)).elim
  · intro args ret outer inner b sts fl σ σ' _ _ _ h
    exact (runM_failWith_ne (by simpa [scopedBlockD, depthExhausted] using h)).elim

theorem sOkB_cons {sig : Name → Option Ty} {args : Name → Option (List Ty)} {Γ : TGam} {ret : Ty}
    {s : RStmt} {ss : List RStmt} (h : sOkB sig args Γ ret (s :: ss) = true) :
    sOk sig args Γ ret s = true ∧ sOkB sig args Γ ret ss = true := by
  simpa [sOkB] using h

theorem chkB_cons' {s : RStmt} {ss : List RStmt} {sts : List Stmt} (h : chkB (s :: ss) sts = true) :
    ∃ st sts', sts = st :: sts' ∧ chkS s st = true ∧ chkB ss sts' = true := by
  cases sts with
  | nil => simp [chkB] at h
  | cons st sts' =>
    simp only [chkB, Bool.and_eq_true] at h
    exact ⟨st, sts', rfl, h.1, h.2⟩

theorem chkB_nil' {sts : List Stmt} (h : chkB [] sts = true) : sts = [] := by
  cases sts <;> simp_all [chkB]

/-- `let`/`var` statements: `gOk` in either form of `sOk`. -/
theorem sOk_local_gOk {sig : Name → Option Ty} {args : Name → Option (List Ty)} {Γ : TGam} {ret : Ty}
    {x id : String} {ty : Ty} {m : Bool} {e : RExpr}
    (h : sOk sig args Γ ret (.local x id ty m e) = true) : gOk Γ x ty = true := by
  cases e <;> simp only [sOk, Bool.and_eq_true] at h <;> first | exact h.1.1 | exact h.1

theorem inv_step {p : Program} {Γ : TGam} {d : Nat} (IH : InvAt p Γ d) : InvAt p Γ (d + 1) := by
  obtain ⟨hS, hB, hSc⟩ := IH
  have hS' : ∀ args ret env s st fl σ σ', EnvT Γ env → chkS s st = true →
      sOk (progSig p) args Γ ret s = true →
      runM (execStmtD (d + 1) env st) p σ = .ok (fl, σ') → FlowT Γ fl := by
    intro args ret env s st fl σ σ' hT hc hs h
    cases s with
    | «local» x id ty m e =>
      have hg := sOk_local_gOk hs
      cases st <;> (try (simp [chkS] at hc; done)) <;> simp only [chkS, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
      · obtain ⟨⟨⟨-, rfl⟩, hty⟩, -⟩ := hc
        have := Rust.tyEq_eq _ _ hty; subst this
        obtain ⟨v, s0, s1, -, rfl⟩ := Correctness.Target.TS.ir_let_inv h
        exact hT.bind hg v
      · obtain ⟨⟨⟨-, rfl⟩, hty⟩, -⟩ := hc
        have := Rust.tyEq_eq _ _ hty; subst this
        obtain ⟨v, s0, s1, -, rfl⟩ := Correctness.Target.TS.ir_varS_inv h
        exact hT.bind hg v
    | declare x ty =>
      cases st <;> (try (simp [chkS] at hc; done)) <;> simp only [chkS, Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨rfl, -⟩ := hc
      simp only [execStmtD] at h
      obtain ⟨u, s1, -, h⟩ := runM_bind_inv _ _ _ _ _ _ h
      obtain ⟨rfl, -⟩ := runM_pure_ok' h
      exact hT.cons (fun t _ => coerce_undef t)
    | assign ts =>
      cases st <;> (try (simp [chkS] at hc; done)) <;> simp only [chkS] at hc
      rename_i us
      simp only [sOk] at hs
      obtain ⟨vs, env', s0, s1, hvs, hf, rfl⟩ := Correctness.Target.TS.ir_assign_inv h
      exact assigns_EnvT hT (asOk_vals hT hc hs (assign_vals hvs)) hf
    | if_ c t e =>
      cases st <;> (try (simp [chkS] at hc; done)) <;> simp only [chkS, Bool.and_eq_true] at hc
      obtain ⟨⟨-, ht⟩, he⟩ := hc
      simp only [sOk, Bool.and_eq_true] at hs
      obtain ⟨⟨-, hst⟩, hse⟩ := hs
      obtain ⟨b, s0, s1, -, h⟩ := Correctness.Target.TS.ir_if_inv h
      cases b
      · exact hSc _ _ _ _ _ _ _ _ _ hT he hse h
      · exact hSc _ _ _ _ _ _ _ _ _ hT ht hst h
    | loop _ b =>
      cases st <;> (try (simp [chkS] at hc; done)) <;> simp only [chkS] at hc
      simp only [execStmtD] at h
      obtain ⟨v, rfl⟩ := Correctness.Target.TS.runLoop_ret d h
      trivial
    | continue_ =>
      cases st <;> (try (simp [chkS] at hc; done)) <;> simp only [chkS] at hc
      simp only [execStmtD] at h
      obtain ⟨rfl, -⟩ := runM_pure_ok' h
      exact hT
    | ret _ e =>
      cases st <;> (try (simp [chkS] at hc; done)) <;> simp only [chkS] at hc
      obtain ⟨v, s1, -, rfl⟩ := Correctness.Target.TS.ir_return_inv h
      trivial
    | unreachable _ =>
      cases st <;> (try (simp [chkS] at hc; done)) <;> simp only [chkS] at hc
      simp only [execStmtD] at h
      exact (runM_failWith_ne h).elim
    | match_ r ty arms dflt how =>
      cases st <;> (try (simp [chkS] at hc; done)) <;> simp only [chkS, Bool.and_eq_true] at hc
      rename_i e ty' arms' d'
      obtain ⟨⟨⟨-, -⟩, harms⟩, hd⟩ := hc
      unfold sOk at hs
      simp only [Bool.and_eq_true] at hs
      obtain ⟨⟨-, hao⟩, hdo⟩ := hs
      obtain ⟨s0, s1, s2, v, c, fs, -, -, hcase⟩ := Correctness.Target.TS.ir_match_inv h
      rcases hcase with ⟨c', bs, b, env', s3, hfind, hbind, hrun⟩ | ⟨hnone, b, rfl, hrun⟩
      · have hfind : arms'.find? (Rust.ictor c) = some (.mk c' bs b) := hfind
        rcases Rust.find_rel _ (RArm.isCtor c) (Rust.ictor c)
            (by rintro ⟨c1, _, _, _, _⟩ ⟨c2, _, _⟩ ⟨hc, -, -⟩; simp [hc, RArm.isCtor, Rust.ictor])
            (chkArms_FA' _ _ harms) with ⟨-, hn⟩ | ⟨a, b', hfa, hfb, hab⟩
        · rw [hn] at hfind; cases hfind
        · rw [hfind] at hfb; cases hfb
          obtain ⟨c1, bs1, pat, pre, rb⟩ := a
          obtain ⟨-, rfl, hrb⟩ := hab
          obtain ⟨hbs, hsb⟩ := armsOk_mem hao _ (List.mem_of_find?_eq_some hfa)
          exact hSc _ _ _ _ _ _ _ _ _ (binds_EnvT hT hbs hbind) hrb hsb hrun
      · cases dflt with
        | none => simp [chkD] at hd
        | some rb =>
          simp only [chkD] at hd
          simp only at hdo
          exact hSc _ _ _ _ _ _ _ _ _ hT hd hdo hrun
  refine ⟨hS', ?_, ?_⟩
  · intro args ret env b sts fl σ σ' hT hc hs h
    cases b with
    | nil =>
      rw [chkB_nil' hc] at h
      simp only [execBlockD] at h
      obtain ⟨rfl, -⟩ := runM_pure_ok' h
      exact hT
    | cons s ss =>
      obtain ⟨st, sts', rfl, h1, h2⟩ := chkB_cons' hc
      obtain ⟨hs1, hs2⟩ := sOkB_cons hs
      obtain ⟨fl0, s1, hst, hnext, hother⟩ := Correctness.Target.TS.ir_block_cons_inv h
      have hf0 := hS _ _ _ _ _ _ _ _ hT h1 hs1 hst
      cases fl0 with
      | next e => exact hB _ _ _ _ _ _ _ _ hf0 h2 hs2 (hnext e rfl)
      | cont e =>
        obtain ⟨rfl, -⟩ := hother (by intro e' h; cases h)
        exact hf0
      | ret v =>
        obtain ⟨rfl, -⟩ := hother (by intro e' h; cases h)
        trivial
  · intro args ret outer inner b sts fl σ σ' hT hc hs h
    obtain ⟨fl0, h1, rfl⟩ := Correctness.Target.TS.scopedBlock_inv2 h
    exact (hB _ _ _ _ _ _ _ _ hT hc hs h1).trim

/-- **The IR keeps `Γ` stable**, at every depth. -/
theorem inv (p : Program) (Γ : TGam) : ∀ d, InvAt p Γ d
  | 0 => inv_zero p Γ
  | d + 1 => inv_step (inv p Γ d)

end Correctness.Target.Ruby
