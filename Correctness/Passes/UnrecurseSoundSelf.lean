import Correctness.Passes.UnrecurseSound
import Correctness.Passes.UnrecurseSelf

/-!
# Unrecurse: a run of self-calling code is a derivation

`rec_of_run`: a successful call of a function whose body has no call but of itself, no
closure, and only primitives of a set `W` of `PrimPure` primitives (`cleanSelfB`) is a `Rec`
derivation of its body, the depth index bounding the nesting of its calls, and changes only
the fuel. The parts of `ex_of_run` (`UnrecurseSound.lean`), with calls of the function read
through `ExS` and the state changed in its fuel.
-/

namespace Correctness.Passes.UR

open Leanto.IR Leanto.IR.Eval Correctness.Eval Correctness.Passes

mutual
/-- `cleanE` with calls of `f` allowed. -/
def cleanSelfE (W : Prim → Bool) (f : Lean.Name) : Expr → Bool
  | .var _ => true
  | .lit _ => true
  | .call g as => g == f && cleanSelfEs W f as
  | .prim op as =>
    (W op || ((op == .bool_and || op == .bool_or) && as.length == 2)) && cleanSelfEs W f as
  | .field e _ => cleanSelfE W f e
  | .construct _ _ as => cleanSelfFs W f as
  | _ => false

def cleanSelfEs (W : Prim → Bool) (f : Lean.Name) : List Expr → Bool
  | [] => true
  | e :: es => cleanSelfE W f e && cleanSelfEs W f es

def cleanSelfFs (W : Prim → Bool) (f : Lean.Name) : List (String × Expr) → Bool
  | [] => true
  | (_, e) :: es => cleanSelfE W f e && cleanSelfFs W f es

def cleanSelfS (W : Prim → Bool) (f : Lean.Name) : Stmt → Bool
  | .let_ _ _ e | .var_ _ _ e | .return_ e => cleanSelfE W f e
  | .declare _ _ | .continue_ | .unreachable_ => true
  | .assign ts => cleanSelfFs W f ts
  | .if_ c t e => cleanSelfE W f c && cleanSelfB W f t && cleanSelfB W f e
  | .match_ s _ arms d => cleanSelfE W f s && cleanSelfArms W f arms &&
      (match d with | some b => cleanSelfB W f b | none => true)
  | .loop b => cleanSelfB W f b

def cleanSelfB (W : Prim → Bool) (f : Lean.Name) : List Stmt → Bool
  | [] => true
  | s :: rest => cleanSelfS W f s && cleanSelfB W f rest

def cleanSelfArms (W : Prim → Bool) (f : Lean.Name) : List Arm → Bool
  | [] => true
  | .mk _ _ b :: arms => cleanSelfB W f b && cleanSelfArms W f arms
end

/-! ## `cleanSelf` code is `self` code -/

mutual
theorem cleanSelfE_self (W : Prim → Bool) (f : Lean.Name) :
    ∀ e : Expr, cleanSelfE W f e = true → selfE f e = true
  | .var _, _ => by simp [selfE]
  | .lit _, _ => by simp [selfE]
  | .call g as, h => by
    simp only [cleanSelfE, Bool.and_eq_true] at h
    simp only [selfE, Bool.and_eq_true]
    exact ⟨h.1, snds_selfEs W f as h.2⟩
  | .prim op as, h => by
    simp only [cleanSelfE, Bool.and_eq_true] at h
    simp only [selfE]
    exact snds_selfEs W f as h.2
  | .field e _, h => by
    simp only [cleanSelfE] at h
    simp only [selfE]
    exact cleanSelfE_self W f e h
  | .construct _ _ as, h => by
    simp only [cleanSelfE] at h
    simp only [selfE]
    exact snds_selfFs W f as h
  | .apply _ _, h => by simp [cleanSelfE] at h
  | .lambda _ _ _, h => by simp [cleanSelfE] at h

theorem snds_selfEs (W : Prim → Bool) (f : Lean.Name) :
    ∀ es : List Expr, cleanSelfEs W f es = true → selfEs f es = true
  | [], _ => by simp [selfEs]
  | e :: es, h => by
    simp only [cleanSelfEs, Bool.and_eq_true] at h
    simp only [selfEs, Bool.and_eq_true]
    exact ⟨cleanSelfE_self W f e h.1, snds_selfEs W f es h.2⟩

theorem snds_selfFs (W : Prim → Bool) (f : Lean.Name) :
    ∀ es : List (String × Expr), cleanSelfFs W f es = true → selfFs f es = true
  | [], _ => by simp [selfFs]
  | (_, e) :: es, h => by
    simp only [cleanSelfFs, Bool.and_eq_true] at h
    simp only [selfFs, Bool.and_eq_true]
    exact ⟨cleanSelfE_self W f e h.1, snds_selfFs W f es h.2⟩

theorem snds_selfS (W : Prim → Bool) (f : Lean.Name) :
    ∀ st : Stmt, cleanSelfS W f st = true → selfS f st = true
  | .let_ _ _ e, h | .var_ _ _ e, h | .return_ e, h => by
    rw [cleanSelfS.eq_def] at h; rw [selfS.eq_def]
    exact cleanSelfE_self W f e h
  | .declare _ _, _ | .continue_, _ | .unreachable_, _ => by rw [selfS.eq_def]
  | .assign ts, h => by
    rw [cleanSelfS.eq_def] at h; rw [selfS.eq_def]
    exact snds_selfFs W f ts h
  | .if_ c t e, h => by
    rw [cleanSelfS.eq_def] at h; rw [selfS.eq_def]
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨⟨cleanSelfE_self W f c h.1.1, cleanSelf_self W f t h.1.2⟩, cleanSelf_self W f e h.2⟩
  | .match_ s _ arms d, h => by
    rw [cleanSelfS.eq_def] at h; rw [selfS.eq_def]
    simp only [Bool.and_eq_true] at h ⊢
    refine ⟨⟨cleanSelfE_self W f s h.1.1, snds_selfArms W f arms h.1.2⟩, ?_⟩
    have h2 := h.2
    match d, h2 with
    | some b, h2 => exact cleanSelf_self W f b h2
    | none, _ => rfl
  | .loop b, h => by
    rw [cleanSelfS.eq_def] at h; rw [selfS.eq_def]
    exact cleanSelf_self W f b h

theorem cleanSelf_self (W : Prim → Bool) (f : Lean.Name) :
    ∀ b : List Stmt, cleanSelfB W f b = true → selfB f b = true
  | [], _ => by simp [selfB]
  | st :: rest, h => by
    simp only [cleanSelfB, Bool.and_eq_true] at h
    simp only [selfB, Bool.and_eq_true]
    exact ⟨snds_selfS W f st h.1, cleanSelf_self W f rest h.2⟩

theorem snds_selfArms (W : Prim → Bool) (f : Lean.Name) :
    ∀ arms : List Arm, cleanSelfArms W f arms = true → selfArms f arms = true
  | [], _ => by simp [selfArms]
  | .mk _ _ b :: arms, h => by
    simp only [cleanSelfArms, Bool.and_eq_true] at h
    simp only [selfArms, Bool.and_eq_true]
    exact ⟨cleanSelf_self W f b h.1, snds_selfArms W f arms h.2⟩
end

/-! ## Monotonicity in the call relation -/

theorem snds_exs_mono {lay : Layouts} {fd : FnDecl} {C C' : List Val → Val → Prop}
    (hC : ∀ vs w, C vs w → C' vs w) {g : G} {o : O} (h : ExS lay fd C g o) : ExS lay fd C' g o := by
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
  | call hg _ hl hc i => exact .call hg i hl (hC _ _ hc)

theorem snds_rec_mono (lay : Layouts) (fd : FnDecl) :
    ∀ (n m : Nat) (vs : List Val) (w : Val), n ≤ m → Rec lay fd n vs w → Rec lay fd m vs w
  | 0, _, _, _, _, h => by simp [Rec] at h
  | n + 1, m, vs, w, hnm, h => by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [Rec] at h ⊢
    exact snds_exs_mono (fun vs' w' hr => snds_rec_mono lay fd n m' vs' w' (by omega) hr) h

theorem snds_name_eq (g f : Lean.Name) (h : (g == f) = true) : g = f := by
  simpa using h

/-! ## Calls and expressions -/

/-- A call of `fd` at depth `k` that returns is a `Rec` derivation of level `N`. -/
def snds_CallOK (fd : FnDecl) (N k : Nat) : Prop :=
  ∀ (q : Program) (s : EvalState) (vs : List Val) (v : Val) (s1 : EvalState),
    q.fns[fd.name]? = some fd → runM (callFnD k fd vs) q s = .ok (v, s1) →
    ∃ w, Rec q.layouts fd N vs w ∧ v = coerce fd.ret w ∧ vs.length = fd.params.length ∧
      ∃ t, s1 = { s with fuel := t }

theorem snds_callOK_mono (fd : FnDecl) (n m k : Nat) (hnm : n ≤ m) (h : snds_CallOK fd n k) :
    snds_CallOK fd m k := by
  intro q s vs v s1 hq hr
  obtain ⟨w, hw, h2⟩ := h q s vs v s1 hq hr
  exact ⟨w, snds_rec_mono q.layouts fd n m vs w hnm hw, h2⟩

/-- The expressions part at depth `d`, calls of `fd` read at level `N`. -/
def snds_PE (W : Prim → Bool) (fd : FnDecl) (N d : Nat) : Prop :=
  ∀ (E : Env) (x : Expr) (q : Program) (s : EvalState) (v : Val) (s1 : EvalState),
    q.fns[fd.name]? = some fd → cleanSelfE W fd.name x = true →
    runM (evalExprD d E x) q s = .ok (v, s1) →
    (∃ t, s1 = { s with fuel := t }) ∧ ExS q.layouts fd (Rec q.layouts fd N) (.e E x) (.v v)

theorem snds_PL_of (W : Prim → Bool) (fd : FnDecl) (N d : Nat) (hE : snds_PE W fd N d) :
    ∀ (E : Env) (xs : List Expr) (q : Program) (s : EvalState) (vs : List Val) (s1 : EvalState),
      q.fns[fd.name]? = some fd → cleanSelfEs W fd.name xs = true →
      runM (xs.mapM (evalExprD d E)) q s = .ok (vs, s1) →
      (∃ t, s1 = { s with fuel := t }) ∧ ExS q.layouts fd (Rec q.layouts fd N) (.l E xs) (.vs vs) := by
  intro E xs
  induction xs with
  | nil =>
    intro q s vs s1 _ _ h
    rw [List.mapM_nil] at h
    obtain ⟨rfl, rfl⟩ := snd_pure_inv _ _ _ _ _ h
    exact ⟨⟨_, rfl⟩, .lnil⟩
  | cons a as ih =>
    intro q s vs s1 hq hc h
    simp only [cleanSelfEs, Bool.and_eq_true] at hc
    obtain ⟨b, bs, s2, h1, h2, rfl⟩ := runM_mapM_cons_inv _ _ _ q s vs s1 h
    obtain ⟨⟨t1, rfl⟩, ha⟩ := hE E a q s b s2 hq hc.1 h1
    obtain ⟨⟨t2, rfl⟩, has⟩ := ih q _ bs s1 hq hc.2 h2
    exact ⟨⟨t2, rfl⟩, .lcons ha has⟩

theorem snds_PF_of (W : Prim → Bool) (fd : FnDecl) (N d : Nat) (hE : snds_PE W fd N d) :
    ∀ (E : Env) (xs : List (String × Expr)) (q : Program) (s : EvalState) (vs : List (String × Val))
      (s1 : EvalState), q.fns[fd.name]? = some fd → cleanSelfFs W fd.name xs = true →
      runM (xs.mapM fun (n, e) => do pure (n, ← evalExprD d E e)) q s = .ok (vs, s1) →
      (∃ t, s1 = { s with fuel := t }) ∧ ExS q.layouts fd (Rec q.layouts fd N) (.f E xs) (.fs vs) := by
  intro E xs
  induction xs with
  | nil =>
    intro q s vs s1 _ _ h
    rw [List.mapM_nil] at h
    obtain ⟨rfl, rfl⟩ := snd_pure_inv _ _ _ _ _ h
    exact ⟨⟨_, rfl⟩, .fnil⟩
  | cons a as ih =>
    intro q s vs s1 hq hc h
    obtain ⟨n, e⟩ := a
    simp only [cleanSelfFs, Bool.and_eq_true] at hc
    obtain ⟨b, bs, s2, h1, h2, rfl⟩ := runM_mapM_cons_inv _ _ _ q s vs s1 h
    obtain ⟨x, s3, h3, h4⟩ := runM_bind_inv _ _ q s _ _ h1
    obtain ⟨⟨t1, rfl⟩, ha⟩ := hE E e q s x s3 hq hc.1 h3
    obtain ⟨rfl, rfl⟩ := snd_pure_inv _ _ _ _ _ h4
    obtain ⟨⟨t2, rfl⟩, has⟩ := ih q _ bs s1 hq hc.2 h2
    exact ⟨⟨t2, rfl⟩, .fcons ha has⟩

theorem snds_PE_zero (W : Prim → Bool) (fd : FnDecl) (N : Nat) : snds_PE W fd N 0 := by
  intro E x q s v s1 _ _ h
  exact (depthExhausted_not_ok q s v s1 (by unfold evalExprD at h; exact h)).elim

theorem snds_PE_succ (W : Prim → Bool) (hW : ∀ op, W op = true → PrimPure op) (fd : FnDecl)
    (N d : Nat) (hE : snds_PE W fd N d) (hCall : snds_CallOK fd N d) : snds_PE W fd N (d + 1) := by
  have hL := snds_PL_of W fd N d hE
  have hF := snds_PF_of W fd N d hE
  intro E x q s v s1 hq hc h
  cases x with
  | var n =>
    unfold evalExprD at h
    obtain ⟨h1, h2, rfl⟩ := snd_lookupVar_inv _ _ _ _ _ _ h
    exact ⟨⟨_, rfl⟩, .var h1 h2⟩
  | lit l =>
    unfold evalExprD at h
    obtain ⟨rfl, rfl⟩ := snd_pure_inv _ _ _ _ _ h
    exact ⟨⟨_, rfl⟩, .lit⟩
  | call g as =>
    simp only [cleanSelfE, Bool.and_eq_true] at hc
    have hg := snds_name_eq _ _ hc.1
    subst hg
    obtain ⟨d', vs, s2, dec, hd, h1, hdec, h2⟩ := call_inv _ _ _ _ q s v s1 h
    cases hd
    rw [hq] at hdec
    cases hdec
    obtain ⟨⟨t1, rfl⟩, hxs⟩ := hL E as q s vs s2 hq hc.2 h1
    obtain ⟨w, hw, rfl, hlen, ⟨t2, rfl⟩⟩ := hCall q _ vs v s1 hq h2
    exact ⟨⟨t2, rfl⟩, .call rfl hxs hlen hw⟩
  | apply f as => simp [cleanSelfE] at hc
  | lambda ps r b => simp [cleanSelfE] at hc
  | field e f =>
    simp only [cleanSelfE] at hc
    unfold evalExprD at h
    obtain ⟨w, s2, h1, h2⟩ := runM_bind_inv _ _ q s _ _ h
    obtain ⟨⟨t, rfl⟩, hx⟩ := hE E e q s w s2 hq hc h1
    obtain ⟨hf, rfl⟩ := snd_fieldOf_inv _ _ _ _ _ _ h2
    exact ⟨⟨t, rfl⟩, .field hx hf⟩
  | construct ty c as =>
    simp only [cleanSelfE] at hc
    unfold evalExprD at h
    obtain ⟨fs, s2, h1, h2⟩ := runM_bind_inv _ _ q s _ _ h
    obtain ⟨⟨t, rfl⟩, hx⟩ := hF E as q s fs s2 hq hc h1
    obtain ⟨rfl, rfl⟩ := snd_pure_inv _ _ _ _ _ h2
    exact ⟨⟨t, rfl⟩, .construct hx⟩
  | prim op as =>
    simp only [cleanSelfE, Bool.and_eq_true, Bool.or_eq_true] at hc
    obtain ⟨hop, hcs⟩ := hc
    by_cases hst : Strict op as
    · obtain ⟨d', xs, s2, hd, h1, h2⟩ := prim_inv (d + 1) E op as hst q s v s1 h
      cases hd
      obtain ⟨⟨t, rfl⟩, hxs⟩ := hL E as q s xs s2 hq hcs h1
      have hw : W op = true := by
        rcases hop with hop | ⟨hop, hlen⟩
        · exact hop
        · exfalso; apply hst
          refine ⟨?_, by simpa using hlen⟩
          cases hA : (op == Prim.bool_and)
          · cases hB : (op == Prim.bool_or)
            · simp [hA, hB] at hop
            · exact Or.inr (snd_beq_or _ hB)
          · exact Or.inl (snd_beq_and _ hA)
      obtain ⟨rfl, hv, hdd⟩ := hW op hw _ xs q _ v s1 h2
      exact ⟨⟨t, rfl⟩, .prim hst hxs hv hdd⟩
    · unfold Strict at hst
      have ⟨hop', hlen⟩ := Classical.not_not.mp hst
      rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> simp at hlen
      simp only [cleanSelfEs, Bool.and_eq_true] at hcs
      obtain ⟨ha, hb, -⟩ := hcs
      rcases hop' with rfl | rfl
      · unfold evalExprD at h
        obtain ⟨va, s2, h1, h2⟩ := runM_bind_inv _ _ q s _ _ h
        obtain ⟨ba, s3, h3, h4⟩ := runM_bind_inv _ _ q s2 _ _ h2
        obtain ⟨⟨t1, rfl⟩, hea⟩ := hE E a q s va s2 hq ha h1
        obtain ⟨rfl, rfl⟩ := snd_boolOf_inv _ _ _ _ _ h3
        cases ba
        · simp only [Bool.false_eq_true, ite_false] at h4
          obtain ⟨rfl, rfl⟩ := snd_pure_inv _ _ _ _ _ h4
          exact ⟨⟨t1, rfl⟩, .and_f hea⟩
        · simp only [ite_true] at h4
          obtain ⟨vb, s4, h5, h6⟩ := runM_bind_inv _ _ q _ _ _ h4
          obtain ⟨bb, s5, h7, h8⟩ := runM_bind_inv _ _ q _ _ _ h6
          obtain ⟨⟨t2, rfl⟩, heb⟩ := hE E b q _ vb s4 hq hb h5
          obtain ⟨rfl, rfl⟩ := snd_boolOf_inv _ _ _ _ _ h7
          obtain ⟨rfl, rfl⟩ := snd_pure_inv _ _ _ _ _ h8
          exact ⟨⟨t2, rfl⟩, .and_t hea heb⟩
      · unfold evalExprD at h
        obtain ⟨va, s2, h1, h2⟩ := runM_bind_inv _ _ q s _ _ h
        obtain ⟨ba, s3, h3, h4⟩ := runM_bind_inv _ _ q s2 _ _ h2
        obtain ⟨⟨t1, rfl⟩, hea⟩ := hE E a q s va s2 hq ha h1
        obtain ⟨rfl, rfl⟩ := snd_boolOf_inv _ _ _ _ _ h3
        cases ba
        · simp only [Bool.false_eq_true, ite_false] at h4
          obtain ⟨vb, s4, h5, h6⟩ := runM_bind_inv _ _ q _ _ _ h4
          obtain ⟨bb, s5, h7, h8⟩ := runM_bind_inv _ _ q _ _ _ h6
          obtain ⟨⟨t2, rfl⟩, heb⟩ := hE E b q _ vb s4 hq hb h5
          obtain ⟨rfl, rfl⟩ := snd_boolOf_inv _ _ _ _ _ h7
          obtain ⟨rfl, rfl⟩ := snd_pure_inv _ _ _ _ _ h8
          exact ⟨⟨t2, rfl⟩, .or_f hea heb⟩
        · simp only [ite_true] at h4
          obtain ⟨rfl, rfl⟩ := snd_pure_inv _ _ _ _ _ h4
          exact ⟨⟨t1, rfl⟩, .or_t hea⟩

/-! ## Statements, blocks, loops -/

theorem snds_findArm_clean (W : Prim → Bool) (f : Lean.Name) (c c' : String)
    (binds : List (String × String)) (body : List Stmt) : ∀ arms : List Arm,
    cleanSelfArms W f arms = true → findArm arms c = some (.mk c' binds body) →
    cleanSelfB W f body = true
  | [], _, h => by simp [findArm] at h
  | .mk c0 b0 body0 :: arms, hc, h => by
    simp only [cleanSelfArms, Bool.and_eq_true] at hc
    unfold findArm at h
    rw [List.find?_cons] at h
    split at h
    · cases h; exact hc.1
    · exact snds_findArm_clean W f c c' binds body arms hc.2 h

def snds_PS (W : Prim → Bool) (fd : FnDecl) (N d : Nat) : Prop :=
  ∀ (E : Env) (st : Stmt) (q : Program) (s : EvalState) (fl : Flow) (s1 : EvalState),
    q.fns[fd.name]? = some fd → cleanSelfS W fd.name st = true →
    runM (execStmtD d E st) q s = .ok (fl, s1) →
    (∃ t, s1 = { s with fuel := t }) ∧ ExS q.layouts fd (Rec q.layouts fd N) (.s E st) (.fl fl)

def snds_PB (W : Prim → Bool) (fd : FnDecl) (N d : Nat) : Prop :=
  ∀ (E : Env) (bl : List Stmt) (q : Program) (s : EvalState) (fl : Flow) (s1 : EvalState),
    q.fns[fd.name]? = some fd → cleanSelfB W fd.name bl = true →
    runM (execBlockD d E bl) q s = .ok (fl, s1) →
    (∃ t, s1 = { s with fuel := t }) ∧ ExS q.layouts fd (Rec q.layouts fd N) (.b E bl) (.fl fl)

def snds_PLp (W : Prim → Bool) (fd : FnDecl) (N d : Nat) : Prop :=
  ∀ (E : Env) (body : List Stmt) (q : Program) (s : EvalState) (fl : Flow) (s1 : EvalState),
    q.fns[fd.name]? = some fd → cleanSelfB W fd.name body = true →
    runM (runLoopD d E body) q s = .ok (fl, s1) →
    (∃ t, s1 = { s with fuel := t }) ∧ ExS q.layouts fd (Rec q.layouts fd N) (.lp E body) (.fl fl)

def snds_PSc (W : Prim → Bool) (fd : FnDecl) (N d : Nat) : Prop :=
  ∀ (outer inner : Env) (b : List Stmt) (q : Program) (s : EvalState) (fl' : Flow) (s1 : EvalState),
    q.fns[fd.name]? = some fd → cleanSelfB W fd.name b = true →
    runM (scopedBlockD d outer inner b) q s = .ok (fl', s1) →
    ∃ fl, fl' = trimFlow outer fl ∧ (∃ t, s1 = { s with fuel := t }) ∧
      ExS q.layouts fd (Rec q.layouts fd N) (.b inner b) (.fl fl)

theorem snds_PSc_succ (W : Prim → Bool) (fd : FnDecl) (N d : Nat) (hB : snds_PB W fd N d) :
    snds_PSc W fd N (d + 1) := by
  intro outer inner b q s fl' s1 hq hc h
  obtain ⟨d', fl, hd, h1, rfl⟩ := scoped_inv _ _ _ _ q s fl' s1 h
  cases hd
  obtain ⟨ht, hx⟩ := hB inner b q s fl s1 hq hc h1
  exact ⟨fl, rfl, ht, hx⟩

theorem snds_PB_succ (W : Prim → Bool) (fd : FnDecl) (N d : Nat) (hS : snds_PS W fd N d)
    (hB : snds_PB W fd N d) : snds_PB W fd N (d + 1) := by
  intro E bl q s fl s1 hq hc h
  cases bl with
  | nil =>
    rw [exec_nil] at h
    cases h
    exact ⟨⟨s.fuel, rfl⟩, .bnil⟩
  | cons st rest =>
    simp only [cleanSelfB, Bool.and_eq_true] at hc
    obtain ⟨d', hd, fl1, s2, h1, h2⟩ := execBlock_cons_inv _ _ _ _ q s fl s1 h
    cases hd
    obtain ⟨⟨t1, rfl⟩, hx1⟩ := hS E st q s fl1 s2 hq hc.1 h1
    rcases h2 with ⟨env', rfl, h3⟩ | ⟨hn, rfl, rfl⟩
    · obtain ⟨⟨t2, rfl⟩, hx2⟩ := hB env' rest q _ fl s1 hq hc.2 h3
      exact ⟨⟨t2, rfl⟩, .bnext hx1 hx2⟩
    · exact ⟨⟨t1, rfl⟩, .bstop hx1 hn⟩

theorem snds_PLp_succ (W : Prim → Bool) (fd : FnDecl) (N d : Nat) (hSc : snds_PSc W fd N d)
    (hL : snds_PLp W fd N d) : snds_PLp W fd N (d + 1) := by
  intro E body q s fl s1 hq hc h
  unfold runLoopD at h
  obtain ⟨u, s2, h1, h2⟩ := runM_bind_inv _ _ q s _ _ h
  obtain ⟨_, rfl⟩ := runM_tick_inv q s s2 u h1
  obtain ⟨fl', s3, h3, h4⟩ := runM_bind_inv _ _ q _ _ _ h2
  obtain ⟨fl0, hfl, ⟨t1, rfl⟩, hx⟩ := hSc E E body q _ fl' s3 hq hc h3
  cases fl' with
  | ret v =>
    obtain ⟨rfl, rfl⟩ := snd_pure_inv _ _ _ _ _ h4
    exact ⟨⟨t1, rfl⟩, .lp_ret hx hfl.symm⟩
  | next e =>
    obtain ⟨⟨t2, rfl⟩, hx2⟩ := hL e body q _ fl s1 hq hc h4
    exact ⟨⟨t2, rfl⟩, .lp_next hx (Or.inl hfl.symm) hx2⟩
  | cont e =>
    obtain ⟨⟨t2, rfl⟩, hx2⟩ := hL e body q _ fl s1 hq hc h4
    exact ⟨⟨t2, rfl⟩, .lp_next hx (Or.inr hfl.symm) hx2⟩

theorem snds_PS_succ (W : Prim → Bool) (fd : FnDecl) (N d : Nat) (hE : snds_PE W fd N d)
    (hSc : snds_PSc W fd N d) (hL : snds_PLp W fd N d) : snds_PS W fd N (d + 1) := by
  intro E st q s fl s1 hq hc h
  cases st with
  | let_ n ty e =>
    simp only [cleanSelfS] at hc
    unfold execStmtD at h
    obtain ⟨u, s2, h1, h2⟩ := runM_bind_inv _ _ q s _ _ h
    obtain ⟨_, rfl⟩ := runM_tick_inv q s s2 u h1
    obtain ⟨x, s3, h3, h4⟩ := runM_bind_inv _ _ q _ _ _ h2
    obtain ⟨⟨t, rfl⟩, hx⟩ := hE E e q _ x s3 hq hc h3
    obtain ⟨rfl, rfl⟩ := snd_pure_inv _ _ _ _ _ h4
    exact ⟨⟨t, rfl⟩, .let_ hx⟩
  | var_ n ty e =>
    simp only [cleanSelfS] at hc
    unfold execStmtD at h
    obtain ⟨u, s2, h1, h2⟩ := runM_bind_inv _ _ q s _ _ h
    obtain ⟨_, rfl⟩ := runM_tick_inv q s s2 u h1
    obtain ⟨x, s3, h3, h4⟩ := runM_bind_inv _ _ q _ _ _ h2
    obtain ⟨⟨t, rfl⟩, hx⟩ := hE E e q _ x s3 hq hc h3
    obtain ⟨rfl, rfl⟩ := snd_pure_inv _ _ _ _ _ h4
    exact ⟨⟨t, rfl⟩, .var_ hx⟩
  | declare n ty =>
    unfold execStmtD at h
    obtain ⟨u, s2, h1, h2⟩ := runM_bind_inv _ _ q s _ _ h
    obtain ⟨_, rfl⟩ := runM_tick_inv q s s2 u h1
    obtain ⟨rfl, rfl⟩ := snd_pure_inv _ _ _ _ _ h2
    exact ⟨⟨_, rfl⟩, .declare⟩
  | assign ts =>
    simp only [cleanSelfS] at hc
    unfold execStmtD at h
    obtain ⟨u, s2, h1, h2⟩ := runM_bind_inv _ _ q s _ _ h
    obtain ⟨_, rfl⟩ := runM_tick_inv q s s2 u h1
    obtain ⟨vs, s3, h3, h4⟩ := runM_bind_inv _ _ q _ _ _ h2
    obtain ⟨⟨t, rfl⟩, hx⟩ := snds_PF_of W fd N d hE E ts q _ vs s3 hq hc h3
    obtain ⟨E', s4, h5, h6⟩ := runM_bind_inv _ _ q _ _ _ h4
    obtain ⟨rfl, rfl, hall⟩ := snd_foldlM_assign_inv q vs E _ E' s4 h5
    obtain ⟨rfl, rfl⟩ := snd_pure_inv _ _ _ _ _ h6
    exact ⟨⟨t, rfl⟩, .assign hx hall⟩
  | if_ c tb eb =>
    simp only [cleanSelfS, Bool.and_eq_true] at hc
    obtain ⟨⟨hcc, hct⟩, hce⟩ := hc
    obtain ⟨d', hd, _, cv, s2, h1, h2⟩ := if_inv _ _ _ _ _ q s fl s1 h
    cases hd
    obtain ⟨⟨t1, rfl⟩, hx⟩ := hE E c q _ cv s2 hq hcc h1
    rcases h2 with ⟨rfl, h3⟩ | ⟨rfl, h3⟩
    · obtain ⟨fl0, rfl, ⟨t, rfl⟩, hb⟩ := hSc E E tb q _ fl s1 hq hct h3
      exact ⟨⟨t, rfl⟩, .if_t hx hb⟩
    · obtain ⟨fl0, rfl, ⟨t, rfl⟩, hb⟩ := hSc E E eb q _ fl s1 hq hce h3
      exact ⟨⟨t, rfl⟩, .if_f hx hb⟩
  | match_ scrut ty arms dflt =>
    rw [cleanSelfS.eq_def] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨hcs, hca⟩, hcd⟩ := hc
    unfold execStmtD at h
    obtain ⟨u, s2, h1, h2⟩ := runM_bind_inv _ _ q s _ _ h
    obtain ⟨_, rfl⟩ := runM_tick_inv q s s2 u h1
    obtain ⟨v, s3, h3, h4⟩ := runM_bind_inv _ _ q _ _ _ h2
    obtain ⟨⟨t1, rfl⟩, hx⟩ := hE E scrut q _ v s3 hq hcs h3
    obtain ⟨⟨c, fs⟩, s4, h5, h6⟩ := runM_bind_inv _ _ q _ _ _ h4
    obtain ⟨hct, rfl⟩ := snd_ctorOf_inv _ _ _ _ _ h5
    dsimp only at h6
    split at h6
    · rename_i c' binds body hfind
      obtain ⟨E', s5, h7, h8⟩ := runM_bind_inv _ _ q _ _ _ h6
      obtain ⟨hba, rfl⟩ := snd_bindArms_inv q c fs binds E _ E' s5 h7
      have hcb := snds_findArm_clean W fd.name c c' binds body arms hca hfind
      obtain ⟨fl0, rfl, ⟨t, rfl⟩, hb⟩ := hSc E E' body q _ fl s1 hq hcb h8
      exact ⟨⟨t, rfl⟩, .match_arm hx hct hfind hba hb⟩
    · rename_i hfind
      cases dflt with
      | some b =>
        obtain ⟨fl0, rfl, ⟨t, rfl⟩, hb⟩ := hSc E E b q _ fl s1 hq hcd h6
        exact ⟨⟨t, rfl⟩, .match_dflt hx hct hfind hb⟩
      | none => exact (snd_throw_not_ok _ _ _ _ h6).elim
  | loop body =>
    simp only [cleanSelfS] at hc
    unfold execStmtD at h
    obtain ⟨ht, hx⟩ := hL E body q s fl s1 hq hc h
    exact ⟨ht, .loop hx⟩
  | continue_ =>
    unfold execStmtD at h
    obtain ⟨rfl, rfl⟩ := snd_pure_inv _ _ _ _ _ h
    exact ⟨⟨_, rfl⟩, .cont⟩
  | return_ e =>
    simp only [cleanSelfS] at hc
    obtain ⟨d', x, hd, h1, rfl⟩ := return_inv _ _ _ q s fl s1 h
    cases hd
    obtain ⟨ht, hx⟩ := hE E e q s x s1 hq hc h1
    exact ⟨ht, .ret hx⟩
  | unreachable_ =>
    unfold execStmtD at h
    exact (snd_throw_not_ok _ _ _ _ h).elim

theorem snds_PS_zero (W : Prim → Bool) (fd : FnDecl) (N : Nat) : snds_PS W fd N 0 := by
  intro E st q s fl s1 _ _ h
  exact (depthExhausted_not_ok q s fl s1 (by unfold execStmtD at h; exact h)).elim

theorem snds_PB_zero (W : Prim → Bool) (fd : FnDecl) (N : Nat) : snds_PB W fd N 0 := by
  intro E bl q s fl s1 _ _ h
  cases bl with
  | nil => rw [exec_nil] at h; cases h; exact ⟨⟨_, rfl⟩, .bnil⟩
  | cons st rest =>
    obtain ⟨d', hd, _⟩ := execBlock_cons_inv _ _ _ _ q s fl s1 h
    cases hd

theorem snds_PLp_zero (W : Prim → Bool) (fd : FnDecl) (N : Nat) : snds_PLp W fd N 0 := by
  intro E body q s fl s1 _ _ h
  exact (depthExhausted_not_ok q s fl s1 (by unfold runLoopD at h; exact h)).elim

theorem snds_PSc_zero (W : Prim → Bool) (fd : FnDecl) (N : Nat) : snds_PSc W fd N 0 := by
  intro outer inner b q s fl' s1 _ _ h
  obtain ⟨d', fl, hd, _⟩ := scoped_inv _ _ _ _ q s fl' s1 h
  cases hd

/-- Every part at depth `d`, when the calls of `fd` below `d` are `Rec` derivations of level `N`. -/
theorem snds_parts (W : Prim → Bool) (hW : ∀ op, W op = true → PrimPure op) (fd : FnDecl)
    (N : Nat) : ∀ d, (∀ k, k < d → snds_CallOK fd N k) →
    snds_PE W fd N d ∧ snds_PS W fd N d ∧ snds_PB W fd N d ∧ snds_PLp W fd N d ∧ snds_PSc W fd N d
  | 0, _ => ⟨snds_PE_zero W fd N, snds_PS_zero W fd N, snds_PB_zero W fd N, snds_PLp_zero W fd N,
      snds_PSc_zero W fd N⟩
  | d + 1, hC =>
    have ⟨hE, hS, hB, hL, hSc⟩ := snds_parts W hW fd N d (fun k hk => hC k (by omega))
    ⟨snds_PE_succ W hW fd N d hE (hC d (by omega)), snds_PS_succ W fd N d hE hSc hL,
      snds_PB_succ W fd N d hS hB, snds_PLp_succ W fd N d hSc hL, snds_PSc_succ W fd N d hB⟩

/-- A call at depth `d` that returns is a `Rec` derivation of level `d`. -/
theorem snds_call (W : Prim → Bool) (hW : ∀ op, W op = true → PrimPure op) (fd : FnDecl)
    (hb : cleanSelfB W fd.name fd.body = true) : ∀ d, snds_CallOK fd d d := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro q s vs v s1 hq h
    obtain ⟨d', rfl, _, hlen, h1⟩ := callFn_inv _ _ _ q s v s1 h
    obtain ⟨d'', v0, rfl, h2, rfl⟩ := runBody_inv _ _ _ _ q _ v s1 h1
    have hC : ∀ k, k < d'' → snds_CallOK fd (d'' + 1) k := fun k hk =>
      snds_callOK_mono fd k (d'' + 1) k (by omega) (ih k (by omega))
    obtain ⟨-, -, hB, -, -⟩ := snds_parts W hW fd (d'' + 1) d'' hC
    obtain ⟨⟨t, rfl⟩, hx⟩ := hB _ fd.body q _ _ s1 hq hb h2
    exact ⟨v0, hx, rfl, hlen.symm, ⟨t, rfl⟩⟩

theorem rec_of_run (W : Prim → Bool) (hW : ∀ op, W op = true → PrimPure op) (fd : FnDecl)
    (hb : cleanSelfB W fd.name fd.body = true) : ∀ (d : Nat) (q : Program) (s : EvalState)
    (vs : List Val) (v : Val) (s1 : EvalState), q.fns[fd.name]? = some fd →
    runM (callFnD d fd vs) q s = .ok (v, s1) →
    ∃ n w, Rec q.layouts fd n vs w ∧ v = coerce fd.ret w ∧ vs.length = fd.params.length ∧
      ∃ t, s1 = { s with fuel := t } := by
  intro d q s vs v s1 hq h
  obtain ⟨w, hw, h2⟩ := snds_call W hW fd hb d q s vs v s1 hq h
  exact ⟨d, w, hw, h2⟩

end Correctness.Passes.UR
