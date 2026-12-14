import Correctness.Passes.UnrecurseBase
import Correctness.Passes.UnrecurseDD

/-!
# Unrecurse: helpers of the loop simulation

Facts the simulation of the rewritten loop (`UnrecurseSim.lean`) uses about the original
function's code: code with only self calls and no self call is call-free (`sa_cleanB`), the
names a statement adds to the environment (`sa_keys_next`), environments with no `undef`
(`EnvDD`) where the code declares nothing, and the coercion of the function's result.
-/

namespace Correctness.Passes.UR

open Leanto.IR Leanto.IR.Eval Correctness.Eval Correctness.Passes

/-! ## Code with no self call is call-free -/

theorem sa_ss_shift (f : Lean.Name) : ∀ (b : List Stmt) (n : Nat),
    selfCallsStmts f b n = (selfCallsStmts f b 0).map (n + ·)
  | [], n => by simp [selfCallsStmts]
  | s :: b, n => by
    simp only [selfCallsStmts]
    cases selfCallsStmt f s with
    | none => rfl
    | some k =>
      simp only
      rw [sa_ss_shift f b (n + k), sa_ss_shift f b (0 + k), Option.map_map]
      congr 1; funext x; simp [Function.comp, Nat.add_assoc]

theorem sa_arms_shift (f : Lean.Name) : ∀ (arms : List Arm) (n : Nat),
    selfCallsArms f arms n = (selfCallsArms f arms 0).map (n + ·)
  | [], n => by simp [selfCallsArms]
  | .mk _ _ b :: arms, n => by
    simp only [selfCallsArms]
    cases selfCallsBlock f b with
    | none => rfl
    | some k =>
      simp only
      rw [sa_arms_shift f arms (n + k), sa_arms_shift f arms (0 + k), Option.map_map]
      congr 1; funext x; simp [Function.comp, Nat.add_assoc]

theorem sa_ss_cons {f : Lean.Name} {s : Stmt} {b : List Stmt} {m : Nat} :
    selfCallsStmts f (s :: b) 0 = some m ↔
      ∃ k j, selfCallsStmt f s = some k ∧ selfCallsStmts f b 0 = some j ∧ m = k + j := by
  simp only [selfCallsStmts]
  cases selfCallsStmt f s with
  | none => simp
  | some k =>
    simp only [Option.some.injEq, exists_and_left, exists_eq_left']
    rw [sa_ss_shift f b (0 + k)]
    cases selfCallsStmts f b 0 <;> simp [eq_comm]

theorem sa_arms_cons {f : Lean.Name} {k0 : String} {bs : List (String × String)} {b : List Stmt}
    {arms : List Arm} {m : Nat} :
    selfCallsArms f (.mk k0 bs b :: arms) 0 = some m ↔
      ∃ k j, selfCallsBlock f b = some k ∧ selfCallsArms f arms 0 = some j ∧ m = k + j := by
  simp only [selfCallsArms]
  cases selfCallsBlock f b with
  | none => simp
  | some k =>
    simp only [Option.some.injEq, exists_and_left, exists_eq_left']
    rw [sa_arms_shift f arms (0 + k)]
    cases selfCallsArms f arms 0 <;> simp [eq_comm]

theorem sa_bind_some {α β : Type} {o : Option α} {g : α → Option β} {b : β}
    (h : (o >>= g) = some b) : ∃ a, o = some a ∧ g a = some b := by
  cases o with
  | none => simp at h
  | some a => exact ⟨a, rfl, h⟩

mutual
theorem sa_cleanE (f : Lean.Name) : ∀ (e : Expr), selfE f e = true →
    selfCallsExpr f e = some 0 → cleanE (fun _ => true) e = true
  | .var _, _, _ => rfl
  | .lit _, _, _ => rfl
  | .call g as, h1, h2 => by
    simp only [selfE, Bool.and_eq_true, beq_iff_eq] at h1
    obtain ⟨n, _, hn⟩ := slf_call_cnt h2
    simp [h1.1] at hn
  | .prim op as, h1, h2 => by
    simp only [selfE] at h1
    simp only [cleanE, Bool.true_or, Bool.true_and]
    exact sa_cleanEs f as h1 (slf_prim_cnt h2)
  | .apply _ _, h1, _ => by simp [selfE] at h1
  | .field e _, h1, h2 => by
    simp only [selfE] at h1
    simp only [selfCallsExpr] at h2
    exact sa_cleanE f e h1 h2
  | .construct _ _ as, h1, h2 => by
    simp only [selfE] at h1
    simp only [selfCallsExpr] at h2
    exact sa_cleanFs f as h1 h2
  | .lambda _ _ _, h1, _ => by simp [selfE] at h1

theorem sa_cleanEs (f : Lean.Name) : ∀ (as : List Expr), selfEs f as = true →
    selfCallsExprs f as 0 = some 0 → cleanEs (fun _ => true) as = true
  | [], _, _ => rfl
  | a :: as, h1, h2 => by
    simp only [selfEs, Bool.and_eq_true] at h1
    obtain ⟨k, j, hk, hj, hkj⟩ := slf_es_cons.1 h2
    have hk0 : k = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hk0 hj0
    simp only [cleanEs, sa_cleanE f a h1.1 hk, sa_cleanEs f as h1.2 hj, Bool.and_self]

theorem sa_cleanFs (f : Lean.Name) : ∀ (as : List (String × Expr)), selfFs f as = true →
    selfCallsFields f as 0 = some 0 → cleanFs (fun _ => true) as = true
  | [], _, _ => rfl
  | (n, a) :: as, h1, h2 => by
    simp only [selfFs, Bool.and_eq_true] at h1
    obtain ⟨k, j, hk, hj, hkj⟩ := slf_fs_cons.1 h2
    have hk0 : k = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hk0 hj0
    simp only [cleanFs, sa_cleanE f a h1.1 hk, sa_cleanFs f as h1.2 hj, Bool.and_self]
end

mutual
theorem sa_cleanS (f : Lean.Name) : ∀ (s : Stmt), selfS f s = true →
    selfCallsStmt f s = some 0 → cleanS (fun _ => true) s = true
  | .let_ _ _ e, h1, h2 => by
    simp only [selfS] at h1; simp only [selfCallsStmt] at h2
    exact sa_cleanE f e h1 h2
  | .var_ _ _ e, h1, h2 => by
    simp only [selfS] at h1; simp only [selfCallsStmt] at h2
    exact sa_cleanE f e h1 h2
  | .return_ e, h1, h2 => by
    simp only [selfS] at h1; simp only [selfCallsStmt] at h2
    exact sa_cleanE f e h1 h2
  | .declare _ _, _, _ => rfl
  | .continue_, _, _ => rfl
  | .unreachable_, _, _ => rfl
  | .assign ts, h1, h2 => by
    simp only [selfS] at h1; simp only [selfCallsStmt] at h2
    exact sa_cleanFs f ts h1 h2
  | .loop b, h1, h2 => by
    simp only [selfS] at h1; simp only [selfCallsStmt] at h2
    exact sa_cleanB f b h1 h2
  | .if_ c t e, h1, h2 => by
    simp only [selfS, Bool.and_eq_true] at h1
    simp only [selfCallsStmt] at h2
    obtain ⟨a, ha, h2⟩ := sa_bind_some h2
    obtain ⟨b, hb, h2⟩ := sa_bind_some h2
    obtain ⟨d, hd, h2⟩ := sa_bind_some h2
    simp only [pure, Option.some.injEq] at h2
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    have hd0 : d = 0 := by omega
    subst ha0 hb0 hd0
    simp only [cleanS, sa_cleanE f c h1.1.1 ha, sa_cleanB f t h1.1.2 hb, sa_cleanB f e h1.2 hd,
      Bool.and_self]
  | .match_ sc _ arms none, h1, h2 => by
    simp only [selfS, Bool.and_eq_true, Bool.and_true] at h1
    simp only [selfCallsStmt] at h2
    obtain ⟨a, ha, h2⟩ := sa_bind_some h2
    obtain ⟨b, hb, h2⟩ := sa_bind_some h2
    rw [sa_arms_shift f arms a] at hb
    cases harms : selfCallsArms f arms 0 with
    | none => rw [harms] at hb; cases hb
    | some b0 =>
      rw [harms] at hb
      simp only [Option.map_some, Option.some.injEq] at hb
      simp only [pure, Option.some.injEq] at h2
      have ha0 : a = 0 := by omega
      have hb0 : b0 = 0 := by omega
      subst ha0 hb0
      simp only [cleanS, sa_cleanE f sc h1.1 ha, sa_cleanArms f arms h1.2 harms, Bool.and_self]
  | .match_ sc _ arms (some bl), h1, h2 => by
    simp only [selfS, Bool.and_eq_true] at h1
    simp only [selfCallsStmt] at h2
    obtain ⟨a, ha, h2⟩ := sa_bind_some h2
    obtain ⟨b, hb, h2⟩ := sa_bind_some h2
    rw [sa_arms_shift f arms a] at hb
    cases harms : selfCallsArms f arms 0 with
    | none => rw [harms] at hb; cases hb
    | some b0 =>
      rw [harms] at hb
      simp only [Option.map_some, Option.some.injEq] at hb
      cases hbl : selfCallsBlock f bl with
      | none => rw [hbl] at h2; cases h2
      | some k =>
        rw [hbl] at h2
        simp only [Functor.map, Option.map_some, Option.some.injEq] at h2
        have ha0 : a = 0 := by omega
        have hb0 : b0 = 0 := by omega
        have hk0 : k = 0 := by omega
        subst ha0 hb0 hk0
        simp only [cleanS, sa_cleanE f sc h1.1.1 ha, sa_cleanArms f arms h1.1.2 harms,
          sa_cleanB f bl h1.2 hbl, Bool.and_self]

theorem sa_cleanB (f : Lean.Name) : ∀ (b : List Stmt), selfB f b = true →
    selfCallsBlock f b = some 0 → cleanB (fun _ => true) b = true
  | [], _, _ => rfl
  | s :: b, h1, h2 => by
    simp only [selfB, Bool.and_eq_true] at h1
    simp only [selfCallsBlock] at h2
    obtain ⟨k, j, hk, hj, hkj⟩ := sa_ss_cons.1 h2
    have hk0 : k = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hk0 hj0
    simp only [cleanB, sa_cleanS f s h1.1 hk, sa_cleanB f b h1.2 (by simpa [selfCallsBlock] using hj), Bool.and_self]

theorem sa_cleanArms (f : Lean.Name) : ∀ (arms : List Arm), selfArms f arms = true →
    selfCallsArms f arms 0 = some 0 → cleanArms (fun _ => true) arms = true
  | [], _, _ => rfl
  | .mk _ _ b :: arms, h1, h2 => by
    simp only [selfArms, Bool.and_eq_true] at h1
    obtain ⟨k, j, hk, hj, hkj⟩ := sa_arms_cons.1 h2
    have hk0 : k = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hk0 hj0
    simp only [cleanArms, sa_cleanB f b h1.1 hk, sa_cleanArms f arms h1.2 hj, Bool.and_self]
end

/-! ## The names a statement adds -/

theorem sa_keys_assignAll : ∀ (vs : List (String × Val)) (E : Env), keys (assignAll E vs) = keys E
  | [], _ => rfl
  | nv :: vs, E => by
    show keys (assignAll (assignVar.go nv.1 nv.2 E) vs) = keys E
    rw [sa_keys_assignAll vs]; unfold keys; exact assignGo_keys _ _ _

theorem sa_len_drop_le (E1 : Env) (E : Env) :
    (E1.drop (E1.length - E.length)).length ≤ E.length := by
  rw [List.length_drop]; omega

theorem sa_kP_nil {kP : List String} {E E1 : Env} (hk : keys E1 = kP ++ keys E)
    (hl : E1.length ≤ E.length) : kP = [] := by
  have := congrArg List.length hk
  simp only [keys, List.length_map, List.length_append] at this
  cases kP with
  | nil => rfl
  | cons _ _ => simp at this; omega

theorem sa_trim_next {E E1 : Env} {fl : Flow} (h : trimFlow E fl = .next E1) :
    E1.length ≤ E.length := by
  cases fl with
  | next e => simp only [trimFlow, Flow.next.injEq] at h; subst h; rw [List.length_drop]; omega
  | cont e => simp [trimFlow] at h
  | ret v => simp [trimFlow] at h

theorem sa_kP_one {kP : List String} {n : String} {x : Val} {E : Env}
    (hk : keys ((n, x) :: E) = kP ++ keys E) : kP = [n] := by
  have h : [n] ++ keys E = kP ++ keys E := by simpa [keys] using hk
  exact (List.append_cancel_right h).symm

/-- A statement that goes on adds exactly the names it binds (`bindsOf`) in front. -/
theorem sa_keys_stmt {lay : Layouts} {E E1 : Env} {s : Stmt} (h : Ex lay (.s E s) (.fl (.next E1)))
    (hlf : loopFreeS s = true) : ∀ kP, keys E1 = kP ++ keys E → kP = bindsOf s := by
  intro kP hk
  generalize hg : G.s E s = g at h
  generalize ho : O.fl (.next E1) = o at h
  cases h with
  | let_ =>
    cases hg; cases ho
    exact sa_kP_one hk
  | var_ =>
    cases hg; cases ho
    exact sa_kP_one hk
  | declare =>
    cases hg; cases ho
    exact sa_kP_one hk
  | assign =>
    cases hg; cases ho
    rw [sa_keys_assignAll] at hk
    have : kP = [] := sa_kP_nil hk.symm.symm (by simp)
    subst this; rfl
  | if_t _ _ =>
    cases hg
    simp only [O.fl.injEq] at ho
    exact (sa_kP_nil hk (sa_trim_next ho.symm)).trans rfl
  | if_f _ _ =>
    cases hg
    simp only [O.fl.injEq] at ho
    exact (sa_kP_nil hk (sa_trim_next ho.symm)).trans rfl
  | match_arm _ _ _ _ _ =>
    cases hg
    simp only [O.fl.injEq] at ho
    exact (sa_kP_nil hk (sa_trim_next ho.symm)).trans rfl
  | match_dflt _ _ _ _ =>
    cases hg
    simp only [O.fl.injEq] at ho
    exact (sa_kP_nil hk (sa_trim_next ho.symm)).trans rfl
  | loop _ => cases hg; simp [loopFreeS] at hlf
  | cont => cases hg; cases ho
  | ret _ => cases hg; cases ho
  | _ => cases hg

/-! ## Environments with no `undef` -/

mutual
/-- No `declare` (not looking into closures): every name is bound to a value. -/
def noDeclB : List Stmt → Bool
  | [] => true
  | s :: rest => noDeclS s && noDeclB rest

def noDeclS : Stmt → Bool
  | .declare _ _ => false
  | .if_ _ t e => noDeclB t && noDeclB e
  | .match_ _ _ arms d => noDeclArms arms && (match d with | some b => noDeclB b | none => true)
  | .loop b => noDeclB b
  | _ => true

def noDeclArms : List Arm → Bool
  | [] => true
  | .mk _ _ b :: arms => noDeclB b && noDeclArms arms
end

/-- A flow whose values have no `undef`. -/
def FlowDD : Flow → Prop
  | .ret v => DD v
  | .next E | .cont E => EnvDD E

def sa_DDM : G → O → Prop
  | .s E st, .fl fl => EnvDD E → noDeclS st = true → FlowDD fl
  | .b E bl, .fl fl => EnvDD E → noDeclB bl = true → FlowDD fl
  | .lp E bl, .fl fl => EnvDD E → noDeclB bl = true → FlowDD fl
  | _, _ => True

theorem sa_envDU {E : Env} (h : EnvDD E) : EnvDU E := fun p hp => .inl (h p hp)

theorem sa_dd_cons {E : Env} {n : String} {x : Val} (hx : DD x) (hE : EnvDD E) :
    EnvDD ((n, x) :: E) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact hx
  · exact hE p hp

theorem sa_dd_drop {E : Env} (k : Nat) (hE : EnvDD E) : EnvDD (E.drop k) :=
  fun p hp => hE p (List.mem_of_mem_drop hp)

theorem sa_dd_go (n : String) {v : Val} (hv : DD v) : ∀ {E : Env}, EnvDD E →
    EnvDD (assignVar.go n v E)
  | [], _ => by rw [assignGo_nil]; exact fun _ h => by simp at h
  | (k, w) :: E, hE => by
    rw [assignGo_cons]
    have hE' : EnvDD E := fun p hp => hE p (List.mem_cons_of_mem _ hp)
    split
    · exact sa_dd_cons hv hE'
    · exact sa_dd_cons (hE _ List.mem_cons_self) (sa_dd_go n hv hE')

theorem sa_dd_assignAll : ∀ (vs : List (String × Val)) {E : Env}, EnvDD E → (∀ p ∈ vs, DD p.2) →
    EnvDD (assignAll E vs)
  | [], _, hE, _ => hE
  | nv :: vs, _, hE, hv => by
    show EnvDD (assignAll (assignVar.go nv.1 nv.2 _) vs)
    exact sa_dd_assignAll vs (sa_dd_go _ (hv nv List.mem_cons_self) hE)
      (fun p hp => hv p (List.mem_cons_of_mem _ hp))

theorem sa_dd_bindArms (fs : List (String × Val)) (hfs : ∀ p ∈ fs, DD p.2) :
    ∀ (bs : List (String × String)) (E E' : Env), EnvDD E → bindArms fs bs E = some E' → EnvDD E'
  | [], E, E', hE, h => by simp only [bindArms, Option.some.injEq] at h; subst h; exact hE
  | (f, l) :: bs, E, E', hE, h => by
    simp only [bindArms] at h
    split at h
    · rename_i v hv
      exact sa_dd_bindArms fs hfs bs _ E' (sa_dd_cons (hfs _ (ddv_lookup_mem hv)) hE) h
    · cases h

theorem sa_dd_trim {fl : Flow} (E0 : Env) (h : FlowDD fl) : FlowDD (trimFlow E0 fl) := by
  cases fl <;> simp only [trimFlow, FlowDD] at h ⊢ <;> first | exact h | exact sa_dd_drop _ h

theorem sa_arm_noDecl {cc c' : String} {bs : List (String × String)} {b : List Stmt} :
    ∀ {arms : List Arm}, noDeclArms arms = true → findArm arms cc = some (.mk c' bs b) →
      noDeclB b = true
  | [], _, h => by simp [findArm] at h
  | .mk k bs0 b0 :: arms, hl, hf => by
    simp only [noDeclArms, Bool.and_eq_true] at hl
    simp only [findArm, List.find?_cons] at hf
    split at hf
    · cases hf; exact hl.1
    · exact sa_arm_noDecl hl.2 hf

/-- Code that declares nothing, run from an environment with no `undef`, leaves none. -/
theorem sa_dd {lay : Layouts} {g : G} {o : O} (h : Ex lay g o) : sa_DDM g o := by
  induction h with
  | let_ he _ => intro hE _; exact sa_dd_cons (coerce_DD _ _ ((ex_dd he) (sa_envDU hE))) hE
  | var_ he _ => intro hE _; exact sa_dd_cons (coerce_DD _ _ ((ex_dd he) (sa_envDU hE))) hE
  | declare => intro _ hn; simp [noDeclS] at hn
  | assign hf _ _ => intro hE _; exact sa_dd_assignAll _ hE ((ex_dd hf) (sa_envDU hE))
  | if_t _ _ _ i2 =>
    intro hE hn; simp only [noDeclS, Bool.and_eq_true] at hn; exact sa_dd_trim _ (i2 hE hn.1)
  | if_f _ _ _ i2 =>
    intro hE hn; simp only [noDeclS, Bool.and_eq_true] at hn; exact sa_dd_trim _ (i2 hE hn.2)
  | @match_arm E sc ty arms d v cc c' fs binds body E' fl hsc hc hfind hb _ _ i2 =>
    intro hE hn
    have hn' : noDeclArms arms = true := by
      cases d <;> simp only [noDeclS, Bool.and_eq_true, Bool.and_true] at hn <;>
        first | exact hn | exact hn.1
    exact sa_dd_trim _ (i2 (sa_dd_bindArms _ (ddv_ctorOf ((ex_dd hsc) (sa_envDU hE)) hc) _ _ _ hE hb)
      (sa_arm_noDecl hn' hfind))
  | match_dflt _ _ _ _ _ i2 =>
    intro hE hn; simp only [noDeclS, Bool.and_eq_true] at hn; exact sa_dd_trim _ (i2 hE hn.2)
  | loop _ i => intro hE hn; simp only [noDeclS] at hn; exact i hE hn
  | cont => intro hE _; exact hE
  | ret he _ => intro hE _; exact (ex_dd he) (sa_envDU hE)
  | bnil => intro hE _; exact hE
  | bnext _ _ i1 i2 =>
    intro hE hn; simp only [noDeclB, Bool.and_eq_true] at hn; exact i2 (i1 hE hn.1) hn.2
  | bstop _ _ i => intro hE hn; simp only [noDeclB, Bool.and_eq_true] at hn; exact i hE hn.1
  | @lp_ret E0 _ _ _ _ ht i =>
    intro hE hn
    have := sa_dd_trim E0 (i hE hn)
    rw [ht] at this; exact this
  | @lp_next E0 _ _ _ _ _ ht _ i1 i2 =>
    intro hE hn
    apply i2 _ hn
    have := sa_dd_trim E0 (i1 hE hn)
    rcases ht with ht | ht <;> rw [ht] at this <;> exact this
  | _ => trivial

/-! ## The result's coercion -/

/-- What the frames owe does not see the coercion of the value they start from. -/
theorem sa_unw_coerce {lay : Layouts} {τ : Ty} {sites : List Site} {x R : Val} {Fs : List Frame}
    (hx : x ≠ .undef) (h : UnwRel lay τ sites (coerce τ x) Fs R) : UnwRel lay τ sites x Fs R := by
  cases h with
  | nil _ hc => exact .nil hx (by rw [← hc, coerce_idem])
  | cons _ hst hex hrest => exact .cons hx hst (by rw [coerce_idem] at hex; exact hex) hrest

/-! ## Call sites -/

/-- The statements a site can be, with the expression holding the call. -/
theorem sa_site_shape {f : Lean.Name} {s : Stmt} {e : Expr} {rebuild : Expr → Stmt}
    (h : siteExpr? f s = some (e, rebuild)) : selfCallsExpr f e = some 1 ∧
      ((s = .return_ e ∧ rebuild = .return_) ∨
       (∃ n t, s = .let_ n t e ∧ rebuild = .let_ n t) ∨
       (∃ n t, s = .var_ n t e ∧ rebuild = .var_ n t) ∨
       (∃ n, s = .assign [(n, e)] ∧ rebuild = fun e => .assign [(n, e)])) := by
  unfold siteExpr? at h
  split at h
  · split at h
    · rename_i e0 hc; cases h; exact ⟨by simpa using hc, .inl ⟨rfl, rfl⟩⟩
    · cases h
  · split at h
    · rename_i n t e0 hc; cases h; exact ⟨by simpa using hc, .inr (.inl ⟨n, t, rfl, rfl⟩)⟩
    · cases h
  · split at h
    · rename_i n t e0 hc; cases h; exact ⟨by simpa using hc, .inr (.inr (.inl ⟨n, t, rfl, rfl⟩))⟩
    · cases h
  · split at h
    · rename_i n e0 hc; cases h; exact ⟨by simpa using hc, .inr (.inr (.inr ⟨n, rfl, rfl⟩))⟩
    · cases h
  · cases h

/-- A tail call: the hole is the whole expression. -/
theorem sa_hole_var {f : Lean.Name} {rv : String} {e : Expr} {args : List Expr}
    (h : holeSelf f rv e = (.var rv, some args)) : e = .call f args := by
  cases e with
  | call g as =>
    by_cases hg : g = f
    · subst hg; simp [holeSelf] at h; rw [h]
    · have : (g == f) = false := beq_false_of_ne hg
      simp only [holeSelf, this, Bool.false_eq_true, ite_false] at h
      cases h
  | prim _ _ => simp only [holeSelf] at h; cases h
  | apply _ _ => simp only [holeSelf] at h; cases h
  | field _ _ => simp only [holeSelf] at h; cases h
  | construct _ _ _ => simp only [holeSelf] at h; cases h
  | var _ => simp [holeSelf] at h
  | lit _ => simp [holeSelf] at h
  | lambda _ _ _ => simp [holeSelf] at h

/-- What the hole and the call's arguments read and call. -/
def sa_HoleOk (f : Lean.Name) (rv : String) (rx : List String) (sx : Bool) (rx' : List String)
    (sx' : Bool) (a : Option (List Expr)) : Prop :=
  (∀ x ∈ rx', x = rv ∨ x ∈ rx) ∧ (∀ args, a = some args → ∀ x ∈ refsEs args, x ∈ rx) ∧
  (sx = true → sx' = true ∧ ∀ args, a = some args → selfEs f args = true)

mutual
theorem sa_hole_e (f : Lean.Name) (rv : String) : ∀ (e e' : Expr) (a : Option (List Expr)),
    holeSelf f rv e = (e', a) → sa_HoleOk f rv (refsE e) (selfE f e) (refsE e') (selfE f e') a
  | .call g as, e', a, h => by
    by_cases hg : g = f
    · subst hg
      simp only [holeSelf, beq_self_eq_true, ite_true, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨fun x hx => by simp [refsE] at hx; exact .inl hx, fun args ha x hx => ?_, fun hs => ?_⟩
      · cases ha; exact hx
      · simp only [selfE, beq_self_eq_true, Bool.true_and] at hs
        exact ⟨rfl, fun args ha => by cases ha; exact hs⟩
    · have hb : (g == f) = false := beq_false_of_ne hg
      cases hh : holesOf f rv as with
      | mk as' found =>
        simp only [holeSelf, hb, Bool.false_eq_true, ite_false, hh, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨h1, h2, h3⟩ := sa_hole_es f rv as as' found hh
        refine ⟨fun x hx => by simpa [refsE] using h1 x (by simpa [refsE] using hx), h2, fun hs => ?_⟩
        simp [selfE, hb] at hs
  | .prim op as, e', a, h => by
    cases hh : holesOf f rv as with
    | mk as' found =>
      simp only [holeSelf, hh, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨h1, h2, h3⟩ := sa_hole_es f rv as as' found hh
      exact ⟨fun x hx => h1 x hx, h2, fun hs => h3 hs⟩
  | .apply g as, e', a, h => by
    cases hg : holeSelf f rv g with
    | mk g' f1 =>
      cases hh : holesOf f rv as with
      | mk as' f2 =>
        simp only [holeSelf, hg, hh, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨a1, b1, _⟩ := sa_hole_e f rv g g' f1 hg
        obtain ⟨a2, b2, _⟩ := sa_hole_es f rv as as' f2 hh
        refine ⟨fun x hx => ?_, fun args ha x hx => ?_, fun hs => by simp [selfE] at hs⟩
        · simp only [refsE, List.mem_append] at hx ⊢
          rcases hx with hx | hx
          · rcases a1 x hx with h | h
            · exact .inl h
            · exact .inr (.inl h)
          · rcases a2 x hx with h | h
            · exact .inl h
            · exact .inr (.inr h)
        · simp only [refsE, List.mem_append]
          cases f1 with
          | some l =>
            have e1 : (some l <|> f2) = some l := rfl
            rw [e1] at ha; cases ha; exact .inl (b1 _ rfl x hx)
          | none =>
            have e1 : (none <|> f2) = f2 := rfl
            rw [e1] at ha; exact .inr (b2 _ ha x hx)
  | .field e0 x0, e', a, h => by
    cases hh : holeSelf f rv e0 with
    | mk e1 found =>
      simp only [holeSelf, hh, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact sa_hole_e f rv e0 e1 found hh
  | .construct t c0 as, e', a, h => by
    cases hh : holeFields f rv as with
    | mk as' found =>
      simp only [holeSelf, hh, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact sa_hole_fs f rv as as' found hh
  | .var _, e', a, h => by
    simp only [holeSelf, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun x hx => .inr hx, (fun _ ha => by cases ha), fun hs => ⟨hs, fun _ ha => by cases ha⟩⟩
  | .lit _, e', a, h => by
    simp only [holeSelf, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun x hx => .inr hx, (fun _ ha => by cases ha), fun hs => ⟨hs, fun _ ha => by cases ha⟩⟩
  | .lambda _ _ _, e', a, h => by
    simp only [holeSelf, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun x hx => .inr hx, (fun _ ha => by cases ha), fun hs => ⟨hs, fun _ ha => by cases ha⟩⟩

theorem sa_hole_es (f : Lean.Name) (rv : String) : ∀ (as as' : List Expr) (a : Option (List Expr)),
    holesOf f rv as = (as', a) → sa_HoleOk f rv (refsEs as) (selfEs f as) (refsEs as') (selfEs f as') a
  | [], as', a, h => by
    simp only [holesOf, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun x hx => .inr hx, (fun _ ha => by cases ha), fun hs => ⟨hs, fun _ ha => by cases ha⟩⟩
  | e :: as, as', a, h => by
    cases he : holeSelf f rv e with
    | mk e1 found =>
      obtain ⟨a1, b1, c1⟩ := sa_hole_e f rv e e1 found he
      cases found with
      | some args0 =>
        simp only [holesOf, he, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨fun x hx => ?_, fun args ha x hx => ?_, fun hs => ?_⟩
        · simp only [refsEs, List.mem_append] at hx ⊢
          rcases hx with hx | hx
          · rcases a1 x hx with h | h
            · exact .inl h
            · exact .inr (.inl h)
          · exact .inr (.inr hx)
        · simp only [refsEs, List.mem_append]; exact .inl (b1 args ha x hx)
        · simp only [selfEs, Bool.and_eq_true] at hs ⊢
          obtain ⟨c2, c3⟩ := c1 hs.1
          exact ⟨⟨c2, hs.2⟩, c3⟩
      | none =>
        cases hh : holesOf f rv as with
        | mk as2 f2 =>
          simp only [holesOf, he, hh, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨a2, b2, c2⟩ := sa_hole_es f rv as as2 f2 hh
          refine ⟨fun x hx => ?_, fun args ha x hx => ?_, fun hs => ?_⟩
          · simp only [refsEs, List.mem_append] at hx ⊢
            rcases hx with hx | hx
            · rcases a1 x hx with h | h
              · exact .inl h
              · exact .inr (.inl h)
            · rcases a2 x hx with h | h
              · exact .inl h
              · exact .inr (.inr h)
          · simp only [refsEs, List.mem_append]; exact .inr (b2 args ha x hx)
          · simp only [selfEs, Bool.and_eq_true] at hs ⊢
            exact ⟨⟨(c1 hs.1).1, (c2 hs.2).1⟩, (c2 hs.2).2⟩

theorem sa_hole_fs (f : Lean.Name) (rv : String) : ∀ (as as' : List (String × Expr))
    (a : Option (List Expr)), holeFields f rv as = (as', a) →
    sa_HoleOk f rv (refsFs as) (selfFs f as) (refsFs as') (selfFs f as') a
  | [], as', a, h => by
    simp only [holeFields, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun x hx => .inr hx, (fun _ ha => by cases ha), fun hs => ⟨hs, fun _ ha => by cases ha⟩⟩
  | (n, e) :: as, as', a, h => by
    cases he : holeSelf f rv e with
    | mk e1 found =>
      obtain ⟨a1, b1, c1⟩ := sa_hole_e f rv e e1 found he
      cases found with
      | some args0 =>
        simp only [holeFields, he, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨fun x hx => ?_, fun args ha x hx => ?_, fun hs => ?_⟩
        · simp only [refsFs, List.mem_append] at hx ⊢
          rcases hx with hx | hx
          · rcases a1 x hx with h | h
            · exact .inl h
            · exact .inr (.inl h)
          · exact .inr (.inr hx)
        · simp only [refsFs, List.mem_append]; exact .inl (b1 args ha x hx)
        · simp only [selfFs, Bool.and_eq_true] at hs ⊢
          obtain ⟨c2, c3⟩ := c1 hs.1
          exact ⟨⟨c2, hs.2⟩, c3⟩
      | none =>
        cases hh : holeFields f rv as with
        | mk as2 f2 =>
          simp only [holeFields, he, hh, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨a2, b2, c2⟩ := sa_hole_fs f rv as as2 f2 hh
          refine ⟨fun x hx => ?_, fun args ha x hx => ?_, fun hs => ?_⟩
          · simp only [refsFs, List.mem_append] at hx ⊢
            rcases hx with hx | hx
            · rcases a1 x hx with h | h
              · exact .inl h
              · exact .inr (.inl h)
            · rcases a2 x hx with h | h
              · exact .inl h
              · exact .inr (.inr h)
          · simp only [refsFs, List.mem_append]; exact .inr (b2 args ha x hx)
          · simp only [selfFs, Bool.and_eq_true] at hs ⊢
            exact ⟨⟨(c1 hs.1).1, (c2 hs.2).1⟩, (c2 hs.2).2⟩
end

end Correctness.Passes.UR
