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

end Correctness.Passes.UR
