import Correctness.Passes.UnrecurseExec

/-!
# Unrecurse: renaming and extra bindings

`ren_sim`: a derivation of a block in `E` gives one of the block renamed by `r` in any `U`
that agrees with `E` on the names of `S` (renamed: `LkRel`), when the names the block binds
are in `S`, new and distinct, and every name it reads or assigns is in `S` or bound nowhere
it could be read. With `r = id` it inserts or reorders bindings the block does not use (the
machine's variables); with an injective `r` it renames (the unwinding copies of a
continuation). The keys stay distinct, and a name of `U` that is no image of `S` keeps its
value (`Junk`).
-/

namespace Correctness.Passes.UR

open Leanto.IR Leanto.IR.Eval Correctness.Eval Correctness.Passes

/-! ## Lookups -/

theorem ren_lookup_none (y : String) : ∀ (A : Env), A.lookup y = none ↔ y ∉ keys A
  | [] => by simp [keys, List.lookup]
  | (k, w) :: A => by
    by_cases h : y = k
    · subst h; simp [keys, List.lookup]
    · rw [lookup_ne _ _ h, ren_lookup_none y A]
      simp [keys, h]

theorem ren_lookup_app (y : String) : ∀ (A B : Env), y ∉ keys A → (A ++ B).lookup y = B.lookup y
  | [], _, _ => rfl
  | (k, w) :: A, B, h => by
    have hk : y ≠ k := fun e => h (by simp [keys, e])
    rw [List.cons_append, lookup_ne _ _ hk]
    exact ren_lookup_app y A B (fun hm => h (by simp [keys] at hm ⊢; exact Or.inr hm))

theorem ren_lookup_go (n : String) (v : Val) (y : String) : ∀ (A : Env),
    (assignVar.go n v A).lookup y = if y = n then (A.lookup n).map (fun _ => v) else A.lookup y
  | [] => by simp [assignGo_nil, List.lookup]
  | (k, w) :: A => by
    rw [assignGo_cons]
    by_cases hk : k = n
    · subst hk
      by_cases hy : y = k
      · subst hy; simp
      · simp [lookup_ne _ _ hy, hy]
    · have hb : (k == n) = false := beq_false_of_ne hk
      simp only [hb, Bool.false_eq_true, ite_false]
      by_cases hy : y = k
      · subst hy
        have : y ≠ n := hk
        simp [this]
      · rw [lookup_ne _ _ hy, ren_lookup_go n v y A]
        by_cases hyn : y = n
        · subst hyn; simp [lookup_ne _ _ (Ne.symm hk)]
        · simp [hyn, lookup_ne _ _ hy]

theorem ren_keys_go (n : String) (v : Val) (A : Env) : keys (assignVar.go n v A) = keys A := by
  unfold keys; exact assignGo_keys n v A

theorem ren_split : ∀ (kP K : List String) (E1 : Env), keys E1 = kP ++ K →
    ∃ T D, E1 = T ++ D ∧ keys T = kP ∧ keys D = K ∧ E1.drop (E1.length - K.length) = D
  | [], K, E1, h => ⟨[], E1, rfl, rfl, by simpa using h, by
      have : E1.length = K.length := by
        have := congrArg List.length h; simpa [keys] using this
      simp [this]⟩
  | x :: kP, K, [], h => by simp [keys] at h
  | x :: kP, K, (k, w) :: E1, h => by
    simp only [keys, List.map_cons, List.cons_append, List.cons.injEq] at h
    obtain ⟨T, D, h1, h2, h3, h4⟩ := ren_split kP K E1 h.2
    refine ⟨(k, w) :: T, D, by simp [h1], by simp [keys] at h2 ⊢; exact ⟨h.1, h2⟩, h3, ?_⟩
    have hl : E1.length = kP.length + K.length := by
      have := congrArg List.length h.2; simpa using this
    have : ((k, w) :: E1).length - K.length = (E1.length - K.length) + 1 := by
      simp only [List.length_cons]; omega
    rw [this, List.drop_succ_cons, h4]

/-! ## The relation of a run's environments -/

/-- `E1` (resp. `U1`) is `E` (resp. `U`) with names bound in front (names of `B`, renamed by
`r` in `U1`) and values changed, and the two agree on the names of `S`. -/
def ren_Rel (r : String → String) (S : String → Bool) (B : List String) (E U E1 U1 : Env) : Prop :=
  LkRel r S E1 U1 ∧ (keys E1).Nodup ∧ (keys U1).Nodup ∧ Junk r S U U1 ∧
  ∃ kP : List String, keys E1 = kP ++ keys E ∧ keys U1 = kP.map r ++ keys U ∧ ∀ x ∈ kP, x ∈ B

def ren_FR (r : String → String) (S : String → Bool) (B : List String) (E U : Env) :
    Flow → Flow → Prop
  | .ret v, .ret w => v = w
  | .next E1, .next U1 => ren_Rel r S B E U E1 U1
  | .cont E1, .cont U1 => ren_Rel r S B E U E1 U1
  | _, _ => False

theorem ren_FR_FlRel {r S B E U} : ∀ {fl fl'}, ren_FR r S B E U fl fl' → FlRel r S U fl fl'
  | .ret _, .ret _, h => h
  | .next _, .next _, h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  | .cont _, .cont _, h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  | .ret _, .next _, h | .ret _, .cont _, h | .next _, .ret _, h | .next _, .cont _, h
  | .cont _, .ret _, h | .cont _, .next _, h => h.elim

theorem ren_Rel_refl {r S B E U} (hl : LkRel r S E U) (hE : (keys E).Nodup) (hU : (keys U).Nodup) :
    ren_Rel r S B E U E U :=
  ⟨hl, hE, hU, fun _ _ => rfl, [], by simp, by simp, by simp⟩

theorem ren_Rel_mono {r S B B' E U E1 U1} (hs : ∀ x ∈ B, x ∈ B') (h : ren_Rel r S B E U E1 U1) :
    ren_Rel r S B' E U E1 U1 := by
  obtain ⟨a, b, c, d, kP, e, f, g⟩ := h
  exact ⟨a, b, c, d, kP, e, f, fun x hx => hs x (g x hx)⟩

theorem ren_FR_mono {r S B B' E U} (hs : ∀ x ∈ B, x ∈ B') : ∀ {fl fl'},
    ren_FR r S B E U fl fl' → ren_FR r S B' E U fl fl'
  | .ret _, .ret _, h => h
  | .next _, .next _, h => ren_Rel_mono hs h
  | .cont _, .cont _, h => ren_Rel_mono hs h
  | .ret _, .next _, h | .ret _, .cont _, h | .next _, .ret _, h | .next _, .cont _, h
  | .cont _, .ret _, h | .cont _, .next _, h => h.elim

theorem ren_Rel_trans {r S B1 B2 E U E1 U1 E2 U2} (h1 : ren_Rel r S B1 E U E1 U1)
    (h2 : ren_Rel r S B2 E1 U1 E2 U2) : ren_Rel r S (B2 ++ B1) E U E2 U2 := by
  obtain ⟨_, _, _, j1, kP1, e1, f1, g1⟩ := h1
  obtain ⟨a, b, c, j2, kP2, e2, f2, g2⟩ := h2
  refine ⟨a, b, c, fun k hk => (j2 k hk).trans (j1 k hk), kP2 ++ kP1, ?_, ?_, ?_⟩
  · rw [e2, e1, List.append_assoc]
  · rw [f2, f1, List.map_append, List.append_assoc]
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_append_left _ (g2 x hx)
    · exact List.mem_append_right _ (g1 x hx)

theorem ren_FR_trans {r S B1 B2 E U E1 U1} (h1 : ren_Rel r S B1 E U E1 U1) : ∀ {fl fl'},
    ren_FR r S B2 E1 U1 fl fl' → ren_FR r S (B2 ++ B1) E U fl fl'
  | .ret _, .ret _, h => h
  | .next _, .next _, h => ren_Rel_trans h1 h
  | .cont _, .cont _, h => ren_Rel_trans h1 h
  | .ret _, .next _, h | .ret _, .cont _, h | .next _, .ret _, h | .next _, .cont _, h
  | .cont _, .ret _, h | .cont _, .next _, h => h.elim

theorem ren_Rel_prepend {r S B E U E1 U1} {n : String} (v : Val)
    (hinj : ∀ x y, S x = true → S y = true → r x = r y → x = y)
    (h : ren_Rel r S B E U E1 U1) (hn : S n = true) (hnk : n ∉ keys E1) :
    ren_Rel r S (n :: B) E U ((n, v) :: E1) ((r n, v) :: U1) := by
  obtain ⟨hl, hE, hU, j, kP, e, f, g⟩ := h
  have hrn : r n ∉ keys U1 := by
    rw [← ren_lookup_none, hl n hn, ren_lookup_none]; exact hnk
  refine ⟨?_, ?_, ?_, ?_, n :: kP, ?_, ?_, ?_⟩
  · intro y hy
    by_cases hyn : y = n
    · subst hyn; simp
    · have : r y ≠ r n := fun h => hyn (hinj _ _ hy hn h)
      rw [lookup_ne _ _ this, lookup_ne _ _ hyn]; exact hl y hy
  · simp only [keys, List.map_cons, List.nodup_cons]; exact ⟨hnk, hE⟩
  · simp only [keys, List.map_cons, List.nodup_cons]; exact ⟨hrn, hU⟩
  · intro k hk
    have : k ≠ r n := fun h => hk n hn h.symm
    rw [lookup_ne _ _ this]; exact j k hk
  · simp only [keys, List.map_cons] at e ⊢; rw [e]; rfl
  · simp only [keys, List.map_cons] at f ⊢; rw [f]; rfl
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (g x hx)

theorem ren_Rel_assign {r S B E U E1 U1} {n : String} (v : Val)
    (hinj : ∀ x y, S x = true → S y = true → r x = r y → x = y)
    (h : ren_Rel r S B E U E1 U1) (hn : S n = true) :
    ren_Rel r S B E U (assignVar.go n v E1) (assignVar.go (r n) v U1) := by
  obtain ⟨hl, hE, hU, j, kP, e, f, g⟩ := h
  refine ⟨?_, by rw [ren_keys_go]; exact hE, by rw [ren_keys_go]; exact hU, ?_, kP,
    by rw [ren_keys_go]; exact e, by rw [ren_keys_go]; exact f, g⟩
  · intro y hy
    rw [ren_lookup_go, ren_lookup_go]
    by_cases hyn : y = n
    · subst hyn; simp [hl y hy]
    · have : r y ≠ r n := fun h => hyn (hinj _ _ hy hn h)
      simp [hyn, this, hl y hy]
  · intro k hk
    have : k ≠ r n := fun h => hk n hn h.symm
    rw [ren_lookup_go]; simp [this, j k hk]

theorem ren_Rel_assignAll {r S B E U}
    (hinj : ∀ x y, S x = true → S y = true → r x = r y → x = y) : ∀ (vs : List (String × Val))
    (E1 U1 : Env), ren_Rel r S B E U E1 U1 → (∀ nv ∈ vs, S nv.1 = true) →
    ren_Rel r S B E U (assignAll E1 vs) (assignAll U1 (vs.map fun p => (r p.1, p.2)))
  | [], _, _, h, _ => h
  | nv :: vs, E1, U1, h, hs => by
    have h1 := ren_Rel_assign nv.2 hinj h (hs nv List.mem_cons_self)
    exact ren_Rel_assignAll hinj vs _ _ h1 (fun p hp => hs p (List.mem_cons_of_mem _ hp))

theorem ren_Rel_trim {r S B E U E1 U1}
    (hinj : ∀ x y, S x = true → S y = true → r x = r y → x = y)
    (h : ren_Rel r S B E U E1 U1) (hl0 : LkRel r S E U) (hB : ∀ x ∈ B, S x = true) :
    ren_Rel r S [] E U (E1.drop (E1.length - E.length)) (U1.drop (U1.length - U.length)) := by
  obtain ⟨hl, hE, hU, j, kP, e, f, g⟩ := h
  obtain ⟨T, D, rfl, hT, hD, hdrop⟩ := ren_split kP (keys E) E1 e
  obtain ⟨TU, DU, rfl, hTU, hDU, hdropU⟩ := ren_split (kP.map r) (keys U) U1 f
  have lE : (keys E).length = E.length := by simp [keys]
  have lU : (keys U).length = U.length := by simp [keys]
  rw [lE] at hdrop; rw [lU] at hdropU
  rw [hdrop, hdropU]
  have hS : ∀ x ∈ kP, S x = true := fun x hx => hB x (g x hx)
  have hdisj : ∀ y ∈ kP, y ∉ keys E := by
    rw [e] at hE
    intro y hy hy'
    exact (List.nodup_append.mp hE).2.2 y hy y hy' rfl
  have hDn : (keys D).Nodup := by
    rw [hD]; rw [e] at hE; exact (List.nodup_append.mp hE).2.1
  have hDUn : (keys DU).Nodup := by
    rw [hDU]; rw [f] at hU; exact (List.nodup_append.mp hU).2.1
  have himg : ∀ y, S y = true → r y ∈ kP.map r → y ∈ kP := by
    intro y hy hm
    obtain ⟨x, hx, hxy⟩ := List.mem_map.mp hm
    rw [hinj x y (hS x hx) hy hxy] at hx; exact hx
  refine ⟨?_, hDn, hDUn, ?_, [], by simp [hD], by simp [hDU], by simp⟩
  · intro y hy
    have h1 := hl y hy
    by_cases hyP : y ∈ kP
    · have hyE := hdisj y hyP
      have h2 : D.lookup y = none := by rw [ren_lookup_none, hD]; exact hyE
      have h3 : U.lookup (r y) = none := by rw [hl0 y hy, ren_lookup_none]; exact hyE
      rw [h2, ren_lookup_none, hDU, ← ren_lookup_none, h3]
    · have hyT : y ∉ keys T := by rw [hT]; exact hyP
      have hyTU : r y ∉ keys TU := by rw [hTU]; exact fun hm => hyP (himg y hy hm)
      rw [ren_lookup_app _ _ _ hyT, ren_lookup_app _ _ _ hyTU] at h1
      exact h1
  · intro k hk
    have hkT : k ∉ keys TU := by
      rw [hTU]; intro hm
      obtain ⟨x, hx, hxk⟩ := List.mem_map.mp hm
      exact hk x (hS x hx) hxk
    rw [← ren_lookup_app _ _ _ hkT]; exact j k hk

theorem ren_FR_trim {r S B E U}
    (hinj : ∀ x y, S x = true → S y = true → r x = r y → x = y)
    (hl0 : LkRel r S E U) (hB : ∀ x ∈ B, S x = true) : ∀ {fl fl'},
    ren_FR r S B E U fl fl' → ren_FR r S [] E U (trimFlow E fl) (trimFlow U fl')
  | .ret _, .ret _, h => h
  | .next _, .next _, h => ren_Rel_trim hinj h hl0 hB
  | .cont _, .cont _, h => ren_Rel_trim hinj h hl0 hB
  | .ret _, .next _, h | .ret _, .cont _, h | .next _, .ret _, h | .next _, .cont _, h
  | .cont _, .ret _, h | .cont _, .next _, h => h.elim

theorem ren_Rel_nil {r S E U E1 U1} (h : ren_Rel r S [] E U E1 U1) :
    keys E1 = keys E ∧ keys U1 = keys U := by
  obtain ⟨_, _, _, _, kP, e, f, g⟩ := h
  have : kP = [] := List.eq_nil_iff_forall_not_mem.mpr (fun x hx => by simpa using g x hx)
  subst this; exact ⟨e, f⟩

/-! ## Preconditions -/

/-- What the simulation of a statement, block or loop body asks: `B` its binders, `R` the
names it reads or assigns. -/
def ren_Pre (r : String → String) (S : String → Bool) (E U : Env) (B R : List String) : Prop :=
  LkRel r S E U ∧ (keys E).Nodup ∧ (keys U).Nodup ∧ (∀ x ∈ B, S x = true ∧ x ∉ keys E) ∧
  B.Nodup ∧ (∀ x ∈ R, S x = true ∨ (x ∉ keys E ∧ x ∉ B))

theorem ren_Pre_sub {r S E U B R B' R'} (h : ren_Pre r S E U B R) (hB : B'.Sublist B)
    (hR : ∀ x ∈ R', x ∈ R) : ren_Pre r S E U B' R' := by
  obtain ⟨a, b, c, d, e, f⟩ := h
  refine ⟨a, b, c, fun x hx => d x (hB.subset hx), e.sublist hB, fun x hx => ?_⟩
  rcases f x (hR x hx) with h | ⟨h1, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, fun h => h2 (hB.subset h)⟩

theorem ren_Pre_e {r S E U B R} (h : ren_Pre r S E U B R) {R' : List String}
    (hR : ∀ x ∈ R', x ∈ R) : ∀ y ∈ R', S y = true ∨ y ∉ keys E := by
  intro y hy
  rcases h.2.2.2.2.2 y (hR y hy) with h | h
  · exact Or.inl h
  · exact Or.inr h.1

/-- After a part of a block, the precondition of the next part. -/
theorem ren_Pre_next {r S E U E1 U1 B1 B R} (h : ren_Pre r S E U B R)
    (hr : ren_Rel r S B1 E U E1 U1) {B2 R2 : List String} (hB2 : B2.Sublist B)
    (hR2 : ∀ x ∈ R2, x ∈ R) (hB1 : ∀ x ∈ B1, x ∈ B) (hdis : ∀ x ∈ B1, x ∉ B2) :
    ren_Pre r S E1 U1 B2 R2 := by
  obtain ⟨_, _, _, hb, hn, hrf⟩ := h
  obtain ⟨hl, hE, hU, _, kP, e, _, g⟩ := hr
  refine ⟨hl, hE, hU, fun x hx => ⟨(hb x (hB2.subset hx)).1, ?_⟩, hn.sublist hB2, fun x hx => ?_⟩
  · rw [e]; intro hm
    rcases List.mem_append.mp hm with hm | hm
    · exact hdis x (g x hm) hx
    · exact (hb x (hB2.subset hx)).2 hm
  · rcases hrf x (hR2 x hx) with h | ⟨h1, h2⟩
    · exact Or.inl h
    · refine Or.inr ⟨?_, fun h => h2 (hB2.subset h)⟩
      rw [e]; intro hm
      rcases List.mem_append.mp hm with hm | hm
      · exact h2 (hB1 x (g x hm))
      · exact h1 hm

/-! ## Syntax -/

theorem ren_exprs_length (r : String → String) : ∀ (as : List Expr), (renameExprs r as).length = as.length
  | [] => rfl
  | _ :: as => by simp [renameExprs, ren_exprs_length r as]

theorem ren_strict (r : String → String) {op : Prim} {as : List Expr} (h : Strict op as) :
    Strict op (renameExprs r as) := by
  unfold Strict at *; rw [ren_exprs_length]; exact h

theorem ren_targets {lay : Layouts} (r : String → String) (U : Env) :
    ∀ (ts : List (String × Expr)) (vs : List (String × Val)),
    Ex lay (.f U (renameFields r ts)) (.fs vs) →
    Ex lay (.f U (renameTargets r ts)) (.fs (vs.map fun p => (r p.1, p.2))) ∧
      vs.map (·.1) = ts.map (·.1)
  | [], vs, h => by
    change Ex lay (.f U []) (.fs vs) at h
    cases h; exact ⟨Ex.fnil, rfl⟩
  | (n, e) :: ts, vs, h => by
    change Ex lay (.f U ((n, renameExpr r e) :: renameFields r ts)) (.fs vs) at h
    cases h with
    | fcons ha hs =>
      obtain ⟨h1, h2⟩ := ren_targets r U ts _ hs
      exact ⟨Ex.fcons ha h1, by simp [h2]⟩

def ren_arm (r : String → String) : Arm → Arm
  | .mk c bs b => .mk c (bs.map fun (f, l) => (f, r l)) (renameBlock r b)

theorem ren_findArm (r : String → String) (c : String) : ∀ (arms : List Arm),
    findArm (renameArms r arms) c = (findArm arms c).map (ren_arm r)
  | [] => rfl
  | .mk c0 bs b :: arms => by
    have ih := ren_findArm r c arms
    simp only [findArm, renameArms, List.find?_cons] at ih ⊢
    split <;> simp_all [ren_arm]

theorem ren_arm_sub : ∀ (arms : List Arm) {c c' : String} {bs : List (String × String)}
    {b : List Stmt}, findArm arms c = some (.mk c' bs b) →
    (bs.map (·.2) ++ bindersB b).Sublist (bindersArms arms) ∧ (∀ x ∈ refsB b, x ∈ refsArms arms)
  | [], _, _, _, _, h => by simp [findArm] at h
  | .mk c0 bs0 b0 :: arms, c, c', bs, b, h => by
    simp only [findArm, List.find?_cons] at h
    split at h
    · cases h
      refine ⟨?_, fun x hx => ?_⟩
      · simp only [bindersArms]; exact List.sublist_append_left _ _
      · simp only [refsArms]; exact List.mem_append_left _ hx
    · obtain ⟨h1, h2⟩ := ren_arm_sub arms h
      refine ⟨?_, fun x hx => ?_⟩
      · simp only [bindersArms]; exact h1.trans (List.sublist_append_right _ _)
      · simp only [refsArms]; exact List.mem_append_right _ (h2 x hx)

theorem ren_bind {r S B E U} (hinj : ∀ x y, S x = true → S y = true → r x = r y → x = y)
    (fs : List (String × Val)) : ∀ (bs : List (String × String)) (E1 U1 E' : Env),
    ren_Rel r S B E U E1 U1 → (∀ x ∈ bs.map (·.2), S x = true ∧ x ∉ keys E1) →
    (bs.map (·.2)).Nodup → bindArms fs bs E1 = some E' →
    ∃ U', bindArms fs (bs.map fun (f, l) => (f, r l)) U1 = some U' ∧
      ren_Rel r S (bs.map (·.2) ++ B) E U E' U'
  | [], E1, U1, E', h, _, _, hb => by
    simp only [bindArms, Option.some.injEq] at hb; subst hb
    exact ⟨U1, rfl, h⟩
  | (f, l) :: bs, E1, U1, E', h, hS, hn, hb => by
    simp only [bindArms] at hb
    split at hb
    · rename_i v hv
      simp only [List.map_cons, List.mem_cons, forall_eq_or_imp, List.nodup_cons] at hS hn
      have h1 := ren_Rel_prepend v hinj h hS.1.1 hS.1.2
      obtain ⟨U', hU', hr⟩ := ren_bind hinj fs bs _ _ _ h1 (fun x hx => ⟨(hS.2 x hx).1, by
        simp only [keys, List.map_cons, List.mem_cons, not_or]
        exact ⟨fun e => hn.1 (e ▸ hx), (hS.2 x hx).2⟩⟩) hn.2 hb
      refine ⟨U', ?_, ren_Rel_mono (fun x hx => ?_) hr⟩
      · simp only [List.map_cons, bindArms, hv]; exact hU'
      · simp only [List.mem_append, List.mem_cons, List.map_cons] at hx ⊢
        rcases hx with h | h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
    · simp at hb

theorem ren_match_binders (sc : Expr) (ty : Ty) (arms : List Arm) (d : Option (List Stmt)) :
    (bindersArms arms).Sublist (bindersS (.match_ sc ty arms d)) := by
  cases d <;> simp [bindersS]

theorem ren_match_refs (sc : Expr) (ty : Ty) (arms : List Arm) (d : Option (List Stmt))
    (x : String) (h : x ∈ refsE sc ∨ x ∈ refsArms arms) : x ∈ refsS (.match_ sc ty arms d) := by
  cases d <;> simp [refsS] <;> rcases h with h | h <;> simp [h]

theorem ren_match_stmt (r : String → String) (sc : Expr) (ty : Ty) (arms : List Arm)
    (d : Option (List Stmt)) : renameStmt r (.match_ sc ty arms d) =
      .match_ (renameExpr r sc) ty (renameArms r arms) (d.map (renameBlock r)) := by
  cases d <;> rfl

/-! ## The simulation -/

def ren_Mot (r : String → String) (S : String → Bool) (lay : Layouts) : G → O → Prop
  | .e E x, .v v => ∀ U, LkRel r S E U → (∀ y ∈ refsE x, S y = true ∨ y ∉ keys E) →
      Ex lay (.e U (renameExpr r x)) (.v v)
  | .l E xs, .vs vs => ∀ U, LkRel r S E U → (∀ y ∈ refsEs xs, S y = true ∨ y ∉ keys E) →
      Ex lay (.l U (renameExprs r xs)) (.vs vs)
  | .f E xs, .fs vs => ∀ U, LkRel r S E U → (∀ y ∈ refsFs xs, S y = true ∨ y ∉ keys E) →
      Ex lay (.f U (renameFields r xs)) (.fs vs)
  | .s E st, .fl fl => ∀ U, ren_Pre r S E U (bindersS st) (refsS st) →
      ∃ fl', Ex lay (.s U (renameStmt r st)) (.fl fl') ∧ ren_FR r S (bindersS st) E U fl fl'
  | .b E bl, .fl fl => ∀ U, ren_Pre r S E U (bindersB bl) (refsB bl) →
      ∃ fl', Ex lay (.b U (renameBlock r bl)) (.fl fl') ∧ ren_FR r S (bindersB bl) E U fl fl'
  | .lp E body, .fl fl => (∃ v, fl = .ret v) ∧ ∀ U, ren_Pre r S E U (bindersB body) (refsB body) →
      Ex lay (.lp U (renameBlock r body)) (.fl fl)
  | _, _ => True

theorem ren_aux (r : String → String) (S : String → Bool) {lay : Layouts}
    (hinj : ∀ x y, S x = true → S y = true → r x = r y → x = y) {g : G} {o : O}
    (h : Ex lay g o) : ren_Mot r S lay g o := by
  induction h with
  | @var E n v hl hv =>
    intro U hU hR
    refine Ex.var ?_ hv
    rcases hR n (by simp [refsE]) with hS | hn
    · rw [hU n hS, hl]
    · exact absurd ((ren_lookup_none n E).mpr hn) (by rw [hl]; simp)
  | lit => intro U _ _; exact Ex.lit
  | @prim E op as xs x hs _ hp hd ih =>
    intro U hU hR
    exact Ex.prim (ren_strict r hs) (ih U hU (by simpa [refsE] using hR)) hp hd
  | @and_t E a b v _ _ ih1 ih2 =>
    intro U hU hR
    exact Ex.and_t (ih1 U hU fun y hy => hR y (by simp [refsE, refsEs, hy]))
      (ih2 U hU fun y hy => hR y (by simp [refsE, refsEs, hy]))
  | @and_f E a b _ ih1 =>
    intro U hU hR
    exact Ex.and_f (ih1 U hU fun y hy => hR y (by simp [refsE, refsEs, hy]))
  | @or_t E a b _ ih1 =>
    intro U hU hR
    exact Ex.or_t (ih1 U hU fun y hy => hR y (by simp [refsE, refsEs, hy]))
  | @or_f E a b v _ _ ih1 ih2 =>
    intro U hU hR
    exact Ex.or_f (ih1 U hU fun y hy => hR y (by simp [refsE, refsEs, hy]))
      (ih2 U hU fun y hy => hR y (by simp [refsE, refsEs, hy]))
  | @field E e f v w _ hf ih =>
    intro U hU hR
    exact Ex.field (ih U hU (by simpa [refsE] using hR)) hf
  | @construct E ty c as vs _ ih =>
    intro U hU hR
    exact Ex.construct (ih U hU (by simpa [refsE] using hR))
  | lnil => intro U _ _; exact Ex.lnil
  | @lcons E a as x xs _ _ ih1 ih2 =>
    intro U hU hR
    exact Ex.lcons (ih1 U hU fun y hy => hR y (by simp [refsEs, hy]))
      (ih2 U hU fun y hy => hR y (by simp [refsEs, hy]))
  | fnil => intro U _ _; exact Ex.fnil
  | @fcons E n a as x xs _ _ ih1 ih2 =>
    intro U hU hR
    exact Ex.fcons (ih1 U hU fun y hy => hR y (by simp [refsFs, hy]))
      (ih2 U hU fun y hy => hR y (by simp [refsFs, hy]))
  | @let_ E n t e x _ ih =>
    intro U hP
    have hn := hP.2.2.2.1 n (by simp [bindersS])
    refine ⟨_, Ex.let_ (ih U hP.1 (ren_Pre_e hP (by simp [refsS]))), ?_⟩
    have := ren_Rel_prepend (B := []) (coerce t x) hinj (ren_Rel_refl hP.1 hP.2.1 hP.2.2.1) hn.1 hn.2
    exact ren_Rel_mono (by simp [bindersS]) this
  | @var_ E n t e x _ ih =>
    intro U hP
    have hn := hP.2.2.2.1 n (by simp [bindersS])
    refine ⟨_, Ex.var_ (ih U hP.1 (ren_Pre_e hP (by simp [refsS]))), ?_⟩
    have := ren_Rel_prepend (B := []) (coerce t x) hinj (ren_Rel_refl hP.1 hP.2.1 hP.2.2.1) hn.1 hn.2
    exact ren_Rel_mono (by simp [bindersS]) this
  | @declare E n t =>
    intro U hP
    have hn := hP.2.2.2.1 n (by simp [bindersS])
    refine ⟨_, Ex.declare, ?_⟩
    have := ren_Rel_prepend (B := []) .undef hinj (ren_Rel_refl hP.1 hP.2.1 hP.2.2.1) hn.1 hn.2
    exact ren_Rel_mono (by simp [bindersS]) this
  | @assign E ts vs hf hmem ih =>
    intro U hP
    obtain ⟨hl, hE, hU, _, _, hR⟩ := hP
    have hf' := ih U hl (fun y hy => by
      rcases hR y (by simp [refsS, hy]) with h | h
      · exact Or.inl h
      · exact Or.inr h.1)
    obtain ⟨ht, hnames⟩ := ren_targets r U ts vs hf'
    have hS : ∀ nv ∈ vs, S nv.1 = true := by
      intro nv hnv
      have h1 : nv.1 ∈ ts.map (·.1) := by rw [← hnames]; exact List.mem_map_of_mem hnv
      rcases hR nv.1 (by simp only [refsS]; exact List.mem_append_left _ h1) with h | h
      · exact h
      · exact absurd (hmem nv hnv) h.1
    refine ⟨_, Ex.assign ht ?_, ?_⟩
    · intro nv' hnv'
      obtain ⟨nv, hnv, rfl⟩ := List.mem_map.mp hnv'
      show r nv.1 ∈ keys U
      refine Classical.byContradiction fun hn => ?_
      have h1 := (ren_lookup_none _ U).mpr hn
      rw [hl nv.1 (hS nv hnv), ren_lookup_none] at h1
      exact h1 (by simpa [keys] using hmem nv hnv)
    · exact ren_Rel_assignAll hinj vs E U (ren_Rel_refl hl hE hU) hS
  | @if_t E c t e fl _ _ ihc ihb =>
    intro U hP
    obtain ⟨fl', hb', hfr⟩ := ihb U (ren_Pre_sub hP (by simp [bindersS])
      (fun x hx => by simp [refsS, hx]))
    refine ⟨_, Ex.if_t (ihc U hP.1 (ren_Pre_e hP (fun x hx => by simp [refsS, hx]))) hb', ?_⟩
    exact ren_FR_mono (by simp) (ren_FR_trim hinj hP.1
      (fun x hx => (hP.2.2.2.1 x (by simp [bindersS, hx])).1) hfr)
  | @if_f E c t e fl _ _ ihc ihb =>
    intro U hP
    obtain ⟨fl', hb', hfr⟩ := ihb U (ren_Pre_sub hP (by simp [bindersS])
      (fun x hx => by simp [refsS, hx]))
    refine ⟨_, Ex.if_f (ihc U hP.1 (ren_Pre_e hP (fun x hx => by simp [refsS, hx]))) hb', ?_⟩
    exact ren_FR_mono (by simp) (ren_FR_trim hinj hP.1
      (fun x hx => (hP.2.2.2.1 x (by simp [bindersS, hx])).1) hfr)
  | @match_arm E sc ty arms d v c c' fs binds body E' fl _ hctor hfind hbind _ ihsc ihbody =>
    intro U hP
    obtain ⟨hsub, hrsub⟩ := ren_arm_sub arms hfind
    have hsubS : (binds.map (·.2) ++ bindersB body).Sublist (bindersS (.match_ sc ty arms d)) :=
      hsub.trans (ren_match_binders sc ty arms d)
    have hnd := hP.2.2.2.2.1.sublist hsubS
    obtain ⟨U', hbind', hrel⟩ := ren_bind (B := []) hinj fs binds E U E'
      (ren_Rel_refl hP.1 hP.2.1 hP.2.2.1)
      (fun x hx => hP.2.2.2.1 x (hsubS.subset (List.mem_append_left _ hx)))
      (List.nodup_append.mp hnd).1 hbind
    have hRs : ∀ x ∈ refsB body, x ∈ refsS (.match_ sc ty arms d) := by
      intro x hx; exact ren_match_refs sc ty arms d x (Or.inr (hrsub x hx))
    have hPb : ren_Pre r S E' U' (bindersB body) (refsB body) :=
      ren_Pre_next hP hrel ((List.sublist_append_right _ _).trans hsubS) hRs
        (fun x hx => by
          simp only [List.append_nil] at hx
          exact hsubS.subset (List.mem_append_left _ hx))
        (fun x hx hx' => by
          simp only [List.append_nil] at hx
          exact (List.nodup_append.mp hnd).2.2 x hx x hx' rfl)
    obtain ⟨fl', hb', hfr⟩ := ihbody U' hPb
    have hfind' : findArm (renameArms r arms) c =
        some (.mk c' (binds.map fun (f, l) => (f, r l)) (renameBlock r body)) := by
      rw [ren_findArm, hfind]; rfl
    rw [ren_match_stmt]
    refine ⟨_, Ex.match_arm (ihsc U hP.1 (ren_Pre_e hP (fun x hx =>
      ren_match_refs sc ty arms d x (Or.inl hx))))
      hctor hfind' hbind' hb', ?_⟩
    have h2 := ren_FR_trans hrel hfr
    exact ren_FR_mono (by simp) (ren_FR_trim hinj hP.1 (fun x hx => (hP.2.2.2.1 x
      (hsubS.subset (by simp only [List.append_nil, List.mem_append] at hx ⊢; exact hx.symm))).1) h2)
  | @match_dflt E sc ty arms b v c fs fl _ hctor hfind _ ihsc ihb =>
    intro U hP
    obtain ⟨fl', hb', hfr⟩ := ihb U (ren_Pre_sub hP (by simp [bindersS])
      (fun x hx => by simp [refsS, hx]))
    have hfind' : findArm (renameArms r arms) c = none := by rw [ren_findArm, hfind]; rfl
    refine ⟨_, Ex.match_dflt (ihsc U hP.1 (ren_Pre_e hP (fun x hx => by simp [refsS, hx])))
      hctor hfind' hb', ?_⟩
    exact ren_FR_mono (by simp) (ren_FR_trim hinj hP.1
      (fun x hx => (hP.2.2.2.1 x (by simp [bindersS, hx])).1) hfr)
  | @loop E body fl _ ih =>
    intro U hP
    obtain ⟨⟨v, rfl⟩, ih2⟩ := ih
    exact ⟨_, Ex.loop (ih2 U (ren_Pre_sub hP (by simp [bindersS]) (fun x hx => by
      simpa [refsS] using hx))), rfl⟩
  | @cont E =>
    intro U hP
    exact ⟨_, Ex.cont, ren_Rel_refl hP.1 hP.2.1 hP.2.2.1⟩
  | @ret E e x _ ih =>
    intro U hP
    exact ⟨_, Ex.ret (ih U hP.1 (ren_Pre_e hP (fun y hy => by simpa [refsS] using hy))), rfl⟩
  | @bnil E =>
    intro U hP
    exact ⟨_, Ex.bnil, ren_Rel_refl hP.1 hP.2.1 hP.2.2.1⟩
  | @bnext E E' st rest fl _ _ ihst ihrest =>
    intro U hP
    obtain ⟨fl1, hst', hfr1⟩ := ihst U (ren_Pre_sub hP (by simp [bindersB])
      (fun x hx => by simp [refsB, hx]))
    cases fl1 with
    | next U' =>
      have hnd : (bindersS st ++ bindersB rest).Nodup := by
        have := hP.2.2.2.2.1; simpa [bindersB] using this
      obtain ⟨fl', hrest', hfr⟩ := ihrest U' (ren_Pre_next hP hfr1 (by simp [bindersB])
        (fun x hx => by simp [refsB, hx]) (fun x hx => by simp [bindersB, hx])
        (fun x hx hx' => (List.nodup_append.mp hnd).2.2 x hx x hx' rfl))
      refine ⟨fl', Ex.bnext hst' hrest', ?_⟩
      exact ren_FR_mono (fun x hx => by
        simp only [bindersB, List.mem_append] at hx ⊢; exact hx.symm) (ren_FR_trans hfr1 hfr)
    | ret _ => exact hfr1.elim
    | cont _ => exact hfr1.elim
  | @bstop E st rest fl _ hne ih =>
    intro U hP
    obtain ⟨fl', hst', hfr⟩ := ih U (ren_Pre_sub hP (by simp [bindersB])
      (fun x hx => by simp [refsB, hx]))
    refine ⟨fl', Ex.bstop hst' ?_, ren_FR_mono (fun x hx => by simp [bindersB, hx]) hfr⟩
    intro e he; subst he
    cases fl with
    | next e' => exact hne e' rfl
    | ret _ => exact hfr.elim
    | cont _ => exact hfr.elim
  | @lp_ret E body fl v _ hret ih =>
    refine ⟨⟨v, rfl⟩, fun U hP => ?_⟩
    obtain ⟨fl', hb', hfr⟩ := ih U hP
    have h2 := ren_FR_trim hinj hP.1 (fun x hx => (hP.2.2.2.1 x hx).1) hfr
    rw [hret] at h2
    refine Ex.lp_ret hb' ?_
    revert h2
    cases trimFlow U fl' with
    | ret w => intro h; rw [show v = w from h]
    | next _ => intro h; exact h.elim
    | cont _ => intro h; exact h.elim
  | @lp_next E e body fl r' hb htr _ ihb ihlp =>
    refine ⟨ihlp.1, fun U hP => ?_⟩
    obtain ⟨fl', hb', hfr⟩ := ihb U hP
    have h2 := ren_FR_trim hinj hP.1 (fun x hx => (hP.2.2.2.1 x hx).1) hfr
    have key : ∀ e', ren_Rel r S [] E U e e' → ren_Pre r S e e' (bindersB body) (refsB body) := by
      intro e' hr
      obtain ⟨hk1, _⟩ := ren_Rel_nil hr
      obtain ⟨_, _, _, hb, hn, hrf⟩ := hP
      exact ⟨hr.1, hr.2.1, hr.2.2.1, by rw [hk1]; exact hb, hn, by rw [hk1]; exact hrf⟩
    rcases htr with h | h <;> rw [h] at h2 <;> revert h2 <;> cases hT : trimFlow U fl' <;>
      intro h2 <;> (try exact h2.elim)
    · exact Ex.lp_next hb' (Or.inl hT) (ihlp.2 _ (key _ h2))
    · exact Ex.lp_next hb' (Or.inr hT) (ihlp.2 _ (key _ h2))

theorem ren_sim_e (r : String → String) (S : String → Bool) {lay : Layouts}
    (hinj : ∀ x y, S x = true → S y = true → r x = r y → x = y) :
    ∀ (E : Env) (x : Expr) (v : Val), Ex lay (.e E x) (.v v) → ∀ U, LkRel r S E U →
      (∀ y ∈ refsE x, S y = true ∨ y ∉ keys E) → Ex lay (.e U (renameExpr r x)) (.v v) := by
  intro E x v h
  exact ren_aux r S hinj h

theorem ren_sim (r : String → String) (S : String → Bool) {lay : Layouts}
    (hinj : ∀ x y, S x = true → S y = true → r x = r y → x = y) :
    ∀ (E : Env) (bl : List Stmt) (fl : Flow), Ex lay (.b E bl) (.fl fl) → ∀ U, LkRel r S E U →
      (keys E).Nodup → (keys U).Nodup →
      (∀ x ∈ bindersB bl, S x = true ∧ x ∉ keys E) → (bindersB bl).Nodup →
      (∀ x ∈ refsB bl, S x = true ∨ (x ∉ keys E ∧ x ∉ bindersB bl)) →
      ∃ fl', Ex lay (.b U (renameBlock r bl)) (.fl fl') ∧ FlRel r S U fl fl' := by
  intro E bl fl h U hl hE hU hB hBn hR
  obtain ⟨fl', h1, h2⟩ := ren_aux r S hinj h U ⟨hl, hE, hU, hB, hBn, hR⟩
  exact ⟨fl', h1, ren_FR_FlRel h2⟩

end Correctness.Passes.UR
