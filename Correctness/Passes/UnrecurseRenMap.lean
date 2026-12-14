import Correctness.Passes.UnrecurseExec
import Correctness.Passes.UnrecurseRename

/-!
# Unrecurse: renaming every name at once

The pass ends by renaming its `·` placeholders. `ren_map`: renaming a block and the keys of
its environment by a function injective on every name they hold keeps its derivation (the
flows' environments renamed the same way). Unlike `ren_sim`, it asks nothing of how the
block binds its names.
-/

namespace Correctness.Passes.UR

open Leanto.IR Leanto.IR.Eval Correctness.Eval Correctness.Passes

/-- An environment with its keys renamed. -/
def renEnv (r : String → String) (E : Env) : Env := E.map fun p => (r p.1, p.2)

/-- A flow with its environment renamed. -/
def renFlow (r : String → String) : Flow → Flow
  | .ret v => .ret v
  | .next E => .next (renEnv r E)
  | .cont E => .cont (renEnv r E)

/-! ## Helpers (`rmap_`) -/

/-- The keys of the environment of a flow are in `N`. -/
def rmap_FlN (N : String → Prop) : Flow → Prop
  | .ret _ => True
  | .next E => ∀ k ∈ keys E, N k
  | .cont E => ∀ k ∈ keys E, N k

theorem rmap_renEnv_cons (r : String → String) (k : String) (w : Val) (E : Env) :
    renEnv r ((k, w) :: E) = (r k, w) :: renEnv r E := rfl

theorem rmap_keys (r : String → String) (E : Env) : keys (renEnv r E) = (keys E).map r := by
  simp [keys, renEnv]

theorem rmap_lookup (r : String → String) (N : String → Prop)
    (hinj : ∀ x y, N x → N y → r x = r y → x = y) (n : String) (hn : N n) :
    ∀ (E : Env), (∀ k ∈ keys E, N k) → (renEnv r E).lookup (r n) = E.lookup n
  | [], _ => rfl
  | (k, w) :: E, hk => by
    have hk1 : N k := hk k (by simp [keys])
    have hk2 : ∀ k ∈ keys E, N k := fun k' h => hk k' (by simp [keys] at h ⊢; exact Or.inr h)
    rw [rmap_renEnv_cons]
    by_cases h : n = k
    · subst h; rw [lookup_eq, lookup_eq]
    · have h' : r n ≠ r k := fun e => h (hinj _ _ hn hk1 e)
      rw [lookup_ne _ _ h', lookup_ne _ _ h]
      exact rmap_lookup r N hinj n hn E hk2

theorem rmap_go (r : String → String) (N : String → Prop)
    (hinj : ∀ x y, N x → N y → r x = r y → x = y) (n : String) (hn : N n) (v : Val) :
    ∀ (E : Env), (∀ k ∈ keys E, N k) →
      assignVar.go (r n) v (renEnv r E) = renEnv r (assignVar.go n v E)
  | [], _ => rfl
  | (k, w) :: E, hk => by
    have hk1 : N k := hk k (by simp [keys])
    have hk2 : ∀ k ∈ keys E, N k := fun k' h => hk k' (by simp [keys] at h ⊢; exact Or.inr h)
    rw [rmap_renEnv_cons, assignGo_cons, assignGo_cons]
    by_cases h : k = n
    · subst h; simp [rmap_renEnv_cons]
    · have h' : r k ≠ r n := fun e => h (hinj _ _ hk1 hn e)
      simp only [beq_false_of_ne h, beq_false_of_ne h', Bool.false_eq_true, ite_false,
        rmap_renEnv_cons]
      rw [rmap_go r N hinj n hn v E hk2]

theorem rmap_assignAll (r : String → String) (N : String → Prop)
    (hinj : ∀ x y, N x → N y → r x = r y → x = y) :
    ∀ (vs : List (String × Val)) (E : Env), (∀ k ∈ keys E, N k) → (∀ nv ∈ vs, N nv.1) →
      assignAll (renEnv r E) (vs.map fun p => (r p.1, p.2)) = renEnv r (assignAll E vs) ∧
      keys (assignAll E vs) = keys E
  | [], _, _, _ => ⟨rfl, rfl⟩
  | nv :: vs, E, hk, hv => by
    have h1 := rmap_go r N hinj nv.1 (hv nv List.mem_cons_self) nv.2 E hk
    have hk' : keys (assignVar.go nv.1 nv.2 E) = keys E := ren_keys_go _ _ _
    obtain ⟨a, b⟩ := rmap_assignAll r N hinj vs (assignVar.go nv.1 nv.2 E) (by rw [hk']; exact hk)
      (fun p hp => hv p (List.mem_cons_of_mem _ hp))
    refine ⟨?_, by rw [← hk']; exact b⟩
    show assignAll (assignVar.go (r nv.1) nv.2 (renEnv r E)) _ = _
    rw [h1]; exact a

theorem rmap_trim (r : String → String) (E : Env) :
    ∀ fl, trimFlow (renEnv r E) (renFlow r fl) = renFlow r (trimFlow E fl)
  | .ret _ => rfl
  | .next e => by simp [trimFlow, renFlow, renEnv, List.map_drop]
  | .cont e => by simp [trimFlow, renFlow, renEnv, List.map_drop]

theorem rmap_FlN_trim (N : String → Prop) (E : Env) :
    ∀ fl, rmap_FlN N fl → rmap_FlN N (trimFlow E fl)
  | .ret _, _ => trivial
  | .next e, h => fun k hk => h k (by
      simp only [keys] at hk ⊢; rw [List.map_drop] at hk; exact List.mem_of_mem_drop hk)
  | .cont e, h => fun k hk => h k (by
      simp only [keys] at hk ⊢; rw [List.map_drop] at hk; exact List.mem_of_mem_drop hk)

theorem rmap_bind (r : String → String) (fs : List (String × Val)) :
    ∀ (bs : List (String × String)) (E : Env),
      bindArms fs (bs.map fun (f, l) => (f, r l)) (renEnv r E) = (bindArms fs bs E).map (renEnv r)
  | [], _ => rfl
  | (f, l) :: bs, E => by
    simp only [List.map_cons, bindArms]
    split <;> rename_i h
    · rw [← rmap_renEnv_cons]; exact rmap_bind r fs bs _
    · rfl

theorem rmap_bind_keys (fs : List (String × Val)) :
    ∀ (bs : List (String × String)) (E E' : Env), bindArms fs bs E = some E' →
      ∀ k ∈ keys E', k ∈ keys E ∨ k ∈ bs.map (·.2)
  | [], E, E', h => by simp only [bindArms, Option.some.injEq] at h; subst h; exact fun k hk => Or.inl hk
  | (f, l) :: bs, E, E', h => by
    simp only [bindArms] at h
    split at h
    · intro k hk
      rcases rmap_bind_keys fs bs _ _ h k hk with h1 | h1
      · simp only [keys, List.map_cons, List.mem_cons] at h1
        rcases h1 with h1 | h1
        · exact Or.inr (by simp [h1])
        · exact Or.inl h1
      · exact Or.inr (by simp only [List.map_cons, List.mem_cons]; exact Or.inr h1)
    · simp at h

/-- What the induction proves of each goal. -/
def rmap_Mot (r : String → String) (N : String → Prop) (lay : Layouts) : G → O → Prop
  | .e E x, .v v => (∀ k ∈ keys E, N k) → (∀ y ∈ refsE x, N y) →
      Ex lay (.e (renEnv r E) (renameExpr r x)) (.v v)
  | .l E xs, .vs vs => (∀ k ∈ keys E, N k) → (∀ y ∈ refsEs xs, N y) →
      Ex lay (.l (renEnv r E) (renameExprs r xs)) (.vs vs)
  | .f E xs, .fs vs => (∀ k ∈ keys E, N k) → (∀ y ∈ refsFs xs, N y) →
      Ex lay (.f (renEnv r E) (renameFields r xs)) (.fs vs)
  | .s E st, .fl fl => (∀ k ∈ keys E, N k) → (∀ y ∈ bindersS st ++ refsS st, N y) →
      Ex lay (.s (renEnv r E) (renameStmt r st)) (.fl (renFlow r fl)) ∧ rmap_FlN N fl
  | .b E bl, .fl fl => (∀ k ∈ keys E, N k) → (∀ y ∈ bindersB bl ++ refsB bl, N y) →
      Ex lay (.b (renEnv r E) (renameBlock r bl)) (.fl (renFlow r fl)) ∧ rmap_FlN N fl
  | .lp E bl, .fl fl => (∀ k ∈ keys E, N k) → (∀ y ∈ bindersB bl ++ refsB bl, N y) →
      Ex lay (.lp (renEnv r E) (renameBlock r bl)) (.fl (renFlow r fl)) ∧ rmap_FlN N fl
  | _, _ => True

theorem rmap_prepend {N : String → Prop} {E : Env} {n : String} (v : Val) (hk : ∀ k ∈ keys E, N k)
    (hn : N n) : ∀ k ∈ keys ((n, v) :: E), N k := by
  intro k h
  simp only [keys, List.map_cons, List.mem_cons] at h
  rcases h with rfl | h
  · exact hn
  · exact hk k h

theorem rmap_aux (r : String → String) (N : String → Prop) {lay : Layouts}
    (hinj : ∀ x y, N x → N y → r x = r y → x = y) {g : G} {o : O}
    (h : Ex lay g o) : rmap_Mot r N lay g o := by
  induction h with
  | @var E n v hl hv =>
    intro hk hR
    have hn : N n := hR n (by simp [refsE])
    exact Ex.var (by rw [rmap_lookup r N hinj n hn E hk, hl]) hv
  | lit => intro _ _; exact Ex.lit
  | @prim E op as xs x hs _ hp hd ih =>
    intro hk hR
    exact Ex.prim (ren_strict r hs) (ih hk (by simpa [refsE] using hR)) hp hd
  | @and_t E a b v _ _ ih1 ih2 =>
    intro hk hR
    exact Ex.and_t (ih1 hk fun y hy => hR y (by simp [refsE, refsEs, hy]))
      (ih2 hk fun y hy => hR y (by simp [refsE, refsEs, hy]))
  | @and_f E a b _ ih1 =>
    intro hk hR
    exact Ex.and_f (ih1 hk fun y hy => hR y (by simp [refsE, refsEs, hy]))
  | @or_t E a b _ ih1 =>
    intro hk hR
    exact Ex.or_t (ih1 hk fun y hy => hR y (by simp [refsE, refsEs, hy]))
  | @or_f E a b v _ _ ih1 ih2 =>
    intro hk hR
    exact Ex.or_f (ih1 hk fun y hy => hR y (by simp [refsE, refsEs, hy]))
      (ih2 hk fun y hy => hR y (by simp [refsE, refsEs, hy]))
  | @field E e f v w _ hf ih =>
    intro hk hR
    exact Ex.field (ih hk (by simpa [refsE] using hR)) hf
  | @construct E ty c as vs _ ih =>
    intro hk hR
    exact Ex.construct (ih hk (by simpa [refsE] using hR))
  | lnil => intro _ _; exact Ex.lnil
  | @lcons E a as x xs _ _ ih1 ih2 =>
    intro hk hR
    exact Ex.lcons (ih1 hk fun y hy => hR y (by simp [refsEs, hy]))
      (ih2 hk fun y hy => hR y (by simp [refsEs, hy]))
  | fnil => intro _ _; exact Ex.fnil
  | @fcons E n a as x xs _ _ ih1 ih2 =>
    intro hk hR
    exact Ex.fcons (ih1 hk fun y hy => hR y (by simp [refsFs, hy]))
      (ih2 hk fun y hy => hR y (by simp [refsFs, hy]))
  | @let_ E n t e x _ ih =>
    intro hk hR
    have hn : N n := hR n (by simp [bindersS])
    exact ⟨Ex.let_ (ih hk fun y hy => hR y (by simp [refsS, hy])), rmap_prepend _ hk hn⟩
  | @var_ E n t e x _ ih =>
    intro hk hR
    have hn : N n := hR n (by simp [bindersS])
    exact ⟨Ex.var_ (ih hk fun y hy => hR y (by simp [refsS, hy])), rmap_prepend _ hk hn⟩
  | @declare E n t =>
    intro hk hR
    have hn : N n := hR n (by simp [bindersS])
    exact ⟨Ex.declare, rmap_prepend _ hk hn⟩
  | @assign E ts vs hf hmem ih =>
    intro hk hR
    have hf' := ih hk fun y hy => hR y (by simp [bindersS, refsS, hy])
    obtain ⟨ht, hnames⟩ := ren_targets r (renEnv r E) ts vs hf'
    have hS : ∀ nv ∈ vs, N nv.1 := by
      intro nv hnv
      have h1 : nv.1 ∈ ts.map (·.1) := by rw [← hnames]; exact List.mem_map_of_mem hnv
      exact hR nv.1 (by simp only [bindersS, refsS, List.nil_append]; exact List.mem_append_left _ h1)
    obtain ⟨h1, h2⟩ := rmap_assignAll r N hinj vs E hk hS
    refine ⟨?_, show ∀ k ∈ keys (assignAll E vs), N k by rw [h2]; exact hk⟩
    show Ex lay (.s (renEnv r E) (.assign (renameTargets r ts))) (.fl (.next (renEnv r (assignAll E vs))))
    rw [← h1]
    refine Ex.assign ht ?_
    intro nv' hnv'
    obtain ⟨nv, hnv, rfl⟩ := List.mem_map.mp hnv'
    have := rmap_keys r E
    simp only [keys] at this
    rw [this]
    exact List.mem_map_of_mem (hmem nv hnv)
  | @if_t E c t e fl _ _ ihc ihb =>
    intro hk hR
    obtain ⟨hb, hfl⟩ := ihb hk fun y hy => hR y (by
      simp only [List.mem_append] at hy; rcases hy with hy | hy <;> simp [bindersS, refsS, hy])
    refine ⟨?_, rmap_FlN_trim N E fl hfl⟩
    rw [← rmap_trim]
    exact Ex.if_t (ihc hk fun y hy => hR y (by simp [refsS, hy])) hb
  | @if_f E c t e fl _ _ ihc ihb =>
    intro hk hR
    obtain ⟨hb, hfl⟩ := ihb hk fun y hy => hR y (by
      simp only [List.mem_append] at hy; rcases hy with hy | hy <;> simp [bindersS, refsS, hy])
    refine ⟨?_, rmap_FlN_trim N E fl hfl⟩
    rw [← rmap_trim]
    exact Ex.if_f (ihc hk fun y hy => hR y (by simp [refsS, hy])) hb
  | @match_arm E sc ty arms d v c c' fs binds body E' fl _ hctor hfind hbind _ ihsc ihbody =>
    intro hk hR
    obtain ⟨hsub, hrsub⟩ := ren_arm_sub arms hfind
    have hB : ∀ x ∈ binds.map (·.2) ++ bindersB body, N x := fun x hx =>
      hR x (List.mem_append_left _ ((hsub.trans (ren_match_binders sc ty arms d)).subset hx))
    have hk' : ∀ k ∈ keys E', N k := by
      intro k hkE
      rcases rmap_bind_keys fs binds E E' hbind k hkE with h | h
      · exact hk k h
      · exact hB k (List.mem_append_left _ h)
    obtain ⟨hb, hfl⟩ := ihbody hk' (fun y hy => by
      rcases List.mem_append.mp hy with hy | hy
      · exact hB y (List.mem_append_right _ hy)
      · exact hR y (List.mem_append_right _ (ren_match_refs sc ty arms d y (Or.inr (hrsub y hy)))))
    have hfind' : findArm (renameArms r arms) c =
        some (.mk c' (binds.map fun (f, l) => (f, r l)) (renameBlock r body)) := by
      rw [ren_findArm, hfind]; rfl
    have hbind' := rmap_bind r fs binds E
    rw [hbind] at hbind'
    refine ⟨?_, rmap_FlN_trim N E fl hfl⟩
    rw [← rmap_trim, ren_match_stmt]
    exact Ex.match_arm (ihsc hk fun y hy => hR y (List.mem_append_right _
      (ren_match_refs sc ty arms d y (Or.inl hy)))) hctor hfind' hbind' hb
  | @match_dflt E sc ty arms b v c fs fl _ hctor hfind _ ihsc ihb =>
    intro hk hR
    obtain ⟨hb, hfl⟩ := ihb hk fun y hy => hR y (by
      simp only [List.mem_append] at hy; rcases hy with hy | hy <;> simp [bindersS, refsS, hy])
    have hfind' : findArm (renameArms r arms) c = none := by rw [ren_findArm, hfind]; rfl
    refine ⟨?_, rmap_FlN_trim N E fl hfl⟩
    rw [← rmap_trim, ren_match_stmt]
    exact Ex.match_dflt (ihsc hk fun y hy => hR y (by simp [refsS, hy])) hctor hfind' hb
  | @loop E body fl _ ih =>
    intro hk hR
    obtain ⟨h1, h2⟩ := ih hk fun y hy => hR y (by simpa [bindersS, refsS] using hy)
    exact ⟨Ex.loop h1, h2⟩
  | @cont E =>
    intro hk _
    exact ⟨Ex.cont, hk⟩
  | @ret E e x _ ih =>
    intro hk hR
    exact ⟨Ex.ret (ih hk fun y hy => hR y (by simp [refsS, hy])), trivial⟩
  | @bnil E =>
    intro hk _
    exact ⟨Ex.bnil, hk⟩
  | @bnext E E' st rest fl _ _ ihst ihrest =>
    intro hk hR
    obtain ⟨h1, hk1⟩ := ihst hk fun y hy => hR y (by
      simp only [List.mem_append] at hy; rcases hy with hy | hy <;> simp [bindersB, refsB, hy])
    obtain ⟨h2, hfl⟩ := ihrest hk1 fun y hy => hR y (by
      simp only [List.mem_append] at hy; rcases hy with hy | hy <;> simp [bindersB, refsB, hy])
    exact ⟨Ex.bnext h1 h2, hfl⟩
  | @bstop E st rest fl _ hne ih =>
    intro hk hR
    obtain ⟨h1, hfl⟩ := ih hk fun y hy => hR y (by
      simp only [List.mem_append] at hy; rcases hy with hy | hy <;> simp [bindersB, refsB, hy])
    refine ⟨Ex.bstop h1 ?_, hfl⟩
    intro e he
    cases fl with
    | next e' => exact hne e' rfl
    | ret _ => cases he
    | cont _ => cases he
  | @lp_ret E body fl v _ hret ih =>
    intro hk hR
    obtain ⟨h1, _⟩ := ih hk hR
    refine ⟨Ex.lp_ret h1 ?_, trivial⟩
    rw [rmap_trim, hret]; rfl
  | @lp_next E e body fl r' hb htr _ ihb ihlp =>
    intro hk hR
    obtain ⟨h1, hfl⟩ := ihb hk hR
    have hfl' := rmap_FlN_trim N E fl hfl
    have hke : ∀ k ∈ keys e, N k := by
      rcases htr with h | h <;> rw [h] at hfl' <;> exact hfl'
    obtain ⟨h2, hr⟩ := ihlp hke hR
    refine ⟨Ex.lp_next h1 ?_ h2, hr⟩
    rw [rmap_trim]
    rcases htr with h | h <;> rw [h]
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem ren_map {lay : Layouts} (r : String → String) (N : String → Prop)
    (hinj : ∀ x y, N x → N y → r x = r y → x = y) :
    ∀ (E : Env) (bl : List Stmt) (fl : Flow), Ex lay (.b E bl) (.fl fl) →
      cleanB (fun _ => true) bl = true →
      (∀ k ∈ keys E, N k) → (∀ x ∈ bindersB bl ++ refsB bl, N x) →
      Ex lay (.b (renEnv r E) (renameBlock r bl)) (.fl (renFlow r fl)) := by
  intro E bl fl h _ hk hN
  exact (rmap_aux r N hinj h hk hN).1

end Correctness.Passes.UR
