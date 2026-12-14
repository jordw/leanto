import Correctness.Passes.UnrecurseSimAux

/-!
# Unrecurse: the code of a call site, run

A (non-tail) site of the rewritten loop pushes the saved variables and the site number,
adds one to the depth, assigns the call's arguments to the parameters and continues
(`siteCode`); a tail site only assigns and continues. `sa_rebind`: the parameters then hold
the arguments' values and nothing else changes; `sa_pushes`: each saved variable's stack has
its value on top.
-/

namespace Correctness.Passes.UR

open Leanto.IR Leanto.IR.Eval Correctness.Eval Correctness.Passes

/-! ## Expressions in another environment -/

theorem sr_es {lay : Layouts} {S : String → Bool} {E U : Env} (hl : LkRel id S E U) :
    ∀ (xs : List Expr) (vs : List Val), Ex lay (.l E xs) (.vs vs) →
      (∀ y ∈ refsEs xs, S y = true) → Ex lay (.l U xs) (.vs vs)
  | [], vs, h, _ => by
    generalize hg : G.l E [] = g at h
    generalize ho : O.vs vs = o at h
    cases h <;> cases hg
    cases ho; exact Ex.lnil
  | x :: xs, vs, h, hr => by
    generalize hg : G.l E (x :: xs) = g at h
    generalize ho : O.vs vs = o at h
    cases h with
    | lcons h1 h2 =>
      cases hg; cases ho
      exact Ex.lcons (bse_e h1 hl (fun y hy => .inl (hr y (by simp [refsEs, hy]))))
        (sr_es hl xs _ h2 (fun y hy => hr y (by simp [refsEs, hy])))
    | _ => cases hg

theorem sr_lcons_inv {lay : Layouts} {E : Env} {x : Expr} {xs : List Expr} {vs : List Val}
    (h : Ex lay (.l E (x :: xs)) (.vs vs)) :
    ∃ v vs', vs = v :: vs' ∧ Ex lay (.e E x) (.v v) ∧ Ex lay (.l E xs) (.vs vs') := by
  generalize hg : G.l E (x :: xs) = g at h
  generalize ho : O.vs vs = o at h
  cases h with
  | lcons h1 h2 => cases hg; cases ho; exact ⟨_, _, rfl, h1, h2⟩
  | _ => cases hg

theorem sr_lnil_inv {lay : Layouts} {E : Env} {vs : List Val} (h : Ex lay (.l E []) (.vs vs)) :
    vs = [] := by
  generalize hg : G.l E [] = g at h
  generalize ho : O.vs vs = o at h
  cases h <;> cases hg
  cases ho; rfl

theorem sr_var_inv {lay : Layouts} {E : Env} {n : String} {v : Val} (h : Ex lay (.e E (.var n)) (.v v)) :
    E.lookup n = some v ∧ v ≠ .undef := by
  generalize hg : G.e E (.var n) = g at h
  generalize ho : O.v v = o at h
  cases h with
  | var h1 h2 => cases hg; cases ho; exact ⟨h1, h2⟩
  | _ => cases hg

theorem sr_len {lay : Layouts} {E : Env} : ∀ {xs : List Expr} {vs : List Val},
    Ex lay (.l E xs) (.vs vs) → vs.length = xs.length
  | [], _, h => by rw [sr_lnil_inv h]; rfl
  | _ :: _, _, h => by
    obtain ⟨_, _, rfl, _, h2⟩ := sr_lcons_inv h
    simp [sr_len h2]

/-! ## Primitives -/

theorem sr_ex_push {lay : Layouts} {E : Env} {s v : String} {l : List Val} {a : Val}
    (hs : E.lookup s = some (.list l)) (hv : E.lookup v = some a) (ha : a ≠ .undef) :
    Ex lay (.e E (.prim .stack_push [.var s, .var v])) (.v (.list (a :: l))) :=
  Ex.prim (by simp [Strict]) (Ex.lcons (Ex.var hs (by simp)) (Ex.lcons (Ex.var hv ha) Ex.lnil))
    (fun ap q st _ => runM_evalPrim_pure ap _ _ _ (arms_stack_push ap l a) q st)
    (fun hd => by
      have h1 := hd _ (List.mem_cons_self)
      have h2 := hd _ (List.mem_cons_of_mem _ List.mem_cons_self)
      cases h1 with
      | list _ h =>
        exact DD.list _ (fun w hw => by
          rcases List.mem_cons.mp hw with rfl | hw
          · exact h2
          · exact h w hw))

theorem sr_ex_push_lit {lay : Layouts} {E : Env} {s : String} {l : List Val} (i : Nat)
    (hs : E.lookup s = some (.list l)) :
    Ex lay (.e E (.prim .stack_push [.var s, Leanto.IR.nat i])) (.v (.list (.nat i :: l))) :=
  Ex.prim (by simp [Strict]) (Ex.lcons (Ex.var hs (by simp)) (Ex.lcons Ex.lit Ex.lnil))
    (fun ap q st _ => runM_evalPrim_pure ap _ _ _ (arms_stack_push ap l (.nat i)) q st)
    (fun hd => by
      have h1 := hd _ (List.mem_cons_self)
      cases h1 with
      | list _ h =>
        exact DD.list _ (fun w hw => by
          rcases List.mem_cons.mp hw with rfl | hw
          · exact DD.nat _
          · exact h w hw))

theorem sr_ex_add {lay : Layouts} {E : Env} {n : String} {a : Nat} (b : Nat)
    (h : E.lookup n = some (.nat a)) :
    Ex lay (.e E (.prim .nat_add [.var n, Leanto.IR.nat b])) (.v (.nat (a + b))) :=
  Ex.prim (by simp [Strict]) (Ex.lcons (Ex.var h (by simp)) (Ex.lcons Ex.lit Ex.lnil))
    (fun ap q s _ => runM_evalPrim_pure ap _ _ _ (arms_nat_add ap a b) q s)
    (fun _ => DD.nat _)

/-! ## The pushes -/

/-- The pushes of a site's saved variables. -/
def pushCode (saved : List String) : List Stmt :=
  saved.map fun v => Stmt.assign [(stackOf v, .prim .stack_push [.var (stackOf v), .var v])]

theorem sr_pushes {lay : Layouts} : ∀ (saved : List String) (M : Env), saved.Nodup →
    (∀ v ∈ saved, ∀ w ∈ saved, stackOf w ≠ v) →
    (∀ v ∈ saved, ∃ a l, M.lookup v = some a ∧ a ≠ .undef ∧ M.lookup (stackOf v) = some (.list l)) →
    ∃ M', Ex lay (.b M (pushCode saved)) (.fl (.next M')) ∧ keys M' = keys M ∧
      (∀ v ∈ saved, ∀ a l, M.lookup v = some a → M.lookup (stackOf v) = some (.list l) →
        M'.lookup (stackOf v) = some (.list (a :: l))) ∧
      (∀ k, (∀ v ∈ saved, k ≠ stackOf v) → M'.lookup k = M.lookup k)
  | [], M, _, _, _ => ⟨M, Ex.bnil, rfl, fun _ h => by simp at h, fun _ _ => rfl⟩
  | v :: rest, M, hnd, hst, hv => by
    obtain ⟨a, l, ha, hu, hl⟩ := hv v List.mem_cons_self
    have hnd' := List.nodup_cons.mp hnd
    have hs1 := unw_ex_assign1 (lay := lay) (sr_ex_push hl ha hu) hl
    let M1 := assignVar.go (stackOf v) (.list (a :: l)) M
    have look1 : ∀ k, k ≠ stackOf v → M1.lookup k = M.lookup k := fun k hk => unw_lookup_go_ne hk
    obtain ⟨M', hex, hk, htop, hrest⟩ := sr_pushes rest M1 hnd'.2
      (fun x hx w hw => hst x (List.mem_cons_of_mem _ hx) w (List.mem_cons_of_mem _ hw))
      (fun w hw => by
        obtain ⟨a', l', h1, h2, h3⟩ := hv w (List.mem_cons_of_mem _ hw)
        have hwv : w ≠ v := fun e => hnd'.1 (e ▸ hw)
        refine ⟨a', l', ?_, h2, ?_⟩
        · rw [look1 w (hst w (List.mem_cons_of_mem _ hw) v List.mem_cons_self).symm]; exact h1
        · rw [look1 _ (fun e => hwv (unw_stackOf_inj e))]; exact h3)
    refine ⟨M', Ex.bnext hs1 hex, ?_, ?_, ?_⟩
    · rw [hk]; unfold keys; exact assignGo_keys _ _ _
    · intro w hw a' l' h1 h2
      rcases List.mem_cons.mp hw with rfl | hw
      · rw [ha] at h1; cases h1; rw [hl] at h2; cases h2
        rw [hrest _ (fun x hx e => hnd'.1 (by rw [unw_stackOf_inj e]; exact hx))]
        exact unw_lookup_go_eq hl
      · have hwv : w ≠ v := fun e => hnd'.1 (e ▸ hw)
        apply htop w hw a' l'
        · rw [look1 w (hst w (List.mem_cons_of_mem _ hw) v List.mem_cons_self).symm]; exact h1
        · rw [look1 _ (fun e => hwv (unw_stackOf_inj e))]; exact h2
    · intro k hk
      rw [hrest k (fun x hx => hk x (List.mem_cons_of_mem _ hx))]
      exact look1 k (hk v List.mem_cons_self)

/-! ## The arguments into the parameters -/

/-- Whether `rewriteSite` assigns parameter `p` the argument `a` (not `p` itself). -/
def keepArg (p : String) (a : Expr) : Bool := match a with
  | .var q => q != p
  | _ => true

theorem sr_moved_cons (p : String) (P : List String) (a : Expr) (as : List Expr) :
    moved (p :: P) (a :: as) = if keepArg p a then (p, a) :: moved P as else moved P as := by
  simp only [moved, List.zip_cons_cons, List.filter_cons]
  rfl

theorem sr_moved_nil_l (as : List Expr) : moved [] as = [] := by simp [moved]

/-- The values the moved parameters receive. -/
def movedVals : List String → List Expr → List Val → List (String × Val)
  | p :: P, a :: as, v :: vs => if keepArg p a then (p, v) :: movedVals P as vs else movedVals P as vs
  | _, _, _ => []

theorem sr_moved_ex {lay : Layouts} {M : Env} : ∀ (P : List String) (as : List Expr) (vs : List Val),
    Ex lay (.l M as) (.vs vs) → P.length = as.length →
    Ex lay (.f M (moved P as)) (.fs (movedVals P as vs))
  | [], as, vs, _, _ => by rw [sr_moved_nil_l]; exact Ex.fnil
  | p :: P, [], vs, _, hl => by simp at hl
  | p :: P, a :: as, vs, h, hl => by
    obtain ⟨v, vs', rfl, h1, h2⟩ := sr_lcons_inv h
    rw [sr_moved_cons]
    simp only [movedVals]
    have ih := sr_moved_ex P as vs' h2 (by simpa using hl)
    split
    · exact Ex.fcons h1 ih
    · exact ih

theorem sr_mv_sub : ∀ (P : List String) (as : List Expr) (vs : List Val),
    ((movedVals P as vs).map (·.1)).Sublist P
  | [], _, _ => by simp [movedVals]
  | p :: P, [], _ => by simp [movedVals]
  | p :: P, a :: as, [] => by simp [movedVals]
  | p :: P, a :: as, v :: vs => by
    simp only [movedVals]
    split
    · simp only [List.map_cons]; exact (sr_mv_sub P as vs).cons_cons p
    · exact (sr_mv_sub P as vs).cons p

theorem sr_lookup_none_of {vals : List (String × Val)} {k : String} (h : k ∉ vals.map (·.1)) :
    vals.lookup k = none := by
  induction vals with
  | nil => rfl
  | cons nv vals ih =>
    obtain ⟨n, v⟩ := nv
    have hk : k ≠ n := fun e => h (by simp [e])
    have : (k == n) = false := beq_false_of_ne hk
    simp only [List.lookup, this]
    exact ih (fun hm => h (List.mem_cons_of_mem _ hm))

/-- The assignments, one target at a time: a target gets its value, the rest keep theirs. -/
theorem sr_assignAll_lookup : ∀ (vals : List (String × Val)) (M : Env) (k : String),
    (vals.map (·.1)).Nodup → (∀ p ∈ vals, p.1 ∈ keys M) →
    (assignAll M vals).lookup k = (match vals.lookup k with | some v => some v | none => M.lookup k)
  | [], M, k, _, _ => rfl
  | (n, v) :: rest, M, k, hnd, hk => by
    show (assignAll (assignVar.go n v M) rest).lookup k = _
    have hnd' := List.nodup_cons.mp hnd
    rw [sr_assignAll_lookup rest _ k hnd'.2 (fun p hp => by
      unfold keys; rw [assignGo_keys]; exact hk p (List.mem_cons_of_mem _ hp))]
    rw [ren_lookup_go]
    by_cases hkn : k = n
    · subst hkn
      have hnone := sr_lookup_none_of (vals := rest) hnd'.1
      obtain ⟨w, hw⟩ : ∃ w, M.lookup k = some w := by
        cases h : M.lookup k with
        | some w => exact ⟨w, rfl⟩
        | none => exact absurd (hk _ List.mem_cons_self) ((ren_lookup_none k M).mp h)
      simp [hnone, hw, List.lookup]
    · have : (k == n) = false := beq_false_of_ne hkn
      simp only [List.lookup, this, hkn, ite_false]

theorem sr_mv_lookup {lay : Layouts} {M : Env} : ∀ (P : List String) (as : List Expr) (vs : List Val),
    Ex lay (.l M as) (.vs vs) → P.length = as.length → P.Nodup →
    ∀ (j : Nat) (p : String) (v : Val), P[j]? = some p → vs[j]? = some v →
      (match (movedVals P as vs).lookup p with | some w => some w | none => M.lookup p) = some v
  | [], _, _, _, _, _, j, p, v, hp, _ => by simp at hp
  | p0 :: P, [], _, _, hl, _, _, _, _, _, _ => by simp at hl
  | p0 :: P, a :: as, vs, h, hl, hnd, j, p, v, hp, hv => by
    obtain ⟨v0, vs', rfl, h1, h2⟩ := sr_lcons_inv h
    have hnd' := List.nodup_cons.mp hnd
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hp hv
      subst hp hv
      simp only [movedVals]
      by_cases hkeep : keepArg p0 a = true
      · rw [if_pos hkeep]; simp [List.lookup]
      · rw [if_neg hkeep]
        rw [sr_lookup_none_of (fun hm => hnd'.1 ((sr_mv_sub P as vs').subset hm))]
        cases a with
        | var q =>
          simp only [keepArg, bne_iff_ne, ne_eq, Decidable.not_not] at hkeep
          subst hkeep
          exact (sr_var_inv h1).1
        | _ => simp [keepArg] at hkeep
    | succ j =>
      simp only [List.getElem?_cons_succ] at hp hv
      have hpP : p ∈ P := List.mem_of_getElem? hp
      have hne : p ≠ p0 := fun e => hnd'.1 (e ▸ hpP)
      have ih := sr_mv_lookup P as vs' h2 (by simpa using hl) hnd'.2 j p v hp hv
      simp only [movedVals]
      by_cases hkeep : keepArg p0 a = true
      · rw [if_pos hkeep]
        have : (p == p0) = false := beq_false_of_ne hne
        simp only [List.lookup, this]
        exact ih
      · rw [if_neg hkeep]; exact ih

theorem sr_fnil_inv {lay : Layouts} {E : Env} {vs : List (String × Val)}
    (h : Ex lay (.f E []) (.fs vs)) : vs = [] := by
  generalize hg : G.f E [] = g at h
  generalize ho : O.fs vs = o at h
  cases h <;> cases hg
  cases ho; rfl

/-- The assignment of the moved parameters: each parameter holds its argument's value. -/
theorem sr_rebind {lay : Layouts} {M : Env} (P : List String) (as : List Expr) (vs : List Val)
    (hP : P.Nodup) (hex : Ex lay (.l M as) (.vs vs)) (hl : P.length = as.length)
    (hk : ∀ p ∈ P, p ∈ keys M) :
    ∃ M', Ex lay (.b M (rebind P as)) (.fl (.next M')) ∧ keys M' = keys M ∧
      (∀ k, k ∉ P → M'.lookup k = M.lookup k) ∧
      ∀ (j : Nat) (p : String) (v : Val), P[j]? = some p → vs[j]? = some v → M'.lookup p = some v := by
  have hmv := sr_moved_ex P as vs hex hl
  have hsub := sr_mv_sub P as vs
  have hnd : ((movedVals P as vs).map (·.1)).Nodup := hsub.nodup hP
  have hin : ∀ q ∈ movedVals P as vs, q.1 ∈ keys M :=
    fun q hq => hk _ (hsub.subset (List.mem_map_of_mem hq))
  refine ⟨assignAll M (movedVals P as vs), ?_, sa_keys_assignAll _ _, fun k hkP => ?_,
    fun j p v hp hv => ?_⟩
  · unfold rebind
    split
    · rename_i hemp
      have h0 : moved P as = [] := List.isEmpty_iff.mp hemp
      rw [h0] at hmv
      rw [sr_fnil_inv hmv]
      exact Ex.bnil
    · exact Ex.bnext (Ex.assign hmv (fun nv hnv => hin nv hnv)) Ex.bnil
  · rw [sr_assignAll_lookup _ M k hnd hin,
      sr_lookup_none_of (fun hm => hkP (hsub.subset hm))]
  · rw [sr_assignAll_lookup _ M p hnd hin]
    exact sr_mv_lookup P as vs hex hl hP j p v hp hv

end Correctness.Passes.UR
