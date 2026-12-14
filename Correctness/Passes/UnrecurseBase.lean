import Correctness.Passes.UnrecurseRewrites

/-!
# Unrecurse: code with no self call, in the loop

A statement with no self call keeps its place in the loop, its `return`s replaced by copies
of the unwinding loop (`BaseB`). `base_sim`: run in the loop's environment (the original
one, and the loop's own variables), it does what the original did, and where the original
returns `v` it finishes the whole recursion: the copy returns what the frames owe.
-/

namespace Correctness.Passes.UR

open Leanto.IR Leanto.IR.Eval Correctness.Eval Correctness.Passes

/-- The names of the loop's environment: the original function's, and the loop's own. -/
def MachKeys (c : Ctx) (U : Env) : Prop :=
  ∀ k ∈ keys U, c.On k = true ∨ k = c.depth ∨ k = "site·stack" ∨ ∃ v, k = stackOf v

/-- The sites save distinct variables, none named `site` with more than one site (whose
stack would be the stack of site numbers). -/
def SavedOk (c : Ctx) : Prop :=
  ∀ (i : Nat) (st : Site), c.sites[i]? = some st →
    st.saved.Nodup ∧ (c.single = false → "site" ∉ st.saved)


/-! ## Helpers (`bse_`) -/

theorem bse_map_ty : ∀ (ps : List (String × Ty)), (ps.map fun (n, ty) => (id n, ty)) = ps
  | [] => rfl
  | (n, t) :: ps => by
    show (id n, t) :: (ps.map fun (n, ty) => (id n, ty)) = (n, t) :: ps
    rw [bse_map_ty ps]; rfl

theorem bse_map_id : ∀ (bs : List (String × String)), (bs.map fun (f, l) => (f, id l)) = bs
  | [] => rfl
  | (f, l) :: bs => by
    show (f, id l) :: (bs.map fun (f, l) => (f, id l)) = (f, l) :: bs
    rw [bse_map_id bs]; rfl

mutual
/-- Renaming by `id` changes nothing. -/
theorem bse_rE : ∀ (e : Expr), renameExpr id e = e
  | .var _ => rfl
  | .lit _ => rfl
  | .call _ as => by rw [renameExpr, bse_rEs as]
  | .prim _ as => by rw [renameExpr, bse_rEs as]
  | .apply f as => by rw [renameExpr, bse_rE f, bse_rEs as]
  | .field e _ => by rw [renameExpr, bse_rE e]
  | .construct _ _ as => by rw [renameExpr, bse_rFs as]
  | .lambda ps _ b => by rw [renameExpr, bse_rB b, bse_map_ty ps]

theorem bse_rEs : ∀ (es : List Expr), renameExprs id es = es
  | [] => rfl
  | e :: es => by rw [renameExprs, bse_rE e, bse_rEs es]

theorem bse_rFs : ∀ (fs : List (String × Expr)), renameFields id fs = fs
  | [] => rfl
  | (_, e) :: fs => by rw [renameFields, bse_rE e, bse_rFs fs]

theorem bse_rT : ∀ (fs : List (String × Expr)), renameTargets id fs = fs
  | [] => rfl
  | (_, e) :: fs => by rw [renameTargets, bse_rE e, bse_rT fs]; rfl

theorem bse_rB : ∀ (b : List Stmt), renameBlock id b = b
  | [] => rfl
  | s :: b => by rw [renameBlock, bse_rS s, bse_rB b]

theorem bse_rS : ∀ (s : Stmt), renameStmt id s = s
  | .let_ _ _ e => by rw [renameStmt, bse_rE e]; rfl
  | .var_ _ _ e => by rw [renameStmt, bse_rE e]; rfl
  | .declare _ _ => rfl
  | .assign ts => by rw [renameStmt, bse_rT ts]
  | .match_ sc _ arms none => by rw [renameStmt, bse_rE sc, bse_rArms arms]
  | .match_ sc _ arms (some b) => by rw [renameStmt, bse_rE sc, bse_rArms arms, bse_rB b]
  | .if_ x t e => by rw [renameStmt, bse_rE x, bse_rB t, bse_rB e]
  | .loop b => by rw [renameStmt, bse_rB b]
  | .continue_ => rfl
  | .return_ e => by rw [renameStmt, bse_rE e]
  | .unreachable_ => rfl

theorem bse_rArms : ∀ (arms : List Arm), renameArms id arms = arms
  | [] => rfl
  | .mk _ bs b :: arms => by rw [renameArms, bse_rB b, bse_rArms arms, bse_map_id bs]
end

theorem bse_hinj (S : String → Bool) : ∀ x y, S x = true → S y = true → id x = id y → x = y :=
  fun _ _ _ _ h => h

/-- An expression evaluates in the loop's environment as in the original one. -/
theorem bse_e {lay : Layouts} {S : String → Bool} {E U : Env} {x : Expr} {v : Val}
    (h : Ex lay (.e E x) (.v v)) (hl : LkRel id S E U)
    (hr : ∀ y ∈ refsE x, S y = true ∨ y ∉ keys E) : Ex lay (.e U x) (.v v) := by
  have := ren_sim_e id S (bse_hinj S) E x v h U hl hr
  rwa [bse_rE x] at this

theorem bse_one {lay : Layouts} {U : Env} {st : Stmt} {fl : Flow} (h : Ex lay (.s U st) (.fl fl)) :
    Ex lay (.b U [st]) (.fl fl) := by
  cases fl with
  | next e => exact Ex.bnext h Ex.bnil
  | ret _ => exact Ex.bstop h (by simp)
  | cont _ => exact Ex.bstop h (by simp)

theorem bse_app_next {lay : Layouts} : ∀ (a : List Stmt) {b : List Stmt} {U U1 : Env} {fl : Flow},
    Ex lay (.b U a) (.fl (.next U1)) → Ex lay (.b U1 b) (.fl fl) → Ex lay (.b U (a ++ b)) (.fl fl)
  | [], _, _, _, _, h1, h2 => by cases h1; exact h2
  | s :: a, _, _, _, _, h1, h2 => by
    cases h1 with
    | bnext hs ha => exact Ex.bnext hs (bse_app_next a ha h2)
    | bstop _ hne => exact absurd rfl (hne _)

theorem bse_app_stop {lay : Layouts} : ∀ (a : List Stmt) {b : List Stmt} {U : Env} {fl : Flow},
    Ex lay (.b U a) (.fl fl) → (∀ e, fl ≠ .next e) → Ex lay (.b U (a ++ b)) (.fl fl)
  | [], _, _, _, h1, hne => by cases h1; exact absurd rfl (hne _)
  | s :: a, _, _, _, h1, hne => by
    cases h1 with
    | bnext hs ha => exact Ex.bnext hs (bse_app_stop a ha hne)
    | bstop hs h => exact Ex.bstop hs h

theorem bse_holds {c : Ctx} {U U1 : Env} {Fs : List Frame}
    (hmach : c.On c.depth = false ∧ c.On "site·stack" = false ∧ ∀ v, c.On (stackOf v) = false)
    (hj : Junk id c.On U U1) (h : Holds c.sites c.single c.depth U Fs) :
    Holds c.sites c.single c.depth U1 Fs := by
  have J : ∀ k, c.On k = false → U1.lookup k = U.lookup k := by
    intro k hk; apply hj k; intro x hx e; simp only [id] at e; subst e; simp [hk] at hx
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [J _ hmach.1]; exact h1, fun i st v hi hv => ?_, fun hs => ?_⟩
  · rw [J _ (hmach.2.2 v)]; exact h2 i st v hi hv
  · rw [J _ hmach.2.1]; exact h3 hs

theorem bse_mach {c : Ctx} {B : List String} {E U E1 U1 : Env}
    (hr : ren_Rel id c.On B E U E1 U1) (hB : ∀ x ∈ B, c.On x = true) (hm : MachKeys c U) :
    MachKeys c U1 := by
  obtain ⟨_, _, _, _, kP, _, f, g⟩ := hr
  intro k hk
  rw [f] at hk
  rcases List.mem_append.mp hk with hk | hk
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hk; exact Or.inl (hB x (g x hx))
  · exact hm k hk

theorem bse_findArm {c : Ctx} {cc : String} : ∀ {arms arms' : List Arm}, BaseArms c arms arms' →
    (∀ {c' : String} {bs : List (String × String)} {b : List Stmt},
      findArm arms cc = some (.mk c' bs b) →
      ∃ b', findArm arms' cc = some (.mk c' bs b') ∧ BaseB c b b') ∧
    (findArm arms cc = none → findArm arms' cc = none)
  | [], _, h => by cases h; exact ⟨fun h => by simp [findArm] at h, fun _ => rfl⟩
  | .mk k bs b :: arms, _, h => by
    cases h with
    | cons hb ha =>
      obtain ⟨ih1, ih2⟩ := bse_findArm ha
      by_cases hk : k = cc
      · subst hk
        refine ⟨fun hf => ?_, fun hf => ?_⟩
        · simp [findArm] at hf ⊢
          obtain ⟨rfl, rfl, rfl⟩ := hf
          exact ⟨_, ⟨rfl, rfl, rfl⟩, hb⟩
        · simp [findArm] at hf
      · have e1 : findArm (.mk k bs b :: arms) cc = findArm arms cc := by
          simp [findArm, hk]
        rename_i b' arms'
        have e2 : findArm (.mk k bs b' :: arms') cc = findArm arms' cc := by
          simp [findArm, hk]
        rw [e1, e2]; exact ⟨ih1, ih2⟩

theorem bse_lf_arm {cc : String} : ∀ {arms : List Arm} {c' : String} {bs : List (String × String)}
    {b : List Stmt}, loopFreeArms arms = true → findArm arms cc = some (.mk c' bs b) →
    loopFreeB b = true
  | [], _, _, _, _, h => by simp [findArm] at h
  | .mk k bs0 b0 :: arms, c', bs, b, hl, hf => by
    simp only [loopFreeArms, Bool.and_eq_true] at hl
    simp only [findArm, List.find?_cons] at hf
    split at hf
    · cases hf; exact hl.1
    · exact bse_lf_arm hl.2 hf

/-- What `base_sim` concludes, for the target code `tgt`. -/
def bse_Res (c : Ctx) (lay : Layouts) (E U : Env) (B : List String) (tgt : List Stmt)
    (fl : Flow) : Prop :=
  ((∀ v, fl ≠ .ret v) →
    ∃ fl', Ex lay (.b U tgt) (.fl fl') ∧ ren_FR id c.On B E U fl fl') ∧
  (∀ v, fl = .ret v → ∀ (Fs : List Frame) (R : Val),
    (∀ fr ∈ Fs, FrameOk c.tyOf c.sites c.OnR fr) →
    UnwRel lay c.fd.ret c.sites v Fs R → Holds c.sites c.single c.depth U Fs →
    ∃ R', Ex lay (.b U tgt) (.fl (.ret R')) ∧ coerce c.fd.ret R' = coerce c.fd.ret R)

def bse_Mot (c : Ctx) (lay : Layouts) : G → O → Prop
  | .s E st, .fl fl => loopFreeS st = true → ∀ s', BaseS c st s' → ∀ U,
      ren_Pre id c.On E U (bindersS st) (refsS st) → MachKeys c U →
      bse_Res c lay E U (bindersS st) s' fl
  | .b E bl, .fl fl => loopFreeB bl = true → ∀ bl', BaseB c bl bl' → ∀ U,
      ren_Pre id c.On E U (bindersB bl) (refsB bl) → MachKeys c U →
      bse_Res c lay E U (bindersB bl) bl' fl
  | _, _ => True

/-- A statement kept as it is (no `return`, `if`, `match` at its top, no loop). -/
theorem bse_other {c : Ctx} {lay : Layouts} {E U : Env} {st : Stmt} {fl : Flow}
    (h : Ex lay (.s E st) (.fl fl)) (hid : renameStmt id st = st)
    (hP : ren_Pre id c.On E U (bindersS st) (refsS st)) (hnr : ∀ v, fl ≠ .ret v) :
    bse_Res c lay E U (bindersS st) [st] fl := by
  obtain ⟨fl', h1, h2⟩ := ren_aux id c.On (bse_hinj c.On) h U hP
  rw [hid] at h1
  exact ⟨fun _ => ⟨fl', bse_one h1, h2⟩, fun v hv => absurd hv (hnr v)⟩

theorem bse_trim_ret {E : Env} {fl : Flow} {v : Val} (h : trimFlow E fl = .ret v) : fl = .ret v := by
  cases fl <;> simp [trimFlow] at h ⊢; exact h

theorem bse_trim_nr {E : Env} {fl : Flow} (h : ∀ v, trimFlow E fl ≠ .ret v) : ∀ v, fl ≠ .ret v := by
  intro v hv; subst hv; exact h v rfl

theorem bse_aux {lay : Layouts} (c : Ctx) (hsv : SavedOk c)
    (hmach : c.On c.depth = false ∧ c.On "site·stack" = false ∧ ∀ v, c.On (stackOf v) = false)
    {g : G} {o : O} (h : Ex lay g o) : bse_Mot c lay g o := by
  have hinj := bse_hinj c.On
  induction h with
  | var => trivial
  | lit => trivial
  | prim => trivial
  | and_t => trivial
  | and_f => trivial
  | or_t => trivial
  | or_f => trivial
  | field => trivial
  | construct => trivial
  | lnil => trivial
  | lcons => trivial
  | fnil => trivial
  | fcons => trivial
  | lp_ret => trivial
  | lp_next => trivial
  | @let_ E n t e x he _ =>
    intro _ s' hs U hP _
    cases hs with
    | other => exact bse_other (Ex.let_ he) (bse_rS _) hP (by simp)
  | @var_ E n t e x he _ =>
    intro _ s' hs U hP _
    cases hs with
    | other => exact bse_other (Ex.var_ he) (bse_rS _) hP (by simp)
  | @declare E n t =>
    intro _ s' hs U hP _
    cases hs with
    | other => exact bse_other Ex.declare (bse_rS _) hP (by simp)
  | @assign E ts vs hf hmem _ =>
    intro _ s' hs U hP _
    cases hs with
    | other => exact bse_other (Ex.assign hf hmem) (bse_rS _) hP (by simp)
  | @cont E =>
    intro _ s' hs U hP _
    cases hs with
    | other => exact bse_other Ex.cont (bse_rS _) hP (by simp)
  | loop => intro hlf; simp [loopFreeS] at hlf
  | @ret E e x he _ =>
    intro _ s' hs U hP hM
    cases hs with
    | other h1 _ _ => exact (h1 e rfl).elim
    | ret hcopy =>
      refine ⟨fun hne => (hne x rfl).elim, fun v hv Fs R hF hU hH => ?_⟩
      cases hv
      obtain ⟨result, site, names, rfl, hfit, hnd, hfresh⟩ := hcopy
      refine unw_copy (On := c.OnR) (by simp [Ctx.single]) hsv hfit hnd ?_ U Fs x R hP.2.2.1 ?_
        hH hF (bse_e he hP.1 (ren_Pre_e hP (fun y hy => by simpa [refsS] using hy))) hU
      · intro k hk hon
        obtain ⟨h1, _, _, _, h5⟩ := hfresh k hk
        rcases hon with hon | ⟨st, hst, rfl⟩
        · exact h1 hon
        · exact h5 st hst rfl
      · intro k hk hkU
        obtain ⟨h1, h2, h3, h4, _⟩ := hfresh k hk
        rcases hM k hkU with h | h | h | ⟨w, h⟩
        · exact h1 h
        · exact h2 h
        · exact h3 h
        · exact h4 w h
  | @if_t E cnd t e fl hc _ _ ihb =>
    intro hlf s' hs U hP hM
    cases hs with
    | other _ h2 _ => exact (h2 _ _ _ rfl).elim
    | @if_ _ _ t' _ e' hbt _ =>
      simp only [loopFreeS, Bool.and_eq_true] at hlf
      have hc' := bse_e hc hP.1 (ren_Pre_e hP (fun x hx => by simp [refsS, hx]))
      obtain ⟨r1, r2⟩ := ihb hlf.1 t' hbt U (ren_Pre_sub hP (by simp [bindersS])
        (fun x hx => by simp [refsS, hx])) hM
      refine ⟨fun hne => ?_, fun v hv Fs R hF hU hH => ?_⟩
      · obtain ⟨fl', hex, hfr⟩ := r1 (bse_trim_nr hne)
        exact ⟨_, bse_one (Ex.if_t hc' hex), ren_FR_mono (by simp) (ren_FR_trim hinj hP.1
          (fun x hx => (hP.2.2.2.1 x (by simp [bindersS, hx])).1) hfr)⟩
      · obtain ⟨R', hex, hcR⟩ := r2 v (bse_trim_ret hv) Fs R hF hU hH
        exact ⟨R', bse_one (Ex.if_t (fl := .ret R') hc' hex), hcR⟩
  | @if_f E cnd t e fl hc _ _ ihb =>
    intro hlf s' hs U hP hM
    cases hs with
    | other _ h2 _ => exact (h2 _ _ _ rfl).elim
    | @if_ _ _ t' _ e' _ hbe =>
      simp only [loopFreeS, Bool.and_eq_true] at hlf
      have hc' := bse_e hc hP.1 (ren_Pre_e hP (fun x hx => by simp [refsS, hx]))
      obtain ⟨r1, r2⟩ := ihb hlf.2 e' hbe U (ren_Pre_sub hP (by simp [bindersS])
        (fun x hx => by simp [refsS, hx])) hM
      refine ⟨fun hne => ?_, fun v hv Fs R hF hU hH => ?_⟩
      · obtain ⟨fl', hex, hfr⟩ := r1 (bse_trim_nr hne)
        exact ⟨_, bse_one (Ex.if_f hc' hex), ren_FR_mono (by simp) (ren_FR_trim hinj hP.1
          (fun x hx => (hP.2.2.2.1 x (by simp [bindersS, hx])).1) hfr)⟩
      · obtain ⟨R', hex, hcR⟩ := r2 v (bse_trim_ret hv) Fs R hF hU hH
        exact ⟨R', bse_one (Ex.if_f (fl := .ret R') hc' hex), hcR⟩
  | @match_arm E sc ty arms d v cc c' fs binds body E' fl hsc hctor hfind hbind _ _ ihbody =>
    intro hlf s' hs U hP hM
    cases hs with
    | other _ _ h3 => exact (h3 _ _ _ _ rfl).elim
    | @match_ _ _ _ arms' _ d' hA _ =>
      have hlfA : loopFreeArms arms = true := by
        cases d <;> simp only [loopFreeS, Bool.and_eq_true, Bool.and_true] at hlf <;>
          first | exact hlf | exact hlf.1
      obtain ⟨body', hfind', hbb⟩ := (bse_findArm hA).1 hfind
      obtain ⟨hsub, hrsub⟩ := ren_arm_sub arms hfind
      have hsubS : (binds.map (·.2) ++ bindersB body).Sublist (bindersS (.match_ sc ty arms d)) :=
        hsub.trans (ren_match_binders sc ty arms d)
      have hnd := hP.2.2.2.2.1.sublist hsubS
      obtain ⟨U', hbind', hrel⟩ := ren_bind (B := []) hinj fs binds E U E'
        (ren_Rel_refl hP.1 hP.2.1 hP.2.2.1)
        (fun x hx => hP.2.2.2.1 x (hsubS.subset (List.mem_append_left _ hx)))
        (List.nodup_append.mp hnd).1 hbind
      rw [bse_map_id] at hbind'
      have hRs : ∀ x ∈ refsB body, x ∈ refsS (.match_ sc ty arms d) := by
        intro x hx; exact ren_match_refs sc ty arms d x (Or.inr (hrsub x hx))
      have hPb : ren_Pre id c.On E' U' (bindersB body) (refsB body) :=
        ren_Pre_next hP hrel ((List.sublist_append_right _ _).trans hsubS) hRs
          (fun x hx => by
            simp only [List.append_nil] at hx
            exact hsubS.subset (List.mem_append_left _ hx))
          (fun x hx hx' => by
            simp only [List.append_nil] at hx
            exact (List.nodup_append.mp hnd).2.2 x hx x hx' rfl)
      have hM' : MachKeys c U' := bse_mach hrel (fun x hx => by
        simp only [List.append_nil] at hx
        exact (hP.2.2.2.1 x (hsubS.subset (List.mem_append_left _ hx))).1) hM
      have hsc' := bse_e hsc hP.1 (ren_Pre_e hP (fun x hx =>
        ren_match_refs sc ty arms d x (Or.inl hx)))
      obtain ⟨r1, r2⟩ := ihbody (bse_lf_arm hlfA hfind) body' hbb U' hPb hM'
      refine ⟨fun hne => ?_, fun v hv Fs R hF hU hH => ?_⟩
      · obtain ⟨fl', hex, hfr⟩ := r1 (bse_trim_nr hne)
        refine ⟨_, bse_one (Ex.match_arm hsc' hctor hfind' hbind' hex), ?_⟩
        have h2 := ren_FR_trans hrel hfr
        exact ren_FR_mono (by simp) (ren_FR_trim hinj hP.1 (fun x hx => (hP.2.2.2.1 x
          (hsubS.subset (by simp only [List.append_nil, List.mem_append] at hx ⊢; exact hx.symm))).1) h2)
      · obtain ⟨R', hex, hcR⟩ := r2 v (bse_trim_ret hv) Fs R hF hU
          (bse_holds hmach hrel.2.2.2.1 hH)
        exact ⟨R', bse_one (Ex.match_arm (fl := .ret R') hsc' hctor hfind' hbind' hex), hcR⟩
  | @match_dflt E sc ty arms b v cc fs fl hsc hctor hfind _ _ ihb =>
    intro hlf s' hs U hP hM
    cases hs with
    | other _ _ h3 => exact (h3 _ _ _ _ rfl).elim
    | @match_ _ _ _ arms' _ d' hA hO =>
      cases hO with
      | @some _ b' hbb =>
        have hlfb : loopFreeB b = true := by
          simp only [loopFreeS, Bool.and_eq_true] at hlf; exact hlf.2
        have hfind' := (bse_findArm hA).2 hfind
        have hsc' := bse_e hsc hP.1 (ren_Pre_e hP (fun x hx => by simp [refsS, hx]))
        obtain ⟨r1, r2⟩ := ihb hlfb b' hbb U (ren_Pre_sub hP (by simp [bindersS])
          (fun x hx => by simp [refsS, hx])) hM
        refine ⟨fun hne => ?_, fun v hv Fs R hF hU hH => ?_⟩
        · obtain ⟨fl', hex, hfr⟩ := r1 (bse_trim_nr hne)
          exact ⟨_, bse_one (Ex.match_dflt hsc' hctor hfind' hex), ren_FR_mono (by simp)
            (ren_FR_trim hinj hP.1 (fun x hx => (hP.2.2.2.1 x (by simp [bindersS, hx])).1) hfr)⟩
        · obtain ⟨R', hex, hcR⟩ := r2 v (bse_trim_ret hv) Fs R hF hU hH
          exact ⟨R', bse_one (Ex.match_dflt (fl := .ret R') hsc' hctor hfind' hex), hcR⟩
  | @bnil E =>
    intro _ bl' hB U hP _
    cases hB
    exact ⟨fun _ => ⟨_, Ex.bnil, ren_Rel_refl hP.1 hP.2.1 hP.2.2.1⟩, fun v hv => by cases hv⟩
  | @bnext E E' st rest fl _ _ ihst ihrest =>
    intro hlf bl' hB U hP hM
    cases hB with
    | @cons _ s' _ rest' hs hr =>
      simp only [loopFreeB, Bool.and_eq_true] at hlf
      obtain ⟨q1, _⟩ := ihst hlf.1 s' hs U (ren_Pre_sub hP (by simp [bindersB])
        (fun x hx => by simp [refsB, hx])) hM
      obtain ⟨fl1, hex1, hfr1⟩ := q1 (by simp)
      cases fl1 with
      | ret _ => exact hfr1.elim
      | cont _ => exact hfr1.elim
      | next U1 =>
        have hnd : (bindersS st ++ bindersB rest).Nodup := by
          have := hP.2.2.2.2.1; simpa [bindersB] using this
        have hM1 : MachKeys c U1 := bse_mach hfr1
          (fun x hx => (hP.2.2.2.1 x (by simp [bindersB, hx])).1) hM
        obtain ⟨r1, r2⟩ := ihrest hlf.2 rest' hr U1 (ren_Pre_next hP hfr1 (by simp [bindersB])
          (fun x hx => by simp [refsB, hx]) (fun x hx => by simp [bindersB, hx])
          (fun x hx hx' => (List.nodup_append.mp hnd).2.2 x hx x hx' rfl)) hM1
        refine ⟨fun hne => ?_, fun v hv Fs R hF hU hH => ?_⟩
        · obtain ⟨fl', hex2, hfr⟩ := r1 hne
          refine ⟨fl', bse_app_next s' hex1 hex2, ?_⟩
          exact ren_FR_mono (fun x hx => by
            simp only [bindersB, List.mem_append] at hx ⊢; exact hx.symm) (ren_FR_trans hfr1 hfr)
        · obtain ⟨R', hex2, hcR⟩ := r2 v hv Fs R hF hU (bse_holds hmach hfr1.2.2.2.1 hH)
          exact ⟨R', bse_app_next s' hex1 hex2, hcR⟩
  | @bstop E st rest fl _ hne ih =>
    intro hlf bl' hB U hP hM
    cases hB with
    | @cons _ s' _ rest' hs hr =>
      simp only [loopFreeB, Bool.and_eq_true] at hlf
      obtain ⟨q1, q2⟩ := ih hlf.1 s' hs U (ren_Pre_sub hP (by simp [bindersB])
        (fun x hx => by simp [refsB, hx])) hM
      refine ⟨fun hnr => ?_, fun v hv Fs R hF hU hH => ?_⟩
      · obtain ⟨fl', hex, hfr⟩ := q1 hnr
        refine ⟨fl', bse_app_stop s' hex ?_, ren_FR_mono (fun x hx => by simp [bindersB, hx]) hfr⟩
        intro e he; subst he
        cases fl with
        | next e' => exact hne e' rfl
        | ret _ => exact hfr.elim
        | cont _ => exact hfr.elim
      · obtain ⟨R', hex, hcR⟩ := q2 v hv Fs R hF hU hH
        exact ⟨R', bse_app_stop s' hex (by simp), hcR⟩

theorem base_sim {lay : Layouts} (c : Ctx) (hsv : SavedOk c)
    (hmach : c.On c.depth = false ∧ c.On "site·stack" = false ∧ ∀ v, c.On (stackOf v) = false) :
    ∀ (E : Env) (bl : List Stmt) (fl : Flow), Ex lay (.b E bl) (.fl fl) →
      ∀ bl', BaseB c bl bl' → ∀ U, LkRel id c.On E U → (keys E).Nodup → (keys U).Nodup →
      (∀ x ∈ bindersB bl, c.On x = true ∧ x ∉ keys E) → (bindersB bl).Nodup →
      (∀ x ∈ refsB bl, c.On x = true ∨ (x ∉ keys E ∧ x ∉ bindersB bl)) → MachKeys c U →
      loopFreeB bl = true →
      ((∀ v, fl ≠ .ret v) →
        ∃ fl', Ex lay (.b U bl') (.fl fl') ∧ ren_FR id c.On (bindersB bl) E U fl fl') ∧
      (∀ v, fl = .ret v → ∀ (Fs : List Frame) (R : Val),
        (∀ fr ∈ Fs, FrameOk c.tyOf c.sites c.OnR fr) →
        UnwRel lay c.fd.ret c.sites v Fs R → Holds c.sites c.single c.depth U Fs →
        ∃ R', Ex lay (.b U bl') (.fl (.ret R')) ∧ coerce c.fd.ret R' = coerce c.fd.ret R) := by
  intro E bl fl h bl' hB U hl hE hU hBd hBn hR hM hlf
  exact bse_aux c hsv hmach h hlf bl' hB U ⟨hl, hE, hU, hBd, hBn, hR⟩ hM

end Correctness.Passes.UR
