import Correctness.Passes.UnrecurseSimInv

/-!
# Unrecurse: the loop does what the recursion did

The rewritten function runs its loop from an environment `T` holding the parameters, the
depth and the stacks (`TopInv`: the frames `Fs` of the calls in progress). `loop_sim`: if
the original body returns `w` on the arguments `vs` (a `Rec` derivation), the loop returns
what the frames owe on `w` (`UnwRel`). The proof goes by induction on the depth of the
recursion, and inside it by induction on `Rewrites`, the relation between the original body
and the loop's code (`sim_blk`): code with no self call runs as it did (`base_sim`), a call
site pushes a frame and starts the next trip with the call's arguments (`sr_site`), whose run
is the induction hypothesis.
-/

namespace Correctness.Passes.UR

open Leanto.IR Leanto.IR.Eval Correctness.Eval Correctness.Passes

/-- The parameters' names. -/
abbrev Ctx.P (c : Ctx) : List String := c.fd.params.map (·.1)

/-- What the simulation assumes of the function and its rewrite. `Mk` are the loop's own
variables (the depth and the stacks). -/
structure SimHyp (c : Ctx) (Mk : List String) : Prop where
  sv : SavedOk c
  mach : c.On c.depth = false ∧ c.On "site·stack" = false ∧ ∀ v, c.On (stackOf v) = false
  dep : ∀ v, c.depth ≠ stackOf v
  mkm : ∀ k ∈ Mk, k = c.depth ∨ k = "site·stack" ∨ ∃ v, k = stackOf v
  pOn : ∀ p ∈ c.P, c.On p = true
  pNd : c.P.Nodup
  /-- The parameters' types do not change their arguments (the loop assigns them, the
  original binds them with `coerce`). -/
  coeP : ∀ pt ∈ c.fd.params, ∀ v, coerce pt.2 v = v
  /-- Nor do the saved variables' types (the unwinding loop pops them with `let`). -/
  coeS : ∀ st ∈ c.sites, ∀ v ∈ st.saved, ∀ a, coerce (c.tyOf v).get! a = a
  rv : ∀ st ∈ c.sites, c.On st.rv = false

theorem SimHyp.mkOff {c : Ctx} {Mk : List String} (sh : SimHyp c Mk) : ∀ k ∈ Mk, c.On k = false := by
  intro k hk
  rcases sh.mkm k hk with rfl | rfl | ⟨v, rfl⟩
  · exact sh.mach.1
  · exact sh.mach.2.1
  · exact sh.mach.2.2 v

/-- The loop's environment at the top of a trip: the machine's variables and the
parameters, the parameters holding `vs`, the stacks holding the frames `Fs`. -/
def TopInv (c : Ctx) (Mk : List String) (T : Env) (vs : List Val) (Fs : List Frame) : Prop :=
  keys T = Mk ++ c.P ∧ (keys T).Nodup ∧ LkRel id c.On (bindParams c.fd.params vs) T ∧
  Holds c.sites c.single c.depth T Fs ∧ (∀ fr ∈ Fs, FrameOk c.tyOf c.sites c.OnR fr) ∧
  (∀ x ∈ vs, DD x) ∧ vs.length = c.fd.params.length

/-- The statement proved by induction on the recursion's depth `n`. -/
def LoopGoal (lay : Layouts) (c : Ctx) (B : List Stmt) (Mk : List String) (n : Nat) : Prop :=
  ∀ vs w, Rec lay c.fd n vs w → ∀ T Fs R, TopInv c Mk T vs Fs →
    UnwRel lay c.fd.ret c.sites w Fs R →
    ∃ R', Ex lay (.lp T B) (.fl (.ret R')) ∧ coerce c.fd.ret R' = coerce c.fd.ret R

/-- How a trip's code ends when the original returned: the whole recursion's result, or a
jump to the next trip from which the loop returns it. -/
def Fin (lay : Layouts) (c : Ctx) (B : List Stmt) (Mk : List String) (R : Val) (fl : Flow) : Prop :=
  (∃ R', fl = .ret R' ∧ coerce c.fd.ret R' = coerce c.fd.ret R) ∨
  (∃ U2, fl = .cont U2 ∧ (Mk ++ c.P).length ≤ U2.length ∧
    ∃ R', Ex lay (.lp (U2.drop (U2.length - (Mk ++ c.P).length)) B) (.fl (.ret R')) ∧
      coerce c.fd.ret R' = coerce c.fd.ret R)

theorem fin_trim {lay : Layouts} {c : Ctx} {B : List Stmt} {Mk : List String} {R : Val} {fl : Flow}
    (h : Fin lay c B Mk R fl) (U : Env) (hU : (Mk ++ c.P).length ≤ U.length) :
    Fin lay c B Mk R (trimFlow U fl) := by
  rcases h with ⟨R', rfl, hc⟩ | ⟨U2, rfl, hl, R', hx, hc⟩
  · exact .inl ⟨R', rfl, hc⟩
  · refine .inr ⟨U2.drop (U2.length - U.length), rfl, ?_, R', ?_, hc⟩
    · rw [List.length_drop]; omega
    · rw [List.drop_drop, List.length_drop]
      have : U2.length - U.length + (U2.length - (U2.length - U.length) - (Mk ++ c.P).length) =
          U2.length - (Mk ++ c.P).length := by omega
      rw [this]; exact hx

theorem fin_nn {lay : Layouts} {c : Ctx} {B : List Stmt} {Mk : List String} {R : Val} {fl : Flow}
    (h : Fin lay c B Mk R fl) : ∀ e, fl ≠ .next e := by
  rcases h with ⟨R', rfl, _⟩ | ⟨U2, rfl, _⟩ <;> simp

/-- What holds of a block of the original function and the loop's environment, before it. -/
structure BInv (c : Ctx) (Mk : List String) (bound : List String) (E U : Env) (bl : List Stmt) :
    Prop where
  pre : ren_Pre id c.On E U (bindersB bl) (refsB bl)
  shape : ∃ kP, keys E = kP ++ c.P ∧ keys U = kP ++ (Mk ++ c.P)
  kon : ∀ k ∈ keys E, c.On k = true
  bnd : ∀ x, x ∈ keys E ↔ x ∈ bound
  ron : ∀ x ∈ refsB bl, c.On x = true
  lf : loopFreeB bl = true
  nc : noContB bl = true
  sf : selfB c.fd.name bl = true
  nd : noDeclB bl = true
  dd : EnvDD E

/-- What the simulation of a block concludes. -/
def BRes (lay : Layouts) (c : Ctx) (B : List Stmt) (Mk : List String) (E U : Env)
    (bl bl' : List Stmt) (fl : Flow) : Prop :=
  (∀ E1, fl = .next E1 → ∃ U1, Ex lay (.b U bl') (.fl (.next U1)) ∧
    ren_Rel id c.On (bindersB bl) E U E1 U1 ∧ EnvDD E1) ∧
  (∀ v, fl = .ret v → ∀ (Fs : List Frame) (R : Val), (∀ fr ∈ Fs, FrameOk c.tyOf c.sites c.OnR fr) →
    UnwRel lay c.fd.ret c.sites v Fs R → Holds c.sites c.single c.depth U Fs →
    ∃ fl', Ex lay (.b U bl') (.fl fl') ∧ Fin lay c B Mk R fl')

/-- The motive of the induction on `Rewrites`. -/
def Mot (lay : Layouts) (c : Ctx) (B : List Stmt) (Mk : List String) (n : Nat)
    (bound : List String) (bl bl' : List Stmt) : Prop :=
  ∀ E fl, ExS lay c.fd (Rec lay c.fd n) (.b E bl) (.fl fl) → ∀ U, BInv c Mk bound E U bl →
    BRes lay c B Mk E U bl bl' fl

/-! ## The invariant -/

section
variable {c : Ctx} {Mk : List String}

theorem BInv.mach (sh : SimHyp c Mk) {bound : List String} {E U : Env} {bl : List Stmt}
    (h : BInv c Mk bound E U bl) : MachKeys c U := by
  intro k hk
  obtain ⟨kP, hE, hU⟩ := h.shape
  rw [hU] at hk
  rcases List.mem_append.mp hk with hk | hk
  · exact .inl (h.kon k (by rw [hE]; exact List.mem_append_left _ hk))
  · rcases List.mem_append.mp hk with hk | hk
    · rcases sh.mkm k hk with h1 | h1 | h1
      · exact .inr (.inl h1)
      · exact .inr (.inr (.inl h1))
      · exact .inr (.inr (.inr h1))
    · exact .inl (sh.pOn k hk)

theorem BInv.len {bound : List String} {E U : Env} {bl : List Stmt} (h : BInv c Mk bound E U bl) :
    (Mk ++ c.P).length ≤ U.length := by
  obtain ⟨kP, _, hU⟩ := h.shape
  have := congrArg List.length hU
  simp only [keys, List.length_map, List.length_append] at this ⊢
  omega

/-- The invariant for a part of the block, in the same environments. -/
theorem BInv.sub {bound : List String} {E U : Env} {bl bl2 : List Stmt}
    (h : BInv c Mk bound E U bl) (hB : (bindersB bl2).Sublist (bindersB bl))
    (hR : ∀ x ∈ refsB bl2, x ∈ refsB bl) (hlf : loopFreeB bl2 = true) (hnc : noContB bl2 = true)
    (hsf : selfB c.fd.name bl2 = true) (hnd : noDeclB bl2 = true) : BInv c Mk bound E U bl2 :=
  ⟨ren_Pre_sub h.pre hB hR, h.shape, h.kon, h.bnd, fun x hx => h.ron x (hR x hx), hlf, hnc, hsf, hnd,
    h.dd⟩

/-- The invariant for the rest of a block, after its first statement went on. -/
theorem BInv.next {bound : List String} {E U E1 U1 : Env} {s : Stmt} {rest : List Stmt}
    {B1 : List String} (h : BInv c Mk bound E U (s :: rest)) (hr : ren_Rel id c.On B1 E U E1 U1)
    (hB1 : ∀ x ∈ B1, x ∈ bindersS s) (hk : ∀ kQ, keys E1 = kQ ++ keys E → kQ = bindsOf s)
    (hdd : EnvDD E1) : BInv c Mk (bindsOf s ++ bound) E1 U1 rest := by
  have hnd : (bindersS s ++ bindersB rest).Nodup := by
    have := h.pre.2.2.2.2.1; simpa [bindersB] using this
  obtain ⟨kQ, hkE, hkU, hkQ⟩ := hr.2.2.2.2
  have hkQs := hk kQ hkE
  obtain ⟨kP, hE, hU⟩ := h.shape
  have flags : loopFreeB rest = true ∧ noContB rest = true ∧ selfB c.fd.name rest = true ∧
      noDeclB rest = true := by
    have h1 := h.lf; have h2 := h.nc; have h3 := h.sf; have h4 := h.nd
    simp only [loopFreeB, noContB, selfB, noDeclB, Bool.and_eq_true] at h1 h2 h3 h4
    exact ⟨h1.2, h2.2, h3.2, h4.2⟩
  refine ⟨ren_Pre_next h.pre hr (by simp [bindersB]) (fun x hx => by simp [refsB, hx])
      (fun x hx => by simp [bindersB, hB1 x hx])
      (fun x hx hx' => (List.nodup_append.mp hnd).2.2 x (hB1 x hx) x hx' rfl),
    ⟨kQ ++ kP, by rw [hkE, hE, List.append_assoc], by rw [hkU, hU, List.map_id, List.append_assoc]⟩,
    fun k hk' => ?_, fun x => ?_, fun x hx => h.ron x (by simp [refsB, hx]),
    flags.1, flags.2.1, flags.2.2.1, flags.2.2.2, hdd⟩
  · rw [hkE] at hk'
    rcases List.mem_append.mp hk' with hk' | hk'
    · exact (h.pre.2.2.2.1 k (by simp [bindersB, hB1 k (hkQ k hk')])).1
    · exact h.kon k hk'
  · rw [hkE, ← hkQs, List.mem_append, List.mem_append, h.bnd x]

end

/-! ## The cases of `Rewrites` -/

section
variable {lay : Layouts} {c : Ctx} {B : List Stmt} {Mk : List String} {n : Nat}

theorem sim_nil {bound : List String} : Mot lay c B Mk n bound [] [] := by
  intro E fl hex U hI
  rw [si_nil hex]
  exact ⟨fun E1 h => by
      cases h
      exact ⟨U, Ex.bnil, ren_Rel_refl hI.pre.1 hI.pre.2.1 hI.pre.2.2.1, hI.dd⟩,
    fun v h => by cases h⟩

theorem sim_ex_one {E E1 : Env} {s : Stmt} (h : Ex lay (.b E [s]) (.fl (.next E1))) :
    Ex lay (.s E s) (.fl (.next E1)) := by
  generalize hg : G.b E [s] = g at h
  generalize ho : O.fl (.next E1) = o at h
  cases h with
  | bnext h1 h2 =>
    cases hg; cases ho
    generalize hg2 : G.b _ [] = g2 at h2
    generalize ho2 : O.fl (.next E1) = o2 at h2
    cases h2 <;> cases hg2
    cases ho2; exact h1
  | bstop _ hn => cases hg; cases ho; exact absurd rfl (hn _)
  | _ => cases hg

/-- A statement with no self call. -/
theorem sim_plain (sh : SimHyp c Mk) {bound : List String} {s : Stmt} {s' rest rest' : List Stmt}
    (h0 : selfCallsStmt c.fd.name s = some 0) (hs : BaseS c s s')
    (ih : Mot lay c B Mk n (bindsOf s ++ bound) rest rest') :
    Mot lay c B Mk n bound (s :: rest) (s' ++ rest') := by
  intro E fl hex U hI
  have h1 := hI.lf; have h2 := hI.nc; have h3 := hI.sf; have h4 := hI.nd
  simp only [loopFreeB, noContB, selfB, noDeclB, Bool.and_eq_true] at h1 h2 h3 h4
  have hcl : cleanS (fun _ => true) s = true := sa_cleanS _ s h3.1 h0
  have hIs : BInv c Mk bound E U [s] := hI.sub (by simp [bindersB])
    (fun x hx => by simp [refsB] at hx ⊢; exact .inl hx) (by simp [loopFreeB, h1.1])
    (by simp [noContB, h2.1]) (by simp [selfB, h3.1]) (by simp [noDeclB, h4.1])
  have hbs : BaseB c [s] (s' ++ []) := BaseB.cons hs BaseB.nil
  have run := fun fl1 (hb : Ex lay (.b E [s]) (.fl fl1)) =>
    base_sim c sh.sv sh.mach E [s] fl1 hb (s' ++ []) hbs U hIs.pre.1 hIs.pre.2.1 hIs.pre.2.2.1
      hIs.pre.2.2.2.1 hIs.pre.2.2.2.2.1 (fun x hx => .inl (hIs.ron x hx)) (hIs.mach sh) hIs.lf
  rcases si_cons hex with ⟨E1, hx1, hx2⟩ | ⟨hx1, hne⟩
  · have hb1 : Ex lay (.b E [s]) (.fl (.next E1)) :=
      ex_of_exs_clean.2 E [s] _ (si_one hx1) (by simp [cleanB, hcl])
    obtain ⟨q1, _⟩ := run _ hb1
    obtain ⟨fl1', hx1', hfr⟩ := q1 (by simp)
    cases fl1' with
    | ret _ => exact hfr.elim
    | cont _ => exact hfr.elim
    | next U1 =>
      have hs1 := sim_ex_one hb1
      have hI1 : BInv c Mk (bindsOf s ++ bound) E1 U1 rest :=
        hI.next hfr (fun x hx => by simpa [bindersB] using hx) (sa_keys_stmt hs1 h1.1)
          (sa_dd hs1 hI.dd h4.1)
      obtain ⟨r1, r2⟩ := ih E1 fl hx2 U1 hI1
      rw [List.append_nil] at hx1'
      refine ⟨fun E2 hE2 => ?_, fun v hv Fs R hF hU hH => ?_⟩
      · obtain ⟨U2, hx3, hr3, hdd3⟩ := r1 E2 hE2
        refine ⟨U2, bse_app_next s' hx1' hx3, ren_Rel_mono (fun x hx => ?_) (ren_Rel_trans hfr hr3),
          hdd3⟩
        simp only [bindersB, List.mem_append, List.append_nil] at hx ⊢
        exact hx.symm
      · obtain ⟨fl', hx3, hfin⟩ := r2 v hv Fs R hF hU (bse_holds sh.mach hfr.2.2.2.1 hH)
        exact ⟨fl', bse_app_next s' hx1' hx3, hfin⟩
  · have hb1 : Ex lay (.b E [s]) (.fl fl) :=
      ex_of_exs_clean.2 E [s] _ (si_one hx1) (by simp [cleanB, hcl])
    refine ⟨fun E1 hE1 => absurd hE1 (hne E1), fun v hv Fs R hF hU hH => ?_⟩
    obtain ⟨_, q2⟩ := run _ hb1
    obtain ⟨R', hx, hc⟩ := q2 v hv Fs R hF hU hH
    rw [List.append_nil] at hx
    exact ⟨.ret R', bse_app_stop s' hx (by simp), .inl ⟨R', rfl, hc⟩⟩

/-- What the simulation of a statement with self calls inside (an `if` or a `match`)
concludes. -/
def SRes (lay : Layouts) (c : Ctx) (B : List Stmt) (Mk : List String) (E U : Env) (s'' : Stmt)
    (fl : Flow) : Prop :=
  (∀ E1, fl = .next E1 → ∃ U1, Ex lay (.s U s'') (.fl (.next U1)) ∧
    ren_Rel id c.On [] E U E1 U1 ∧ EnvDD E1) ∧
  (∀ v, fl = .ret v → ∀ (Fs : List Frame) (R : Val), (∀ fr ∈ Fs, FrameOk c.tyOf c.sites c.OnR fr) →
    UnwRel lay c.fd.ret c.sites v Fs R → Holds c.sites c.single c.depth U Fs →
    ∃ fl', Ex lay (.s U s'') (.fl fl') ∧ Fin lay c B Mk R fl')

/-- A statement simulated by `SRes`, then the rest of the block. -/
theorem sim_seq (sh : SimHyp c Mk) {bound : List String} {s s'' : Stmt} {rest rest' : List Stmt}
    (hb : bindsOf s = [])
    (hstep : ∀ E U fl, BInv c Mk bound E U (s :: rest) →
      ExS lay c.fd (Rec lay c.fd n) (.s E s) (.fl fl) → SRes lay c B Mk E U s'' fl)
    (ih : Mot lay c B Mk n bound rest rest') :
    Mot lay c B Mk n bound (s :: rest) (s'' :: rest') := by
  intro E fl hex U hI
  rcases si_cons hex with ⟨E1, hx1, hx2⟩ | ⟨hx1, hne⟩
  · obtain ⟨U1, hs1, hr1, hdd1⟩ := (hstep E U _ hI hx1).1 E1 rfl
    have hI1 : BInv c Mk (bindsOf s ++ bound) E1 U1 rest :=
      hI.next hr1 (fun x hx => by simp at hx) (fun kQ hk => by
        have := (ren_Rel_nil hr1).1
        rw [this] at hk
        rw [hb]
        have := congrArg List.length hk
        simp only [List.length_append] at this
        exact List.eq_nil_of_length_eq_zero (by omega)) hdd1
    rw [hb, List.nil_append] at hI1
    obtain ⟨r1, r2⟩ := ih E1 fl hx2 U1 hI1
    refine ⟨fun E2 hE2 => ?_, fun v hv Fs R hF hU hH => ?_⟩
    · obtain ⟨U2, hx3, hr3, hdd3⟩ := r1 E2 hE2
      refine ⟨U2, Ex.bnext hs1 hx3, ren_Rel_mono (fun x hx => ?_) (ren_Rel_trans hr1 hr3), hdd3⟩
      simp only [bindersB, List.mem_append, List.append_nil] at hx ⊢
      exact .inr hx
    · obtain ⟨fl', hx3, hfin⟩ := r2 v hv Fs R hF hU (bse_holds sh.mach hr1.2.2.2.1 hH)
      exact ⟨fl', Ex.bnext hs1 hx3, hfin⟩
  · refine ⟨fun E1 hE1 => absurd hE1 (hne E1), fun v hv Fs R hF hU hH => ?_⟩
    obtain ⟨fl', hs1, hfin⟩ := (hstep E U _ hI hx1).2 v hv Fs R hF hU hH
    exact ⟨fl', Ex.bstop hs1 (fin_nn hfin), hfin⟩

theorem sim_trim_ret {E : Env} {fl : Flow} {v : Val} (h : trimFlow E fl = .ret v) : fl = .ret v := by
  cases fl <;> simp [trimFlow] at h ⊢; exact h

theorem sim_trim_next {E E1 : Env} {fl : Flow} (h : trimFlow E fl = .next E1) :
    ∃ E1', fl = .next E1' ∧ E1 = E1'.drop (E1'.length - E.length) := by
  cases fl with
  | next e => simp only [trimFlow, Flow.next.injEq] at h; exact ⟨e, rfl, h.symm⟩
  | cont e => simp [trimFlow] at h
  | ret v => simp [trimFlow] at h

/-- A branch of an `if` or an arm of a `match`, its result trimmed to the statement's scope. -/
theorem sim_branch (sh : SimHyp c Mk) {E U E' U' : Env} {bl bl' : List Stmt} {fl : Flow}
    {s'' : Stmt} {Bs : List String}
    (hres : BRes lay c B Mk E' U' bl bl' fl)
    (hrel : ren_Rel id c.On Bs E U E' U') (hBs : ∀ x ∈ Bs ++ bindersB bl, c.On x = true)
    (hl0 : LkRel id c.On E U) (hlen : (Mk ++ c.P).length ≤ U.length)
    (hrun : ∀ fl', Ex lay (.b U' bl') (.fl fl') → Ex lay (.s U s'') (.fl (trimFlow U fl'))) :
    SRes lay c B Mk E U s'' (trimFlow E fl) := by
  refine ⟨fun E1 hE1 => ?_, fun v hv Fs R hF hU hH => ?_⟩
  · obtain ⟨E1', rfl, rfl⟩ := sim_trim_next hE1
    obtain ⟨U1', hx, hr, hdd⟩ := hres.1 E1' rfl
    refine ⟨_, hrun _ hx, ?_, sa_dd_drop _ hdd⟩
    exact ren_Rel_trim (fun _ _ _ _ h => h) (ren_Rel_trans hrel hr) hl0
      (fun x hx => hBs x (by simp only [List.mem_append] at hx ⊢; exact hx.symm))
  · have := sim_trim_ret hv
    obtain ⟨fl', hx, hfin⟩ := hres.2 v this Fs R hF hU (bse_holds sh.mach hrel.2.2.2.1 hH)
    exact ⟨_, hrun _ hx, fin_trim hfin U hlen⟩

/-- An `if` with self calls in its branches. -/
theorem sim_if (sh : SimHyp c Mk) {bound : List String} {x : Expr} {t t' e e' rest rest' : List Stmt}
    (h0 : selfCallsExpr c.fd.name x = some 0)
    (iht : Mot lay c B Mk n bound t t') (ihe : Mot lay c B Mk n bound e e')
    (ihr : Mot lay c B Mk n bound rest rest') :
    Mot lay c B Mk n bound (.if_ x t e :: rest) (.if_ x t' e' :: rest') := by
  refine sim_seq sh rfl (fun E U fl hI hx => ?_) ihr
  have h1 := hI.lf; have h2 := hI.nc; have h3 := hI.sf; have h4 := hI.nd
  simp only [loopFreeB, noContB, selfB, noDeclB, loopFreeS, noContS, selfS, noDeclS,
    Bool.and_eq_true] at h1 h2 h3 h4
  have hxr : ∀ y ∈ refsE x, c.On y = true ∨ y ∉ keys E := fun y hy =>
    .inl (hI.ron y (by simp [refsB, refsS, hy]))
  have hsubT : (bindersB t).Sublist (bindersB (.if_ x t e :: rest)) := by
    simp only [bindersB, bindersS, List.append_assoc]
    exact (List.sublist_append_left _ _)
  have hsubE : (bindersB e).Sublist (bindersB (.if_ x t e :: rest)) := by
    simp only [bindersB, bindersS, List.append_assoc]
    exact (List.sublist_append_left (bindersB e) _).trans (List.sublist_append_right (bindersB t) _)
  have hBon : ∀ y ∈ bindersB (.if_ x t e :: rest), c.On y = true := fun y hy =>
    (hI.pre.2.2.2.1 y hy).1
  rcases si_if hx with ⟨fl1, hc, hb, rfl⟩ | ⟨fl1, hc, hb, rfl⟩
  · have hc' := bse_e (slf_zero_ex hc h3.1.1.1 h0) hI.pre.1 hxr
    have hIt := hI.sub hsubT (fun y hy => by simp [refsB, refsS, hy]) h1.1.1 h2.1.1 h3.1.1.2
      h4.1.1
    exact sim_branch sh (iht E fl1 hb U hIt) (ren_Rel_refl (B := []) hI.pre.1 hI.pre.2.1 hI.pre.2.2.1)
      (fun y hy => hBon y (hsubT.subset (by simpa using hy))) hI.pre.1 hI.len
      (fun fl' hx' => Ex.if_t hc' hx')
  · have hc' := bse_e (slf_zero_ex hc h3.1.1.1 h0) hI.pre.1 hxr
    have hIe := hI.sub hsubE (fun y hy => by simp [refsB, refsS, hy]) h1.1.2 h2.1.2 h3.1.2
      h4.1.2
    exact sim_branch sh (ihe E fl1 hb U hIe) (ren_Rel_refl (B := []) hI.pre.1 hI.pre.2.1 hI.pre.2.2.1)
      (fun y hy => hBon y (hsubE.subset (by simpa using hy))) hI.pre.1 hI.len
      (fun fl' hx' => Ex.if_f hc' hx')

end

end Correctness.Passes.UR
