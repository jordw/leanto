import Correctness.Passes.UnrecurseCoe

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
  rv : ∀ st ∈ c.sites, c.On st.rv = false

/-- The check self calls' arguments pass. -/
abbrev CoeK.P (K : CoeK) (c : Ctx) : List Expr → Bool := argsOk c.fd.params K.LV K.SL

/-- What the analysis of values assumes (`UnrecurseCoe.lean`): the parameters' and the saved
variables' types leave the values `Inv` describes alone. -/
structure CoeHyp (c : Ctx) (K : CoeK) : Prop where
  pSL : ∀ pt ∈ c.fd.params, ∀ t, (pt.1, t) ∈ K.SL → cls t = cls pt.2 ∨ stableAt K.LV t pt.1 = true
  sSL : ∀ st ∈ c.sites, ∀ y ∈ st.saved,
    (∃ t, (y, t) ∈ K.SL ∧ cls t = cls (c.tyOf y).get!) ∨ stableAt K.LV (c.tyOf y).get! y = true

theorem SimHyp.mkOff {c : Ctx} {Mk : List String} (sh : SimHyp c Mk) : ∀ k ∈ Mk, c.On k = false := by
  intro k hk
  rcases sh.mkm k hk with rfl | rfl | ⟨v, rfl⟩
  · exact sh.mach.1
  · exact sh.mach.2.1
  · exact sh.mach.2.2 v

/-- The loop's environment at the top of a trip: the machine's variables and the
parameters, the parameters holding `vs`, the stacks holding the frames `Fs`. -/
def TopInv (c : Ctx) (K : CoeK) (Mk : List String) (T : Env) (vs : List Val) (Fs : List Frame) :
    Prop :=
  keys T = Mk ++ c.P ∧ (keys T).Nodup ∧ LkRel id c.On (bindParams c.fd.params vs) T ∧
  Holds c.sites c.single c.depth T Fs ∧ (∀ fr ∈ Fs, FrameOk c.tyOf c.sites c.OnR fr) ∧
  (∀ x ∈ vs, DD x) ∧ vs.length = c.fd.params.length ∧
  (∀ (j : Nat) (pt : String × Ty) (v : Val), c.fd.params[j]? = some pt → vs[j]? = some v →
    pt.1 ∈ K.LV → ∃ xs, coerce pt.2 v = .list xs)

/-- The statement proved by induction on the recursion's depth `n`. -/
def LoopGoal (lay : Layouts) (c : Ctx) (K : CoeK) (B : List Stmt) (Mk : List String) (n : Nat) : Prop :=
  ∀ vs w, Rec lay c.fd n vs w → ∀ T Fs R, TopInv c K Mk T vs Fs →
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
structure BInv (c : Ctx) (K : CoeK) (Mk : List String) (bound : List String) (E U : Env) (bl : List Stmt) :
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
  iok : invOkB K.LV K.SL bl = true
  cok : callsOkB (K.P c) c.fd.name bl = true
  dd : EnvOK K E

/-- What the simulation of a block concludes. -/
def BRes (lay : Layouts) (c : Ctx) (K : CoeK) (B : List Stmt) (Mk : List String) (E U : Env)
    (bl bl' : List Stmt) (fl : Flow) : Prop :=
  (∀ E1, fl = .next E1 → ∃ U1, Ex lay (.b U bl') (.fl (.next U1)) ∧
    ren_Rel id c.On (bindersB bl) E U E1 U1 ∧ EnvOK K E1) ∧
  (∀ v, fl = .ret v → ∀ (Fs : List Frame) (R : Val), (∀ fr ∈ Fs, FrameOk c.tyOf c.sites c.OnR fr) →
    UnwRel lay c.fd.ret c.sites v Fs R → Holds c.sites c.single c.depth U Fs →
    ∃ fl', Ex lay (.b U bl') (.fl fl') ∧ Fin lay c B Mk R fl')

/-- The motive of the induction on `Rewrites`. -/
def Mot (lay : Layouts) (c : Ctx) (K : CoeK) (B : List Stmt) (Mk : List String) (n : Nat)
    (bound : List String) (bl bl' : List Stmt) : Prop :=
  ∀ E fl, ExS lay c.fd (Rec lay c.fd n) (.b E bl) (.fl fl) → ∀ U, BInv c K Mk bound E U bl →
    BRes lay c K B Mk E U bl bl' fl

/-! ## The invariant -/

section
variable {c : Ctx} {K : CoeK} {Mk : List String}

theorem BInv.mach (sh : SimHyp c Mk) {bound : List String} {E U : Env} {bl : List Stmt}
    (h : BInv c K Mk bound E U bl) : MachKeys c U := by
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

theorem BInv.len {bound : List String} {E U : Env} {bl : List Stmt} (h : BInv c K Mk bound E U bl) :
    (Mk ++ c.P).length ≤ U.length := by
  obtain ⟨kP, _, hU⟩ := h.shape
  have := congrArg List.length hU
  simp only [keys, List.length_map, List.length_append] at this ⊢
  omega

/-- The invariant for a part of the block, in the same environments. -/
theorem BInv.sub {bound : List String} {E U : Env} {bl bl2 : List Stmt}
    (h : BInv c K Mk bound E U bl) (hB : (bindersB bl2).Sublist (bindersB bl))
    (hR : ∀ x ∈ refsB bl2, x ∈ refsB bl) (hlf : loopFreeB bl2 = true) (hnc : noContB bl2 = true)
    (hsf : selfB c.fd.name bl2 = true) (hnd : noDeclB bl2 = true)
    (hio : invOkB K.LV K.SL bl2 = true) (hco : callsOkB (K.P c) c.fd.name bl2 = true) :
    BInv c K Mk bound E U bl2 :=
  ⟨ren_Pre_sub h.pre hB hR, h.shape, h.kon, h.bnd, fun x hx => h.ron x (hR x hx), hlf, hnc, hsf, hnd,
    hio, hco, h.dd⟩

/-- The invariant for the rest of a block, after its first statement went on. -/
theorem BInv.next {bound : List String} {E U E1 U1 : Env} {s : Stmt} {rest : List Stmt}
    {B1 : List String} (h : BInv c K Mk bound E U (s :: rest)) (hr : ren_Rel id c.On B1 E U E1 U1)
    (hB1 : ∀ x ∈ B1, x ∈ bindersS s) (hk : ∀ kQ, keys E1 = kQ ++ keys E → kQ = bindsOf s)
    (hdd : EnvOK K E1) : BInv c K Mk (bindsOf s ++ bound) E1 U1 rest := by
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
  have hio : invOkB K.LV K.SL rest = true := by
    have := h.iok; simp only [invOkB, Bool.and_eq_true] at this; exact this.2
  have hco : callsOkB (K.P c) c.fd.name rest = true := by
    have := h.cok; simp only [callsOkB, Bool.and_eq_true] at this; exact this.2
  refine ⟨ren_Pre_next h.pre hr (by simp [bindersB]) (fun x hx => by simp [refsB, hx])
      (fun x hx => by simp [bindersB, hB1 x hx])
      (fun x hx hx' => (List.nodup_append.mp hnd).2.2 x (hB1 x hx) x hx' rfl),
    ⟨kQ ++ kP, by rw [hkE, hE, List.append_assoc], by rw [hkU, hU, List.map_id, List.append_assoc]⟩,
    fun k hk' => ?_, fun x => ?_, fun x hx => h.ron x (by simp [refsB, hx]),
    flags.1, flags.2.1, flags.2.2.1, flags.2.2.2, hio, hco, hdd⟩
  · rw [hkE] at hk'
    rcases List.mem_append.mp hk' with hk' | hk'
    · exact (h.pre.2.2.2.1 k (by simp [bindersB, hB1 k (hkQ k hk')])).1
    · exact h.kon k hk'
  · rw [hkE, ← hkQs, List.mem_append, List.mem_append, h.bnd x]

theorem BInv.head {bound : List String} {E U : Env} {s : Stmt} {rest : List Stmt}
    (h : BInv c K Mk bound E U (s :: rest)) :
    invOkS K.LV K.SL s = true ∧ callsOkS (K.P c) c.fd.name s = true := by
  have h1 := h.iok; have h2 := h.cok
  simp only [invOkB, callsOkB, Bool.and_eq_true] at h1 h2
  exact ⟨h1.1, h2.1⟩

theorem BInv.headOk {bound : List String} {E U : Env} {s : Stmt} {rest : List Stmt}
    (h : BInv c K Mk bound E U (s :: rest)) :
    invOkB K.LV K.SL [s] = true ∧ callsOkB (K.P c) c.fd.name [s] = true := by
  obtain ⟨a, b⟩ := h.head
  simp [invOkB, callsOkB, a, b]

/-- The invariant after the block's first statement went on. -/
theorem BInv.envS {lay : Layouts} {C : List Val → Val → Prop} {bound : List String} {E U E1 : Env}
    {s : Stmt} {rest : List Stmt} (h : BInv c K Mk bound E U (s :: rest))
    (hx : ExS lay c.fd C (.s E s) (.fl (.next E1))) : Inv K.LV K.SL E1 := by
  have := exs_inv (LV := K.LV) (SL := K.SL) hx
  exact this h.dd.2 h.head.1

end

/-! ## The cases of `Rewrites` -/

section
variable {lay : Layouts} {c : Ctx} {K : CoeK} {B : List Stmt} {Mk : List String} {n : Nat}

theorem sim_nil {bound : List String} : Mot lay c K B Mk n bound [] [] := by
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
    (ih : Mot lay c K B Mk n (bindsOf s ++ bound) rest rest') :
    Mot lay c K B Mk n bound (s :: rest) (s' ++ rest') := by
  intro E fl hex U hI
  have h1 := hI.lf; have h2 := hI.nc; have h3 := hI.sf; have h4 := hI.nd
  simp only [loopFreeB, noContB, selfB, noDeclB, Bool.and_eq_true] at h1 h2 h3 h4
  have hcl : cleanS (fun _ => true) s = true := sa_cleanS _ s h3.1 h0
  have hIs : BInv c K Mk bound E U [s] := hI.sub (by simp [bindersB])
    (fun x hx => by simp [refsB] at hx ⊢; exact .inl hx) (by simp [loopFreeB, h1.1])
    (by simp [noContB, h2.1]) (by simp [selfB, h3.1]) (by simp [noDeclB, h4.1]) hI.headOk.1
    hI.headOk.2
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
      have hI1 : BInv c K Mk (bindsOf s ++ bound) E1 U1 rest :=
        hI.next hfr (fun x hx => by simpa [bindersB] using hx) (sa_keys_stmt hs1 h1.1)
          ⟨sa_dd hs1 hI.dd.1 h4.1, hI.envS hx1⟩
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
def SRes (lay : Layouts) (c : Ctx) (K : CoeK) (B : List Stmt) (Mk : List String) (E U : Env) (s'' : Stmt)
    (fl : Flow) : Prop :=
  (∀ E1, fl = .next E1 → ∃ U1, Ex lay (.s U s'') (.fl (.next U1)) ∧
    ren_Rel id c.On [] E U E1 U1 ∧ EnvOK K E1) ∧
  (∀ v, fl = .ret v → ∀ (Fs : List Frame) (R : Val), (∀ fr ∈ Fs, FrameOk c.tyOf c.sites c.OnR fr) →
    UnwRel lay c.fd.ret c.sites v Fs R → Holds c.sites c.single c.depth U Fs →
    ∃ fl', Ex lay (.s U s'') (.fl fl') ∧ Fin lay c B Mk R fl')

/-- A statement simulated by `SRes`, then the rest of the block. -/
theorem sim_seq (sh : SimHyp c Mk) {bound : List String} {s s'' : Stmt} {rest rest' : List Stmt}
    (hb : bindsOf s = [])
    (hstep : ∀ E U fl, BInv c K Mk bound E U (s :: rest) →
      ExS lay c.fd (Rec lay c.fd n) (.s E s) (.fl fl) → SRes lay c K B Mk E U s'' fl)
    (ih : Mot lay c K B Mk n bound rest rest') :
    Mot lay c K B Mk n bound (s :: rest) (s'' :: rest') := by
  intro E fl hex U hI
  rcases si_cons hex with ⟨E1, hx1, hx2⟩ | ⟨hx1, hne⟩
  · obtain ⟨U1, hs1, hr1, hdd1⟩ := (hstep E U _ hI hx1).1 E1 rfl
    have hI1 : BInv c K Mk (bindsOf s ++ bound) E1 U1 rest :=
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
    (hres : BRes lay c K B Mk E' U' bl bl' fl)
    (hrel : ren_Rel id c.On Bs E U E' U') (hBs : ∀ x ∈ Bs ++ bindersB bl, c.On x = true)
    (hl0 : LkRel id c.On E U) (hlen : (Mk ++ c.P).length ≤ U.length)
    (hrun : ∀ fl', Ex lay (.b U' bl') (.fl fl') → Ex lay (.s U s'') (.fl (trimFlow U fl'))) :
    SRes lay c K B Mk E U s'' (trimFlow E fl) := by
  refine ⟨fun E1 hE1 => ?_, fun v hv Fs R hF hU hH => ?_⟩
  · obtain ⟨E1', rfl, rfl⟩ := sim_trim_next hE1
    obtain ⟨U1', hx, hr, hdd⟩ := hres.1 E1' rfl
    refine ⟨_, hrun _ hx, ?_, sa_dd_drop _ hdd.1, inv_drop _ hdd.2⟩
    exact ren_Rel_trim (fun _ _ _ _ h => h) (ren_Rel_trans hrel hr) hl0
      (fun x hx => hBs x (by simp only [List.mem_append] at hx ⊢; exact hx.symm))
  · have := sim_trim_ret hv
    obtain ⟨fl', hx, hfin⟩ := hres.2 v this Fs R hF hU (bse_holds sh.mach hrel.2.2.2.1 hH)
    exact ⟨_, hrun _ hx, fin_trim hfin U hlen⟩

/-- An `if` with self calls in its branches. -/
theorem sim_if (sh : SimHyp c Mk) {bound : List String} {x : Expr} {t t' e e' rest rest' : List Stmt}
    (h0 : selfCallsExpr c.fd.name x = some 0)
    (iht : Mot lay c K B Mk n bound t t') (ihe : Mot lay c K B Mk n bound e e')
    (ihr : Mot lay c K B Mk n bound rest rest') :
    Mot lay c K B Mk n bound (.if_ x t e :: rest) (.if_ x t' e' :: rest') := by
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
  obtain ⟨hio, hco⟩ := hI.head
  simp only [invOkS, callsOkS, Bool.and_eq_true] at hio hco
  rcases si_if hx with ⟨fl1, hc, hb, rfl⟩ | ⟨fl1, hc, hb, rfl⟩
  · have hc' := bse_e (slf_zero_ex hc h3.1.1.1 h0) hI.pre.1 hxr
    have hIt := hI.sub hsubT (fun y hy => by simp [refsB, refsS, hy]) h1.1.1 h2.1.1 h3.1.1.2
      h4.1.1 hio.1 hco.1.2
    exact sim_branch sh (iht E fl1 hb U hIt) (ren_Rel_refl (B := []) hI.pre.1 hI.pre.2.1 hI.pre.2.2.1)
      (fun y hy => hBon y (hsubT.subset (by simpa using hy))) hI.pre.1 hI.len
      (fun fl' hx' => Ex.if_t hc' hx')
  · have hc' := bse_e (slf_zero_ex hc h3.1.1.1 h0) hI.pre.1 hxr
    have hIe := hI.sub hsubE (fun y hy => by simp [refsB, refsS, hy]) h1.1.2 h2.1.2 h3.1.2
      h4.1.2 hio.2 hco.2
    exact sim_branch sh (ihe E fl1 hb U hIe) (ren_Rel_refl (B := []) hI.pre.1 hI.pre.2.1 hI.pre.2.2.1)
      (fun y hy => hBon y (hsubE.subset (by simpa using hy))) hI.pre.1 hI.len
      (fun fl' hx' => Ex.if_f hc' hx')

/-! ## Call sites -/

theorem sim_dd_ne {v : Val} (h : DD v) : v ≠ .undef := by
  intro e; subst e; cases h

theorem sim_call_inv {fd : FnDecl} {C : List Val → Val → Prop} {E : Env} {g : Lean.Name}
    {as : List Expr} {x : Val} (h : ExS lay fd C (.e E (.call g as)) (.v x)) :
    ∃ vs w, g = fd.name ∧ ExS lay fd C (.l E as) (.vs vs) ∧ vs.length = fd.params.length ∧
      C vs w ∧ x = coerce fd.ret w := by
  generalize hg : G.e E (.call g as) = g' at h
  generalize ho : O.v x = o at h
  cases h with
  | call h1 h2 h3 h4 => cases hg; cases ho; exact ⟨_, _, h1, h2, h3, h4, rfl⟩
  | _ => cases hg

/-- What a site statement and its rebuilt form share. -/
theorem sim_site_facts {f : Lean.Name} {s : Stmt} {e e' : Expr} {rebuild : Expr → Stmt} {rv : String}
    {args : List Expr} (hse : siteExpr? f s = some (e, rebuild))
    (hh : holeSelf f rv e = (e', some args)) :
    bindersS (rebuild e') = bindersS s ∧ endsStmt (rebuild e') = endsStmt s ∧
      loopFreeS (rebuild e') = true ∧ (∀ x ∈ refsS (rebuild e'), x = rv ∨ x ∈ refsS s) ∧
      (selfS f s = true → selfS f (rebuild e') = true ∧ selfEs f args = true) ∧
      (∀ x ∈ refsEs args, x ∈ refsS s) ∧ noContS (rebuild e') = true ∧
      noDeclS (rebuild e') = true := by
  obtain ⟨_, hshape⟩ := sa_site_shape hse
  obtain ⟨h1, h2, h3⟩ := sa_hole_e f rv e e' (some args) hh
  rcases hshape with ⟨rfl, rfl⟩ | ⟨n, t, rfl, rfl⟩ | ⟨n, t, rfl, rfl⟩ | ⟨n, rfl, rfl⟩
  · refine ⟨rfl, rfl, rfl, fun x hx => h1 x hx, fun hs => ⟨(h3 hs).1, (h3 hs).2 _ rfl⟩,
      fun x hx => h2 _ rfl x hx, rfl, rfl⟩
  · refine ⟨rfl, rfl, rfl, fun x hx => h1 x hx, fun hs => ⟨(h3 hs).1, (h3 hs).2 _ rfl⟩,
      fun x hx => h2 _ rfl x hx, rfl, rfl⟩
  · refine ⟨rfl, rfl, rfl, fun x hx => h1 x hx, fun hs => ⟨(h3 hs).1, (h3 hs).2 _ rfl⟩,
      fun x hx => h2 _ rfl x hx, rfl, rfl⟩
  · refine ⟨rfl, rfl, rfl, fun x hx => ?_, fun hs => ?_, fun x hx => ?_, rfl, rfl⟩
    · simp only [refsS, List.map_cons, List.map_nil, refsFs, List.append_nil, List.cons_append,
        List.nil_append, List.mem_cons] at hx ⊢
      rcases hx with hx | hx
      · exact .inr (.inl hx)
      · rcases h1 x hx with h | h
        · exact .inl h
        · exact .inr (.inr h)
    · simp only [selfS, selfFs, Bool.and_true] at hs ⊢
      exact ⟨(h3 hs).1, (h3 hs).2 _ rfl⟩
    · simp only [refsS, List.map_cons, List.map_nil, refsFs, List.append_nil, List.cons_append,
        List.nil_append, List.mem_cons]
      exact .inr (h2 _ rfl x hx)

/-- The loop's environment, cut to the top of a trip: its machine variables and parameters. -/
theorem sim_top {U2 : Env} {kP K : List String} (hk : keys U2 = kP ++ K) (hnd : (keys U2).Nodup) :
    keys (U2.drop (U2.length - K.length)) = K ∧ (keys (U2.drop (U2.length - K.length))).Nodup ∧
      ∀ k, k ∉ kP → (U2.drop (U2.length - K.length)).lookup k = U2.lookup k := by
  obtain ⟨A, D, rfl, hA, hD, hdrop⟩ := ren_split kP K U2 hk
  rw [hdrop]
  refine ⟨hD, ?_, fun k hkA => ?_⟩
  · rw [hk] at hnd; rw [hD]; exact (List.nodup_append.mp hnd).2.1
  · rw [ren_lookup_app k A D (by rw [hA]; exact hkA)]

/-- The top of the next trip satisfies `TopInv` for the call's arguments. -/
theorem sim_topinv (sh : SimHyp c Mk) {U2 : Env} {kP : List String} {vs : List Val}
    {Fs : List Frame} (hk : keys U2 = kP ++ (Mk ++ c.P)) (hnd : (keys U2).Nodup)
    (hkP : ∀ k ∈ kP, c.On k = true)
    (hpar : ∀ (j : Nat) (p : String) (v : Val), c.P[j]? = some p → vs[j]? = some v →
      U2.lookup p = some v)
    (hH : Holds c.sites c.single c.depth U2 Fs) (hF : ∀ fr ∈ Fs, FrameOk c.tyOf c.sites c.OnR fr)
    (hdd : ∀ x ∈ vs, DD x) (hlen : vs.length = c.fd.params.length)
    (hca : ∀ (j : Nat) (pt : String × Ty) (v : Val), c.fd.params[j]? = some pt → vs[j]? = some v →
      coerce pt.2 v = v ∧ (pt.1 ∈ K.LV → ∃ xs, v = .list xs)) :
    TopInv c K Mk (U2.drop (U2.length - (Mk ++ c.P).length)) vs Fs := by
  obtain ⟨hkD, hndD, hlk⟩ := sim_top hk hnd
  have hoff : ∀ k, c.On k = false → (U2.drop (U2.length - (Mk ++ c.P).length)).lookup k = U2.lookup k :=
    fun k hk' => hlk k (fun hm => by rw [hkP k hm] at hk'; cases hk')
  refine ⟨hkD, hndD, fun x hx => ?_, ⟨?_, fun i st v hi hv => ?_, fun hs => ?_⟩, hF, hdd, hlen,
    fun j pt v hp hv hn => ?_⟩
  · show (U2.drop _).lookup x = _
    by_cases hxP : x ∈ c.P
    · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hxP
      simp only [List.getElem?_map] at hj
      cases hpj : c.fd.params[j]? with
      | none => rw [hpj] at hj; cases hj
      | some pt =>
        rw [hpj] at hj
        simp only [Option.map_some, Option.some.injEq] at hj
        obtain ⟨p, t⟩ := pt
        simp only at hj; subst hj
        have hjl : j < vs.length := by
          rw [hlen]; exact (List.getElem?_eq_some_iff.mp hpj).1
        obtain ⟨v, hv⟩ : ∃ v, vs[j]? = some v := ⟨vs[j], List.getElem?_eq_getElem hjl⟩
        have hPj : c.P[j]? = some p := by simp [Ctx.P, List.getElem?_map, hpj]
        rw [hlk p (fun hm => ?_), hpar j p v hPj hv,
          si_bindParams_lookup c.fd.params vs sh.pNd j p t v hpj hv,
          (hca j (p, t) v hpj hv).1]
        have hnd' := hnd; rw [hk] at hnd'
        exact (List.nodup_append.mp hnd').2.2 p hm p (List.mem_append_right _ hxP) rfl
    · have h1 : (bindParams c.fd.params vs).lookup x = none := by
        rw [ren_lookup_none, si_bindParams_keys _ _ hlen]; exact hxP
      have h2 : x ∉ keys (U2.drop (U2.length - (Mk ++ c.P).length)) := by
        rw [hkD]; intro hm
        rcases List.mem_append.mp hm with hm | hm
        · rw [sh.mkOff x hm] at hx; cases hx
        · exact hxP hm
      rw [h1]; exact (ren_lookup_none x _).mpr h2
  · rw [hoff _ sh.mach.1]; exact hH.1
  · rw [hoff _ (sh.mach.2.2 v)]; exact hH.2.1 i st v hi hv
  · rw [hoff _ sh.mach.2.1]; exact hH.2.2 hs
  · obtain ⟨xs, hxs⟩ := (hca j pt v hp hv).2 hn
    exact ⟨xs, by rw [(hca j pt v hp hv).1, hxs]⟩

/-- A tail call: assign the arguments and start the next trip, with the same frames. -/
theorem sim_tail (sh : SimHyp c Mk) (IH : LoopGoal lay c K B Mk n) {bound : List String} {s : Stmt}
    {e : Expr} {rebuild : Expr → Stmt} {rv : String} {args : List Expr}
    (hse : siteExpr? c.fd.name s = some (e, rebuild))
    (hh : holeSelf c.fd.name rv e = (.var rv, some args))
    (hrb : rebuild (.var rv) = .return_ (.var rv)) :
    Mot lay c K B Mk n bound [s] (rebind c.P args ++ [.continue_]) := by
  intro E fl hex U hI
  have hPa := ci_site_args hse hh hI.head.2
  obtain ⟨hcnt, hshape⟩ := sa_site_shape hse
  have he := sa_hole_var hh
  subst he
  have hs : s = .return_ (.call c.fd.name args) := by
    rcases hshape with ⟨h1, _⟩ | ⟨n, t, _, rfl⟩ | ⟨n, t, _, rfl⟩ | ⟨n, _, rfl⟩
    · exact h1
    · cases hrb
    · cases hrb
    · cases hrb
  subst hs
  have hsf := hI.sf
  simp only [selfB, selfS, selfE, beq_self_eq_true, Bool.true_and, Bool.and_true] at hsf
  obtain ⟨k, hk, hk1⟩ := slf_call_cnt hcnt
  simp only [ite_true] at hk1
  have hk0 : k = 0 := by omega
  subst hk0
  -- the original: the call's value
  obtain ⟨x, hx, rfl⟩ : ∃ x, ExS lay c.fd (Rec lay c.fd n) (.e E (.call c.fd.name args)) (.v x) ∧
      fl = .ret x := by
    rcases si_cons hex with ⟨E1, h1, _⟩ | ⟨h1, _⟩
    · obtain ⟨x, _, hx⟩ := si_ret h1; cases hx
    · exact si_ret h1
  obtain ⟨vs, w, _, hargs, hlen, hrec, rfl⟩ := sim_call_inv hx
  have hargs' : Ex lay (.l E args) (.vs vs) := slf_zero_ex hargs hsf hk
  have hvdd : ∀ y ∈ vs, DD y := (ex_dd hargs') (sa_envDU hI.dd.1)
  have hca := args_sem hI.dd.2 c.fd.params args vs hPa hargs
  have hwdd : DD w := rec_dd n vs w hrec hvdd
  refine ⟨fun E1 hE1 => (by cases hE1), fun v hv Fs R hF hU hH => ?_⟩
  cases hv
  have hU' := sa_unw_coerce (sim_dd_ne hwdd) hU
  obtain ⟨kP, hE, hUk⟩ := hI.shape
  have hrefs : ∀ y ∈ refsEs args, c.On y = true := fun y hy =>
    hI.ron y (by simp [refsB, refsS, refsE, hy])
  obtain ⟨U2, hx2, hk2, hpar, hrest⟩ := sr_tail (lay := lay) c.P args vs c.On E U hI.pre.1 sh.pNd
    (fun p hp => by rw [hUk]; exact List.mem_append_right _ (List.mem_append_right _ hp))
    hargs' hrefs (by rw [← sr_len hargs', hlen]; simp [Ctx.P])
  have hnd2 : (keys U2).Nodup := by rw [hk2]; exact hI.pre.2.2.1
  have hPoff : ∀ k, c.On k = false → k ∉ c.P := fun k hk' hm => by rw [sh.pOn k hm] at hk'; cases hk'
  have hH2 : Holds c.sites c.single c.depth U2 Fs := by
    refine ⟨?_, fun i st v hi hv => ?_, fun hs => ?_⟩
    · rw [hrest _ (hPoff _ sh.mach.1)]; exact hH.1
    · rw [hrest _ (hPoff _ (sh.mach.2.2 v))]; exact hH.2.1 i st v hi hv
    · rw [hrest _ (hPoff _ sh.mach.2.1)]; exact hH.2.2 hs
  have hkP : ∀ k ∈ kP, c.On k = true := fun k hk' => hI.kon k (by rw [hE]; exact List.mem_append_left _ hk')
  have hT := sim_topinv sh (hk2.trans hUk) hnd2 hkP hpar hH2 hF hvdd hlen hca
  obtain ⟨R', hlp, hc⟩ := IH vs w hrec _ Fs R hT hU'
  refine ⟨.cont U2, hx2, .inr ⟨U2, rfl, ?_, R', hlp, hc⟩⟩
  have := congrArg List.length (hk2.trans hUk)
  simp only [keys, List.length_map, List.length_append] at this ⊢
  omega

/-! ## A non-tail call site -/

theorem sim_lk_insert (rv : String) (u : Val) : ∀ (A : Env) (E : Env),
    LkRel id (fun x => x != rv) (A ++ E) (A ++ (rv, u) :: E)
  | [], E => fun y hy => by
    have : y ≠ rv := by simpa using hy
    show ((rv, u) :: E).lookup y = E.lookup y
    rw [lookup_ne y rv this]
  | (k, w) :: A, E => fun y hy => by
    show (((k, w) :: (A ++ (rv, u) :: E))).lookup y = ((k, w) :: (A ++ E)).lookup y
    by_cases hk : y = k
    · subst hk; rw [lookup_eq, lookup_eq]
    · rw [lookup_ne y k hk, lookup_ne y k hk]; exact sim_lk_insert rv u A E y hy

/-- The rest of a continuation, run with the call's result bound (a name it does not use). -/
theorem sim_transport {E1 E1' : Env} {rest : List Stmt} {v : Val} {rv : String}
    (h : Ex lay (.b E1 rest) (.fl (.ret v))) (hl : LkRel id (fun x => x != rv) E1 E1')
    (hn1 : (keys E1).Nodup) (hn2 : (keys E1').Nodup)
    (hB : ∀ x ∈ bindersB rest, x ≠ rv ∧ x ∉ keys E1) (hBn : (bindersB rest).Nodup)
    (hR : ∀ x ∈ refsB rest, x ≠ rv) : Ex lay (.b E1' rest) (.fl (.ret v)) := by
  obtain ⟨fl', h1, h2⟩ := ren_sim id (fun x => x != rv) (fun _ _ _ _ h => h) E1 rest _ h E1' hl hn1 hn2
    (fun x hx => ⟨by simpa using (hB x hx).1, (hB x hx).2⟩) hBn
    (fun x hx => .inl (by simpa using hR x hx))
  rw [bse_rB] at h1
  cases fl' with
  | ret w => simp only [FlRel] at h2; subst h2; exact h1
  | next _ => exact h2.elim
  | cont _ => exact h2.elim

theorem sim_lookup_some {E : Env} {x : String} (h : x ∈ keys E) : ∃ a, E.lookup x = some a := by
  cases hl : E.lookup x with
  | some a => exact ⟨a, rfl⟩
  | none => exact absurd h ((ren_lookup_none x E).mp hl)

/-- A site: push the frame and start the next trip with the call's arguments; the loop
returns what the original's continuation, then the older frames, make of the call's value. -/
theorem sim_site (sh : SimHyp c Mk) (ch : CoeHyp c K) (IH : LoopGoal lay c K B Mk n) {bound : List String}
    {s : Stmt} {rest : List Stmt} {e e' : Expr} {rebuild : Expr → Stmt} {args : List Expr}
    {i : Nat} {st : Site}
    (hse : siteExpr? c.fd.name s = some (e, rebuild)) (hh : holeSelf c.fd.name st.rv e = (e', some args))
    (hi : c.sites[i]? = some st) (hc : st.cont = rebuild e' :: rest)
    (hsv : ∀ x ∈ refsB st.cont, x ∈ bound → x ≠ st.rv → x ∈ st.saved)
    (hsb : ∀ x ∈ st.saved, x ∈ bound) (hends : ends st.cont = true)
    (h0 : selfCallsBlock c.fd.name st.cont = some 0) :
    Mot lay c K B Mk n bound (s :: rest) (siteCode c i st args) := by
  intro E fl hex U hI
  have hPa := ci_site_args hse hh hI.head.2
  obtain ⟨hcnt, hshape⟩ := sa_site_shape hse
  obtain ⟨fB, fE, fLF, fR, fS, fA, fNC, fND⟩ := sim_site_facts hse hh
  have h1 := hI.lf; have h2 := hI.nc; have h3 := hI.sf; have h4 := hI.nd
  simp only [loopFreeB, noContB, selfB, noDeclB, Bool.and_eq_true] at h1 h2 h3 h4
  have hst : st ∈ c.sites := List.mem_of_getElem? hi
  have hrvOff := sh.rv st hst
  have hrvE : st.rv ∉ keys E := fun hm => by rw [hI.kon _ hm] at hrvOff; cases hrvOff
  have hOnRef : ∀ x ∈ refsS s, c.On x = true := fun x hx => hI.ron x (by simp [refsB, hx])
  have heS : ∀ x ∈ refsE e, x ∈ refsS s := by
    rcases hshape with ⟨rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩ <;>
      intro x hx <;> simp [refsS, refsFs, hx]
  have hrvR : st.rv ∉ refsE e := fun hm => by rw [hOnRef _ (heS _ hm)] at hrvOff; cases hrvOff
  have hselfE : selfE c.fd.name e = true := by
    rcases hshape with ⟨rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩ <;>
      simpa [selfS, selfFs] using h3.1
  -- the original returns
  have hendsSR : ends (s :: rest) = true := by
    rw [si_ends_cons fE.symm rest, ← hc]; exact hends
  obtain ⟨v0, rfl⟩ := ends_ret E _ fl hex hendsSR hI.nc
  refine ⟨fun E1 hE1 => (by cases hE1), fun v hv Fs R hF hU hH => ?_⟩
  cases hv
  -- the continuation is call-free
  have hcl : cleanB (fun _ => true) st.cont = true :=
    sa_cleanB _ _ (by rw [hc]; simp [selfB, (fS h3.1).1, h3.2]) h0
  have hclR : cleanB (fun _ => true) rest = true := by
    rw [hc] at hcl; simp only [cleanB, Bool.and_eq_true] at hcl; exact hcl.2
  have hnd : (bindersS s ++ bindersB rest).Nodup := by
    have := hI.pre.2.2.2.2.1; simpa [bindersB] using this
  have hBr : ∀ x ∈ bindersB rest, c.On x = true ∧ x ∉ keys E := fun x hx =>
    hI.pre.2.2.2.1 x (by simp [bindersB, hx])
  have hBrv : ∀ x ∈ bindersB rest, x ≠ st.rv := fun x hx e => by
    have := (hBr x hx).1; rw [e, hrvOff] at this; cases this
  have hRrv : ∀ x ∈ refsB rest, x ≠ st.rv := fun x hx e => by
    have := hI.ron x (by simp [refsB, hx]); rw [e, hrvOff] at this; cases this
  -- the call's value, and what the continuation makes of it
  obtain ⟨x, hxe, hcont⟩ : ∃ x, ExS lay c.fd (Rec lay c.fd n) (.e E e) (.v x) ∧
      ∀ u, Ex lay (.e ((st.rv, u) :: E) e') (.v x) →
        Ex lay (.b ((st.rv, u) :: E) (rebuild e' :: rest)) (.fl (.ret v0)) := by
    rcases hshape with ⟨rfl, rfl⟩ | ⟨nm, t, rfl, rfl⟩ | ⟨nm, t, rfl, rfl⟩ | ⟨nm, rfl, rfl⟩
    · rcases si_cons hex with ⟨E1, hs1, _⟩ | ⟨hs1, _⟩
      · obtain ⟨_, _, h⟩ := si_ret hs1; cases h
      · obtain ⟨x, hx, h⟩ := si_ret hs1; cases h
        exact ⟨_, hx, fun u he' => Ex.bstop (Ex.ret he') (by simp)⟩
    · rcases si_cons hex with ⟨E1, hs1, hs2⟩ | ⟨hs1, hne⟩
      · obtain ⟨x, hx, h⟩ := si_let hs1; cases h
        have hnm : nm ∉ keys E := (hI.pre.2.2.2.1 nm (by simp [bindersB, bindersS])).2
        have hnmOn : c.On nm = true := (hI.pre.2.2.2.1 nm (by simp [bindersB, bindersS])).1
        have hnmrv : nm ≠ st.rv := fun e => by rw [e, hrvOff] at hnmOn; cases hnmOn
        refine ⟨x, hx, fun u he' => Ex.bnext (Ex.let_ he') (sim_transport
          (ex_of_exs_clean.2 _ _ _ hs2 hclR) (sim_lk_insert st.rv u [(nm, coerce t x)] E) ?_ ?_
          (fun y hy => ⟨hBrv y hy, ?_⟩) (List.nodup_append.mp hnd).2.1 hRrv)⟩
        · simp only [keys, List.map_cons, List.nodup_cons]; exact ⟨hnm, hI.pre.2.1⟩
        · simp only [keys, List.map_cons, List.nodup_cons,
            List.mem_cons, not_or]
          exact ⟨⟨hnmrv, hnm⟩, hrvE, hI.pre.2.1⟩
        · simp only [keys, List.map_cons, List.mem_cons, not_or]
          exact ⟨fun e => (List.nodup_append.mp hnd).2.2 nm (by simp [bindersS]) y hy e.symm,
            (hBr y hy).2⟩
      · obtain ⟨_, _, h⟩ := si_let hs1; exact absurd h (hne _)
    · rcases si_cons hex with ⟨E1, hs1, hs2⟩ | ⟨hs1, hne⟩
      · obtain ⟨x, hx, h⟩ := si_var hs1; cases h
        have hnm : nm ∉ keys E := (hI.pre.2.2.2.1 nm (by simp [bindersB, bindersS])).2
        have hnmOn : c.On nm = true := (hI.pre.2.2.2.1 nm (by simp [bindersB, bindersS])).1
        have hnmrv : nm ≠ st.rv := fun e => by rw [e, hrvOff] at hnmOn; cases hnmOn
        refine ⟨x, hx, fun u he' => Ex.bnext (Ex.var_ he') (sim_transport
          (ex_of_exs_clean.2 _ _ _ hs2 hclR) (sim_lk_insert st.rv u [(nm, coerce t x)] E) ?_ ?_
          (fun y hy => ⟨hBrv y hy, ?_⟩) (List.nodup_append.mp hnd).2.1 hRrv)⟩
        · simp only [keys, List.map_cons, List.nodup_cons]; exact ⟨hnm, hI.pre.2.1⟩
        · simp only [keys, List.map_cons, List.nodup_cons,
            List.mem_cons, not_or]
          exact ⟨⟨hnmrv, hnm⟩, hrvE, hI.pre.2.1⟩
        · simp only [keys, List.map_cons, List.mem_cons, not_or]
          exact ⟨fun e => (List.nodup_append.mp hnd).2.2 nm (by simp [bindersS]) y hy e.symm,
            (hBr y hy).2⟩
      · obtain ⟨_, _, h⟩ := si_var hs1; exact absurd h (hne _)
    · rcases si_cons hex with ⟨E1, hs1, hs2⟩ | ⟨hs1, hne⟩
      · obtain ⟨x, hx, hmem, h⟩ := si_assign1 hs1; cases h
        have hnmOn : c.On nm = true := hOnRef nm (by simp [refsS])
        have hnmrv : nm ≠ st.rv := fun e => by rw [e, hrvOff] at hnmOn; cases hnmOn
        have hkA : keys (assignAll E [(nm, x)]) = keys E := sa_keys_assignAll _ _
        refine ⟨x, hx, fun u he' => ?_⟩
        have hA : assignAll ((st.rv, u) :: E) [(nm, x)] = (st.rv, u) :: assignAll E [(nm, x)] := by
          show assignVar.go nm x ((st.rv, u) :: E) = (st.rv, u) :: assignVar.go nm x E
          rw [assignGo_cons]
          have : (st.rv == nm) = false := beq_false_of_ne (Ne.symm hnmrv)
          simp [this]
        have hs' : Ex lay (.s ((st.rv, u) :: E) (.assign [(nm, e')]))
            (.fl (.next (assignAll ((st.rv, u) :: E) [(nm, x)]))) :=
          Ex.assign (Ex.fcons he' Ex.fnil) (fun nv hnv => by
            simp only [List.mem_singleton] at hnv; subst hnv
            exact List.mem_cons_of_mem _ hmem)
        rw [hA] at hs'
        refine Ex.bnext hs' (sim_transport (ex_of_exs_clean.2 _ _ _ hs2 hclR)
          (sim_lk_insert st.rv u [] _) (by rw [hkA]; exact hI.pre.2.1) ?_
          (fun y hy => ⟨hBrv y hy, by rw [hkA]; exact (hBr y hy).2⟩)
          (List.nodup_append.mp hnd).2.1 hRrv)
        simp only [keys, List.nil_append, List.map_cons, List.nodup_cons]
        exact ⟨by rw [show (assignAll E [(nm, x)]).map (·.1) = keys E from hkA]; exact hrvE,
          by rw [show (assignAll E [(nm, x)]).map (·.1) = keys E from hkA]; exact hI.pre.2.1⟩
      · obtain ⟨_, _, _, h⟩ := si_assign1 hs1; exact absurd h (hne _)
  -- the callee
  obtain ⟨vs, w, hargs, hlen, hrec, hP⟩ := hole_expr st.rv E e x hxe hselfE hcnt e' args hh hrvE hrvR
  have hvdd : ∀ y ∈ vs, DD y := (ex_dd hargs) (sa_envDU hI.dd.1)
  have hca := args_sem hI.dd.2 c.fd.params args vs hPa (exs_of_ex (fd := c.fd) (C := Rec lay c.fd n) hargs)
  have hwdd : DD w := rec_dd n vs w hrec hvdd
  have hu : coerce c.fd.ret w ≠ .undef := sim_dd_ne (coerce_DD _ _ hwdd)
  have hcontEx := hcont _ (hP _ rfl hu)
  have hUnw : UnwRel lay c.fd.ret c.sites w (⟨i, E⟩ :: Fs) R :=
    UnwRel.cons (sim_dd_ne hwdd) hi (by rw [hc]; exact hcontEx) hU
  -- the new frame
  have hbc : bindersB st.cont = bindersB (s :: rest) := by rw [hc]; simp [bindersB, fB]
  have hFr : FrameOk c.tyOf c.sites c.OnR ⟨i, E⟩ := by
    refine ⟨st, hi, hI.pre.2.1, fun k hk => .inl (hI.kon k hk), .inr ⟨st, hst, rfl⟩, hrvE, ?_, ?_,
      ?_, ?_, ?_, hcl, ?_⟩
    · rw [hbc]; intro hm; rw [(hI.pre.2.2.2.1 _ hm).1] at hrvOff; cases hrvOff
    · rw [hbc]; exact hI.pre.2.2.2.2.1
    · rw [hbc]; intro y hy; exact ⟨.inl (hI.pre.2.2.2.1 y hy).1, (hI.pre.2.2.2.1 y hy).2⟩
    · intro y hy
      have hy' : y = st.rv ∨ y ∈ refsB (s :: rest) := by
        rw [hc] at hy; simp only [refsB, List.mem_append] at hy
        rcases hy with hy | hy
        · rcases fR y hy with h | h
          · exact .inl h
          · exact .inr (by simp [refsB, h])
        · exact .inr (by simp [refsB, hy])
      rcases hy' with rfl | hy'
      · exact ⟨.inr ⟨st, hst, rfl⟩, .inl rfl⟩
      · refine ⟨.inl (hI.ron y hy'), ?_⟩
        by_cases hk : y ∈ keys E
        · by_cases hyr : y = st.rv
          · exact .inl hyr
          · exact .inr (.inl (hsv y hy ((hI.bnd y).mp hk) hyr))
        · exact .inr (.inr (.inr hk))
    · rw [hc]; simp [loopFreeB, fLF, h1.2]
    · intro y hy
      obtain ⟨a, ha⟩ := sim_lookup_some ((hI.bnd y).mpr (hsb y hy))
      refine ⟨a, ha, sim_dd_ne (hI.dd.1 _ (ddv_lookup_mem ha)), ?_⟩
      rcases ch.sSL st hst y hy with h | h
      · obtain ⟨t', hm, hcl⟩ := h
        rw [← cls_coerce hcl]; exact (inv_lookup hI.dd.2 ha).2 _ hm
      · exact stable_val h (inv_lookup hI.dd.2 ha).1
  -- the site's code
  obtain ⟨kP, hE, hUk⟩ := hI.shape
  have hsaved : ∀ y ∈ st.saved, c.On y = true ∧ ∃ a, E.lookup y = some a ∧ a ≠ .undef := by
    intro y hy
    have hk := (hI.bnd y).mpr (hsb y hy)
    obtain ⟨a, ha⟩ := sim_lookup_some hk
    exact ⟨hI.kon y hk, a, ha, sim_dd_ne (hI.dd.1 _ (ddv_lookup_mem ha))⟩
  obtain ⟨U2, hx2, hk2, hH2, hpar, _⟩ := sr_site (lay := lay) c i st args vs E U Fs hi sh.sv sh.mach
    sh.dep hH hI.pre.1 hsaved sh.pNd sh.pOn
    (fun p hp => by rw [hUk]; exact List.mem_append_right _ (List.mem_append_right _ hp))
    hargs (fun y hy => hOnRef y (fA y hy)) (by rw [← sr_len hargs, hlen]; simp [Ctx.P])
  have hnd2 : (keys U2).Nodup := by rw [hk2]; exact hI.pre.2.2.1
  have hkP : ∀ k ∈ kP, c.On k = true := fun k hk' => hI.kon k (by rw [hE]; exact List.mem_append_left _ hk')
  have hT := sim_topinv sh (hk2.trans hUk) hnd2 hkP hpar hH2
    (fun fr hfr => by
      rcases List.mem_cons.mp hfr with rfl | hfr
      · exact hFr
      · exact hF fr hfr) hvdd hlen hca
  obtain ⟨R', hlp, hcR⟩ := IH vs w hrec _ _ R hT hUnw
  refine ⟨.cont U2, hx2, .inr ⟨U2, rfl, ?_, R', hlp, hcR⟩⟩
  have := congrArg List.length (hk2.trans hUk)
  simp only [keys, List.length_map, List.length_append] at this ⊢
  omega

/-! ## `match` -/

theorem sim_bindArms_mem (fs : List (String × Val)) : ∀ (bs : List (String × String)) (E E' : Env),
    bindArms fs bs E = some E' → ∀ x, x ∈ keys E' ↔ x ∈ bs.map (·.2) ∨ x ∈ keys E
  | [], E, E', h, x => by
    simp only [bindArms, Option.some.injEq] at h; subst h; simp
  | (f, l) :: bs, E, E', h, x => by
    simp only [bindArms] at h
    split at h
    · rename_i v _
      rw [sim_bindArms_mem fs bs _ E' h x]
      simp only [keys, List.map_cons, List.mem_cons]
      constructor
      · rintro (h | h | h)
        · exact .inl (.inr h)
        · exact .inl (.inl h)
        · exact .inr h
      · rintro ((h | h) | h)
        · exact .inr (.inl h)
        · exact .inl h
        · exact .inr (.inr h)
    · cases h

theorem sim_selfArm {f : Lean.Name} {cc c' : String} {bs : List (String × String)} {b : List Stmt} :
    ∀ {arms : List Arm}, selfArms f arms = true → findArm arms cc = some (.mk c' bs b) →
      selfB f b = true
  | [], _, h => by simp [findArm] at h
  | .mk k bs0 b0 :: arms, hl, hf => by
    simp only [selfArms, Bool.and_eq_true] at hl
    simp only [findArm, List.find?_cons] at hf
    split at hf
    · cases hf; exact hl.1
    · exact sim_selfArm hl.2 hf

/-- The motive for a `match`'s arms. -/
def ArmsMot (lay : Layouts) (c : Ctx) (K : CoeK) (B : List Stmt) (Mk : List String) (n : Nat)
    (bound : List String) (arms arms' : List Arm) : Prop :=
  (∀ cc c' bs b, findArm arms cc = some (.mk c' bs b) →
    ∃ b', findArm arms' cc = some (.mk c' bs b') ∧ Mot lay c K B Mk n (bs.map (·.2) ++ bound) b b') ∧
  (∀ cc, findArm arms cc = none → findArm arms' cc = none)

theorem armsMot_nil {bound : List String} : ArmsMot lay c K B Mk n bound [] [] :=
  ⟨fun _ _ _ _ h => by simp [findArm] at h, fun _ _ => rfl⟩

theorem armsMot_cons {bound : List String} {k : String} {bs : List (String × String)}
    {b b' : List Stmt} {arms arms' : List Arm} (hb : Mot lay c K B Mk n (bs.map (·.2) ++ bound) b b')
    (ha : ArmsMot lay c K B Mk n bound arms arms') :
    ArmsMot lay c K B Mk n bound (.mk k bs b :: arms) (.mk k bs b' :: arms') := by
  refine ⟨fun cc c' bs1 b1 hf => ?_, fun cc hf => ?_⟩
  · by_cases hk : k = cc
    · subst hk
      simp [findArm] at hf ⊢
      obtain ⟨rfl, rfl, rfl⟩ := hf
      exact ⟨_, ⟨rfl, rfl, rfl⟩, hb⟩
    · have e1 : findArm (.mk k bs b :: arms) cc = findArm arms cc := by simp [findArm, hk]
      have e2 : findArm (.mk k bs b' :: arms') cc = findArm arms' cc := by simp [findArm, hk]
      rw [e1] at hf; rw [e2]; exact ha.1 cc c' bs1 b1 hf
  · by_cases hk : k = cc
    · subst hk; simp [findArm] at hf
    · have e1 : findArm (.mk k bs b :: arms) cc = findArm arms cc := by simp [findArm, hk]
      have e2 : findArm (.mk k bs b' :: arms') cc = findArm arms' cc := by simp [findArm, hk]
      rw [e1] at hf; rw [e2]; exact ha.2 cc hf

/-- A `match` with self calls in its arms or its default. -/
theorem sim_match (sh : SimHyp c Mk) {bound : List String} {sc : Expr} {ty : Ty}
    {arms arms' : List Arm} {d d' : Option (List Stmt)} {rest rest' : List Stmt}
    (h0 : selfCallsExpr c.fd.name sc = some 0) (iha : ArmsMot lay c K B Mk n bound arms arms')
    (ihd : ∀ b, d = some b → ∃ b', d' = some b' ∧ Mot lay c K B Mk n bound b b')
    (ihr : Mot lay c K B Mk n bound rest rest') :
    Mot lay c K B Mk n bound (.match_ sc ty arms d :: rest) (.match_ sc ty arms' d' :: rest') := by
  refine sim_seq sh (by cases d <;> rfl) (fun E U fl hI hx => ?_) ihr
  have h1 := hI.lf; have h2 := hI.nc; have h3 := hI.sf; have h4 := hI.nd
  simp only [loopFreeB, noContB, selfB, noDeclB, Bool.and_eq_true] at h1 h2 h3 h4
  have hsfS := h3.1; have hlfS := h1.1; have hncS := h2.1; have hndS := h4.1
  have hselfSc : selfE c.fd.name sc = true := by
    cases d <;> simp_all [selfS]
  have hBon : ∀ y ∈ bindersS (.match_ sc ty arms d), c.On y = true ∧ y ∉ keys E := fun y hy =>
    hI.pre.2.2.2.1 y (by simp [bindersB, hy])
  have hRon : ∀ y ∈ refsS (.match_ sc ty arms d), c.On y = true := fun y hy =>
    hI.ron y (by simp [refsB, hy])
  have hsc' := fun {v} (hsc : ExS lay c.fd (Rec lay c.fd n) (.e E sc) (.v v)) =>
    bse_e (slf_zero_ex hsc hselfSc h0) hI.pre.1
      (fun y hy => .inl (hRon y (ren_match_refs sc ty arms d y (.inl hy))))
  obtain ⟨hio, hco⟩ := hI.head
  rcases si_match hx with ⟨v, cc, c', fs, binds, body, E', fl1, hsc, hctor, hfind, hbind, hbody, rfl⟩ |
    ⟨v, cc, fs, b, fl1, rfl, hsc, hctor, hfind, hbody, rfl⟩
  · obtain ⟨body', hfind', hmot⟩ := iha.1 cc c' binds body hfind
    obtain ⟨hsub, hrsub⟩ := ren_arm_sub arms hfind
    have hsubS : (binds.map (·.2) ++ bindersB body).Sublist (bindersS (.match_ sc ty arms d)) :=
      hsub.trans (ren_match_binders sc ty arms d)
    have hsubB : (bindersS (.match_ sc ty arms d)).Sublist
        (bindersB (.match_ sc ty arms d :: rest)) := by
      simp only [bindersB]; exact List.sublist_append_left _ _
    have hP : ren_Pre id c.On E U (bindersS (.match_ sc ty arms d)) (refsS (.match_ sc ty arms d)) :=
      ren_Pre_sub hI.pre hsubB (fun y hy => by simp [refsB, hy])
    have hnd := hP.2.2.2.2.1.sublist hsubS
    obtain ⟨U', hbind', hrel⟩ := ren_bind (B := []) (fun _ _ _ _ h => h) fs binds E U E'
      (ren_Rel_refl hP.1 hP.2.1 hP.2.2.1)
      (fun y hy => hP.2.2.2.1 y (hsubS.subset (List.mem_append_left _ hy)))
      (List.nodup_append.mp hnd).1 hbind
    erw [bse_map_id binds] at hbind'
    have hRs : ∀ y ∈ refsB body, y ∈ refsS (.match_ sc ty arms d) := fun y hy =>
      ren_match_refs sc ty arms d y (.inr (hrsub y hy))
    have hPb : ren_Pre id c.On E' U' (bindersB body) (refsB body) :=
      ren_Pre_next hP hrel ((List.sublist_append_right _ _).trans hsubS) hRs
        (fun y hy => by
          simp only [List.append_nil] at hy
          exact hsubS.subset (List.mem_append_left _ hy))
        (fun y hy hy' => by
          simp only [List.append_nil] at hy
          exact (List.nodup_append.mp hnd).2.2 y hy y hy' rfl)
    have hlfA : loopFreeArms arms = true := by
      cases d <;> simp only [loopFreeS, Bool.and_eq_true, Bool.and_true] at hlfS <;>
        first | exact hlfS | exact hlfS.1
    have hselfA : selfArms c.fd.name arms = true := by
      cases d <;> simp_all [selfS]
    have hndA : noDeclArms arms = true := by
      cases d <;> simp_all [noDeclS]
    obtain ⟨kQ, hkE, hkU, hkQ⟩ := hrel.2.2.2.2
    obtain ⟨kP, hE, hUk⟩ := hI.shape
    have hvdd : DD v := (ex_dd (slf_zero_ex hsc hselfSc h0)) (sa_envDU hI.dd.1)
    obtain ⟨haOk, hbOk⟩ := ci_arm_ok (ci_match_ok hio).1 hfind
    have hI' : BInv c K Mk (binds.map (·.2) ++ bound) E' U' body := by
      refine ⟨hPb, ⟨kQ ++ kP, by rw [hkE, hE, List.append_assoc],
          by rw [hkU, hUk]; simp⟩, fun k hk => ?_, fun y => ?_,
        fun y hy => hRon y (hRs y hy), bse_lf_arm hlfA hfind,
        slf_noContArms (slf_noContS_match hncS).1 (slf_arm_mem hfind),
        sim_selfArm hselfA hfind, sa_arm_noDecl hndA hfind, hbOk,
        ci_arm_calls (ci_match_calls hco).2.1 hfind,
        sa_dd_bindArms fs (ddv_ctorOf hvdd hctor) binds E E' hI.dd.1 hbind,
        inv_arm hI.dd.2 hsc hctor haOk hbind⟩
      · rw [hkE] at hk
        rcases List.mem_append.mp hk with hk | hk
        · have := hkQ k hk; simp only [List.append_nil] at this
          exact (hP.2.2.2.1 k (hsubS.subset (List.mem_append_left _ this))).1
        · exact hI.kon k hk
      · rw [sim_bindArms_mem fs binds E E' hbind y, hI.bnd y, List.mem_append]
    exact sim_branch sh (hmot E' fl1 hbody U' hI') hrel
      (fun y hy => by
        simp only [List.append_nil] at hy
        exact (hP.2.2.2.1 y (hsubS.subset hy)).1)
      hI.pre.1 hI.len (fun fl' hx' => Ex.match_arm (hsc' hsc) hctor hfind' hbind' hx')
  · obtain ⟨b', rfl, hmot⟩ := ihd b rfl
    have hsubB : (bindersB b).Sublist (bindersB (.match_ sc ty arms (some b) :: rest)) := by
      simp only [bindersB, bindersS]
      exact (List.sublist_append_right _ _).trans (List.sublist_append_left _ _)
    have hI' := hI.sub hsubB (fun y hy => by simp [refsB, refsS, hy])
      (by simp only [loopFreeS, Bool.and_eq_true] at hlfS; exact hlfS.2)
      ((slf_noContS_match hncS).2 b rfl)
      (by simp only [selfS, Bool.and_eq_true] at hsfS; exact hsfS.2)
      (by simp only [noDeclS, Bool.and_eq_true] at hndS; exact hndS.2)
      ((ci_match_ok hio).2 b rfl) ((ci_match_calls hco).2.2 b rfl)
    exact sim_branch sh (hmot E fl1 hbody U hI') (ren_Rel_refl (B := []) hI.pre.1 hI.pre.2.1 hI.pre.2.2.1)
      (fun y hy => (hI.pre.2.2.2.1 y (hsubB.subset (by simpa using hy))).1) hI.pre.1 hI.len
      (fun fl' hx' => Ex.match_dflt (hsc' hsc) hctor ((iha.2 cc hfind)) hx')

/-! ## The whole body, and the loop -/

/-- The simulation of a block, by induction on `Rewrites` (the depth `n` of the recursion
fixed, the loop's runs for shallower calls given by `IH`). -/
theorem sim_blk (sh : SimHyp c Mk) (ch : CoeHyp c K) (IH : LoopGoal lay c K B Mk n) {bound : List String}
    {bl bl' : List Stmt} (h : Rewrites c bound bl bl') : Mot lay c K B Mk n bound bl bl' :=
  @Rewrites.rec c (fun bound bl bl' _ => Mot lay c K B Mk n bound bl bl')
    (fun bound arms arms' _ => ArmsMot lay c K B Mk n bound arms arms')
    (fun bound d d' _ => ∀ b, d = some b → ∃ b', d' = some b' ∧ Mot lay c K B Mk n bound b b')
    (fun {_} => sim_nil)
    (fun {_ _ _ _ _ _ _ _ _} hse hh hi hc hsv hsb _ hends h0 =>
      sim_site sh ch IH hse hh hi hc hsv hsb hends h0)
    (fun {_ _ _ _ _ _} hse hh hrb => sim_tail sh IH hse hh hrb)
    (fun {_ _ _ _ _ _ _ _} h0 _ _ _ iht ihe ihr => sim_if sh h0 iht ihe ihr)
    (fun {_ _ _ _ _ _ _ _ _} h0 _ _ _ iha ihd ihr => sim_match sh h0 iha ihd ihr)
    (fun {_ _ _ _ _} h0 hs _ ih => sim_plain sh h0 hs ih)
    (fun {_} => armsMot_nil)
    (fun {_ _ _ _ _ _ _} _ _ ihb iha => armsMot_cons ihb iha)
    (fun {_} b hb => by cases hb)
    (fun {_ _ _} _ ih b hb => by cases hb; exact ⟨_, rfl, ih⟩)
    bound bl bl' h

end

theorem sim_bindParams_dd : ∀ (ps : List (String × Ty)) (vs : List Val), (∀ x ∈ vs, DD x) →
    EnvDD (bindParams ps vs)
  | [], _, _ => by intro p hp; simp [bindParams] at hp
  | _ :: _, [], _ => by intro p hp; simp [bindParams] at hp
  | (n, t) :: ps, v :: vs, h => by
    have : bindParams ((n, t) :: ps) (v :: vs) = (n, coerce t v) :: bindParams ps vs := rfl
    rw [this]
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact coerce_DD t v (h v List.mem_cons_self)
    · exact sim_bindParams_dd ps vs (fun x hx => h x (List.mem_cons_of_mem _ hx)) p hp

/-- What the simulation assumes of the original body. -/
structure BodyOk (c : Ctx) (K : CoeK) : Prop where
  lf : loopFreeB c.fd.body = true
  nc : noContB c.fd.body = true
  sf : selfB c.fd.name c.fd.body = true
  nd : noDeclB c.fd.body = true
  uniq : (c.P ++ bindersB c.fd.body).Nodup
  bon : ∀ x ∈ bindersB c.fd.body, c.On x = true
  ron : ∀ x ∈ refsB c.fd.body, c.On x = true
  iok : invOkB K.LV K.SL c.fd.body = true
  cok : callsOkB (K.P c) c.fd.name c.fd.body = true

/-- The loop: from the top of a trip for the arguments `vs`, with frames `Fs` pending, it
returns what the frames owe on the original's result for `vs`. -/
theorem loop_sim {lay : Layouts} {c : Ctx} {K : CoeK} {B : List Stmt} {Mk : List String}
    (sh : SimHyp c Mk) (ch : CoeHyp c K) (hb : BodyOk c K) (hR : Rewrites c c.P c.fd.body B) : ∀ n, LoopGoal lay c K B Mk n := by
  intro n
  induction n with
  | zero => intro vs w h; exact h.elim
  | succ n IH =>
    intro vs w hrec T Fs R hT hU
    obtain ⟨hkT, hndT, hlk, hH, hF, hdd, hlen, hLV⟩ := hT
    have hkE : keys (bindParams c.fd.params vs) = c.P := si_bindParams_keys _ _ hlen
    have hI : BInv c K Mk c.P (bindParams c.fd.params vs) T c.fd.body := by
      refine ⟨⟨hlk, by rw [hkE]; exact sh.pNd, hndT, fun x hx => ⟨hb.bon x hx, ?_⟩,
          (List.nodup_append.mp hb.uniq).2.1, fun x hx => .inl (hb.ron x hx)⟩,
        ⟨[], by rw [hkE]; rfl, by rw [hkT]; rfl⟩, fun k hk => sh.pOn k (by rw [← hkE]; exact hk),
        fun x => by rw [hkE], hb.ron, hb.lf, hb.nc, hb.sf, hb.nd, hb.iok, hb.cok,
        sim_bindParams_dd _ _ hdd, inv_bindParams _ _ ch.pSL hLV⟩
      rw [hkE]; intro hm
      exact (List.nodup_append.mp hb.uniq).2.2 x hm x hx rfl
    obtain ⟨fl', hx, hfin⟩ := (sim_blk sh ch IH hR _ _ hrec T hI).2 w rfl Fs R hF hU hH
    have hTl : T.length = (Mk ++ c.P).length := by
      have := congrArg List.length hkT; simpa [keys] using this
    rcases hfin with ⟨R', rfl, hc⟩ | ⟨U2, rfl, _, R', hlp, hc⟩
    · exact ⟨R', Ex.lp_ret hx rfl, hc⟩
    · refine ⟨R', Ex.lp_next hx (.inr ?_) hlp, hc⟩
      simp only [trimFlow, hTl]

end Correctness.Passes.UR
