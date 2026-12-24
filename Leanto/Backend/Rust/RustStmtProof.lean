import Leanto.Backend.Rust.RustSwitchProof
/-!
# Statements do what the proved tree's do

`sts_ok`: every body that `sts` writes ends as the statements of the proved tree do.
-/
namespace Leanto.Backend.Rust.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Tree
open Leanto.Backend.TypeScript (leaves leavesS leavesC)
open Read (RE St B Pat blockLike)
open Model
attribute [local instance] rustLang

variable [JHost] {W : W} {K : Calls} {M : Module} {f : F} {S S' : List String} {c c' c0 : Cx} {ρ ρ' ρ0 ρ1 : JEnv} {σ σ' σ0 σ1 γ γ' : Model.Env}
  {t : Ty} {w : J} {v : Val} {x y : String} {Q Qi : Ctl → Prop} {k : Rest} {last la : Tail} {later later' : String → Bool} {b : B} {ss rest : List JS} {o o' : Out}
  {r : Rec} {go : Go}

/-- `binding`, where `x` is there and has no value yet. `ρb`: the variables that the rest has, without those of a block that `s` ends. -/
structure BindOk (W : Tree.W) (K : Calls) (M : Module) (f : F) (top : Bool) (bind : Cx → Tail → (String → Bool) → String → Ty → JS → List JS → Rest → Option B) : Prop where
  normal : ∀ {c last later x t s rest k b}, (∀ c b, k c = some b → Normal b) → bind c last later x t s rest k = some b → Normal b
  does : ∀ {S c0 ρ0 σ0 c ρ ρb σ γ last later x t s rest k b o Q}, At W S c0 ρ0 σ0 c ρ σ γ → (last ≠ .more → k = done) → (∀ x ∈ sets (s :: rest), x ∈ S) →
    (∀ c b, k c = some b → Normal b) → bind c last later x t s rest k = some b → Free (names γ) (usesB · b) → (x ∈ ρ0.map (·.1) → x ∈ S) →
    (∃ E, ρ.map (·.1) = E ++ ρb.map (·.1)) → (∃ E, ρb.map (·.1) = E ++ ρ0.map (·.1)) →
    (giving1 x s = true → ∃ o', DSs K ρ [s] o' ∧ Seq K ρ rest (Verification.pop ρb) o o') → (top = true → DSs K ρ (s :: rest) o) →
    Ends W M f S c0 ρ0 σ0 c last (s :: rest) k Q o → Runs M σ b Q

omit [JHost] in
theorem not_has (h : c.has x = false) : c.vars.lookup x = none ∧ c.unset.contains x = false := by
  unfold Cx.has at h; simp only [Bool.or_eq_false_iff] at h
  refine ⟨?_, h.2⟩
  cases e : c.vars.lookup x with
  | none => rfl
  | some => rw [e] at h; cases h.1
omit [JHost] in
theorem At.fresh (hA : At W S c0 ρ0 σ0 c ρ σ γ) (h : c.has x = false) : x ∉ ρ.map (·.1) := fun hm => by
  rw [hA.state.only x hm] at h; cases h
omit [JHost] in
/-- The proved tree has a new variable. -/
theorem At.new (hA : At W S c0 ρ0 σ0 c ρ σ γ) (h : c.has x = false) : (((x, w) :: ρ).map (·.1)).Nodup ∧ (∃ E, ((x, w) :: ρ).map (·.1) = E ++ ρ.map (·.1)) ∧
    (x ∈ ρ0.map (·.1) → x ∈ S) :=
  ⟨List.nodup_cons.2 ⟨hA.fresh h, hA.state.once⟩, ⟨[x], rfl⟩, fun hm => absurd (hA.since.vars_mem hm) (hA.fresh h)⟩
omit [JHost] in
/-- One that Rust doesn't have yet. -/
theorem At.waits (hA : At W S c0 ρ0 σ0 c ρ σ γ) (h : c.has x = false) : At W S c0 ρ0 σ0 { c.forget x with unset := x :: (c.forget x).unset } ((x, w) :: ρ) σ γ := by
  have hs := hA.state
  obtain ⟨hv, hu⟩ := not_has h
  have hf := hA.fresh h
  have hl : ∀ z, z ≠ x → List.lookup z ((x, w) :: ρ) = ρ.lookup z := fun z hz => look_cons_ne hz
  have un : ∀ z, (x :: (c.forget x).unset).contains z = true ↔ z = x ∨ c.unset.contains z = true := fun z => by
    by_cases h : z = x <;> simp [Cx.forget, h]
  have hun : Under c { c.forget x with unset := x :: (c.forget x).unset } := by
    refine ⟨fun _ _ h => h, fun _ h => h, fun z hz h => ?_, fun _ _ _ h h' => by rw [show c.vars.lookup _ = _ from h] at h'; cases h'⟩
    rcases (un z).1 h with rfl | h
    · rw [hv] at hz; cases hz
    · exact h
  have root : ∀ {p : List String}, (p.getLast? != some x) = true → look ((x, w) :: ρ) p = look ρ p := fun h => look_root hl (by simpa using h)
  refine ⟨⟨?_, hA.ghost.clear⟩, ?_, hA.under.trans hun, hA.used⟩
  · refine { hs with once := List.nodup_cons.2 ⟨hf, hs.once⟩, only := ?_, vars := ?_, facts := ?_, named := ?_, still := ?_, nots := ?_ }
    · intro z hz
      show ((c.vars.lookup z).isSome || (x :: (c.forget x).unset).contains z) = true
      rcases List.mem_cons.1 hz with rfl | hz
      · exact Bool.or_eq_true_iff.2 (.inr ((un _).2 (.inl rfl)))
      · have := hs.only z hz
        unfold Cx.has at this
        rcases Bool.or_eq_true_iff.1 this with h | h
        · exact Bool.or_eq_true_iff.2 (.inl h)
        · exact Bool.or_eq_true_iff.2 (.inr ((un z).2 (.inr h)))
    · intro a b d u h1 h2 h3
      have ha : a ≠ x := fun e => by subst e; rw [show c.vars.lookup a = _ from h1] at hv; cases hv
      rw [hl a ha] at h3
      refine hs.vars a b d u h1 ?_ h3
      rw [Bool.eq_false_iff] at h2 ⊢; exact fun h => h2 ((un a).2 (.inr h))
    · intro p t k ns hm u v d h1 h2 h3
      have hm := List.mem_filter.1 hm
      exact hs.facts p t k ns hm.1 u v d (by rw [← root hm.2]; exact h1) h2 h3
    · intro p t k ns hm u d h1 h2
      have hm := List.mem_filter.1 hm
      exact hs.named p t k ns hm.1 u d (by rw [← root hm.2]; exact h1) h2
    · exact fun p t k ns hm => hs.still p t k ns (List.mem_filter.1 hm).1
    · intro p t k hm u v d h1 h2 h3
      have hm := List.mem_filter.1 hm
      exact hs.nots p t k hm.1 u v d (by rw [← root hm.2]; exact h1) h2 h3
  · refine hA.since.own (x := x) (fun hm => absurd (hA.since.vars_mem hm) hf) (List.nodup_cons.2 ⟨hf, hs.once⟩) ⟨[x], rfl⟩ hl ?_
    cases e : c0.vars.lookup x with
    | none => rfl
    | some p => rw [hA.under.vars _ _ e] at hv; cases hv
omit [JHost] in
theorem declare_under (hA : At W S c0 ρ0 σ0 c ρ σ γ) (hv : c.vars.lookup x = none) : Under c (c.declare x t).1 := by
  have fr : (c.declare x t).2 ∉ c.taken := hA.state.free _ _
  refine ⟨fun z p h => ?_, fun _ h => .tail _ h, fun z _ h => List.contains_iff_mem.2 (List.mem_filter.1 (List.contains_iff_mem.1 h)).1, fun z y t' h h' => ?_⟩
  · have : z ≠ x := fun e => by subst e; rw [hv] at h; cases h
    exact (look_cons_ne this).trans h
  · by_cases hz : z = x
    · subst hz; have h : List.lookup z ((z, (c.declare z t).2, t) :: c.vars) = _ := h
      rw [look_cons_eq] at h; cases h; exact fr
    · have h : List.lookup z ((x, (c.declare x t).2, t) :: c.vars) = _ := h
      rw [look_cons_ne hz, h'] at h; cases h
omit [JHost] in
theorem At.drop {ρb : JEnv} (hA : At W S c0 ρ0 σ0 c ρ σ γ) (h : ∃ E, ρ.map (·.1) = E ++ ρb.map (·.1)) (h0 : ∃ E, ρb.map (·.1) = E ++ ρ0.map (·.1)) :
    At W S c0 ρ0 σ0 c (Verification.pop ρb ρ) σ γ := ⟨⟨hA.state.drop h, hA.ghost.clear⟩, hA.since.drop h h0, hA.under, hA.used⟩

omit [JHost] in
/-- What is asked at the end is the same where a variable more is declared. -/
theorem Ends.wider (E : Ends W M f S c0 ρ0 σ0 c last ss k Q o) (hu : Under c c') : Ends W M f S c0 ρ0 σ0 c' last ss k Q o := by
  cases o with
  | ret | cont => exact E
  | next ρ1 => 
    refine ⟨fun c1 b1 σ1 γ1 h1 hA hf he => E.1 c1 b1 σ1 γ1 h1 hA hf ⟨hu.trans he.under, fun z hz h => he.gave z hz ?_, he.still⟩, E.2⟩
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 h; rw [hu.vars _ _ hp]; rfl

/-! ## All of them -/

omit [JHost] in
theorem sets_app : ∀ {a b : List JS}, sets (a ++ b) = sets a ++ sets b
  | [], _ => rfl
  | s :: a, b => by simp only [List.cons_append, sets, sets_app (a := a), List.append_assoc]
omit [JHost] in
theorem giving_last {s : JS} : ∀ {a : List JS}, giving x (a ++ [s]) = true → giving1 x s = true
  | [], h => by simpa only [List.nil_append, giving] using h
  | s' :: a, h => by
    rcases giving_tail (ss := a ++ [s]) (by simpa using h) with ⟨h, _⟩ | h
    · simp at h
    · exact giving_last h
omit [JHost] in
theorem pop_names {ρ ρ1 : JEnv} {E} (h : ρ1.map (·.1) = E ++ ρ.map (·.1)) : (Verification.pop ρ ρ1).map (·.1) = ρ.map (·.1) := by
  have := congrArg List.length h; simp only [List.length_append, List.length_map] at this
  simp only [Verification.pop, List.map_drop]; rw [h, show ρ1.length - ρ.length = E.length by omega, List.drop_left]
/-- Statements leave the variables that were there, and maybe new ones before them. -/
theorem dss_ext {ρ ss o} : DSs K ρ ss o → ∀ {ρ'}, o = .next ρ' ∨ o = .cont ρ' → ∃ E, ρ'.map (·.1) = E ++ ρ.map (·.1)
  | .nil, _, h | .cont, _, h => by rcases h with h | h <;> cases h; exact ⟨[], rfl⟩
  | .const _ hs, _, h | .decl hs, _, h => by
    obtain ⟨E, h⟩ := dss_ext hs h; rw [List.map_cons] at h; exact ⟨_, h.trans (List.append_cons ..)⟩
  | .set _ hs, _, h => by obtain ⟨E, h⟩ := dss_ext hs h; exact ⟨E, by rw [h, jset_names]⟩
  | .ret _, _, h | .subRet _ _, _, h => by rcases h with h | h <;> cases h
  | .subCont _ hb, _, h => by
    rcases h with h | h <;> cases h
    obtain ⟨E, h⟩ := dss_ext hb (.inr rfl); exact ⟨[], by rw [pop_names h]; rfl⟩
  | .subNext _ hb hs, _, h => by
    obtain ⟨E, h1⟩ := dss_ext hb (.inl rfl)
    obtain ⟨F, h2⟩ := dss_ext hs h; exact ⟨F, by rw [h2, pop_names h1]⟩
omit [JHost] in
theorem pop_twice {ρb : JEnv} (h : ∃ E, ρ.map (·.1) = E ++ ρb.map (·.1)) {ρ'} : Verification.pop ρb (Verification.pop ρ ρ') = Verification.pop ρb ρ' := by
  obtain ⟨E, h⟩ := h
  have := congrArg List.length h; simp only [List.length_append, List.length_map] at this
  simp only [Verification.pop, List.drop_drop, List.length_drop]; congr 1; omega

theorem binding_ok {n} (hM : World W K M) (hG : GoOk W K M f (sts n f)) (hB : BindOk W K M f false (binding n f false)) (top : Bool) :
    BindOk W K M f top (binding (n + 1) f top) := by
  have hr := ex_does (W := W) (K := K) (M := M) hM n
  constructor
  · intro c last later x t s rest k b hk h
    unfold binding at h; split at h; · cases h
    have other : (if top = true then stLater (sts n f) c last later x t (s :: rest) k else none) = some b → Normal b := by
      intro h; split at h; · exact stLater_normal hG hk h
      · cases h
    dsimp only at h
    split at h
    · split at h
      · split at h
        · exact hG.normal (fun _ _ h => hB.normal hk h) h
        · exact other h
      · exact other h
    · split at h
      · exact stConst_normal hG hk h
      · exact other h
    · split at h
      · exact stGives_normal hG hk h
      · exact other h
  · intro S c0 ρ0 σ0 c ρ ρb σ γ last later x t s rest k b o Q hA hk hS hkn h hf hS' hb hb0 hd ht E
    have hS2 : ∀ x ∈ sets rest, x ∈ S := fun x hx => hS x (by rw [sets]; exact List.mem_append_right _ hx)
    unfold binding at h; split at h; · cases h
    rename_i hc
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_false, Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hc
    obtain ⟨⟨hlx, hx⟩, _⟩ := hc
    have other : (if top = true then stLater (sts n f) c last later x t (s :: rest) k else none) = some b → Runs M σ b Q := by
      intro h; split at h
      · exact stLater_ok hG hA hk hS hkn h hf hx hS' (fun _ _ => rfl) hA.state.once ⟨[], rfl⟩ (ht ‹_›) fun c' hu _ => E.wider hu
      · cases h
    dsimp only at h
    split at h
    · rename_i bd
      split at h
      · rename_i s' hl
        split at h
        · rename_i hg
          simp only [Bool.and_eq_true] at hg
          have hg := hg.1.1
          obtain ⟨pre, rfl⟩ := List.getLast?_eq_some_iff.1 hl
          rw [List.dropLast_concat] at h
          have hs' := giving_last hg
          obtain ⟨o1, d1, d2⟩ := hd (by simpa only [giving1] using hg)
          obtain ⟨bd', o2, sel, d3, d4⟩ := sel_ok rfl d1
          cases sel
          obtain ⟨o3, d5, d6⟩ := split_ok d3
          have hSb : ∀ x ∈ sets (pre ++ [s']), x ∈ S := fun x hx => hS x (by simp only [sets, sets1, List.mem_append] at hx ⊢; exact .inl hx)
          have hSp : ∀ x ∈ sets pre, x ∈ S := fun x hx => hSb x (by rw [sets_app]; exact List.mem_append_left _ hx)
          have hSl : ∀ x ∈ sets (s' :: rest), x ∈ S := fun x hx => by
            simp only [sets, List.mem_append] at hx
            rcases hx with hx | hx
            · exact hSb x (by rw [sets_app]; simp [sets, hx])
            · exact hS2 x hx
          -- `s'` and the rest, in one
          have seq : Seq K ρ rest (Verification.pop ρb) o o2 := by
            cases o2 with
            | ret => cases d4; exact d2
            | cont => cases d4; exact d2.trans (by simp only [pop_twice hb])
            | next => cases d4; simp only [Seq, pop_twice hb] at d2; exact d2
          refine hG.does hA (fun h => absurd rfl h) hSp (fun _ _ h => hB.normal hkn h) h hf d5 ?_
          have ex : ∀ {ρ1 σ1}, Since W S c0 ρ0 σ0 ρ1 σ1 → (∃ E, ρ1.map (·.1) = E ++ ρ.map (·.1)) → ∃ E, ρ1.map (·.1) = E ++ ρb.map (·.1) := fun _ h => by
            obtain ⟨E1, h1⟩ := h; obtain ⟨E2, h2⟩ := hb; exact ⟨E1 ++ E2, by rw [h1, h2, List.append_assoc]⟩
          have ext1 := fun ρ' => dss_ext (ρ' := ρ') d5
          cases o3 with
          | ret => cases d6; cases seq; exact fun v hv => ⟨(E v hv).1, nofun⟩
          | cont => cases d6; cases seq; exact fun σ1 h => ⟨(E _ (h.drop (ex h (ext1 _ (.inr rfl))) hb0)).1, nofun⟩
          | next ρ1 =>
            refine ⟨fun c1 b1 σ1 γ1 h1 hA1 hf1 he => ?_, nofun⟩
            refine hB.does (ρb := ρb) hA1 hk hSl hkn h1 hf1 hS' (ex hA1.since (ext1 _ (.inl rfl))) hb0 (fun _ => ⟨o2, by cases o2 <;> exact d6, by cases o2 <;> exact seq⟩) nofun ?_
            refine E.swap he.under (fun z hz => ?_) nofun
            rcases giving_tail hz with ⟨rfl, hz⟩ | hz
            · simp only [giving, giving1] at hz ⊢; exact giving_last hz
            · cases rest with
              | nil => simp [giving] at hz
              | cons r rs =>
                have e1 : ∀ s, giving z (s :: r :: rs) = (!(sets1 s).contains z && giving z (r :: rs)) := fun s => by rw [giving]; nofun
                have hz0 : giving z (.block (pre ++ [s']) :: r :: rs) = true := by assumption
                rw [e1, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff] at hz0
                rw [e1, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
                refine ⟨fun h => hz0.1 (List.contains_iff_mem.2 ?_), hz0.2⟩
                have h := List.contains_iff_mem.1 h
                simp only [sets1, sets_app, sets, List.mem_append]; exact .inr (.inl h)
        · exact other h
      · exact other h
    · rename_i y e
      split at h
      · rename_i hxy; subst hxy
        obtain ⟨o1, d1, d2⟩ := hd (by simp [giving1])
        cases d1 with
        | subRet s | subCont s | subNext s => cases s
        | @set _ _ _ w _ _ h1 h2 =>
        cases h2
        have hb' : ∃ E, (ρ.set x w).map (·.1) = E ++ ρb.map (·.1) := by rw [jset_names]; exact hb
        have hn' : ((ρ.set x w).map (·.1)).Nodup := by rw [jset_names]; exact hA.state.once
        obtain ⟨p1, p2, p3⟩ := jpop hb' hn'
        obtain ⟨q1, q2, q3⟩ := jpop hb hA.state.once
        refine stConst_ok hr hG (hA.drop hb hb0) hA hk hS2 hkn h hf hx hS' (fun z hz => ?_) (fun u hu => ?_) p2 ⟨[], by rw [p1, q1]; rfl⟩ h1 d2 (E.rest (declare_under hA hx) ?_ ?_)
        · by_cases hm : z ∈ ρb.map (·.1)
          · rw [p3 z hm, q3 z hm, jset_look, ite_eq_right hz]
          · rw [look_none (by rw [p1]; exact hm), look_none (by rw [q1]; exact hm)]
        · have := pop_sub hb' hn' hu
          rw [jset_look, ite_eq_left rfl] at this
          obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.1 this; exact h.symm
        · intro _ z hz hv
          simp only [giving1, beq_iff_eq] at hz; subst hz; rw [hx] at hv; cases hv
        · rintro _ z t' rfl
          rw [giving1, beq_eq_false_iff_ne]; rintro rfl; simp [Tail.gave] at hlx
      · exact other h
    · split at h
      · rename_i hg
        obtain ⟨o1, d1, d2⟩ := hd hg
        exact stGives_ok hG hA hk hS hkn h hf hx hlx hS' hg d1 d2 hb hb0 E
      · exact other h

theorem sts_all (hM : World W K M) : ∀ n, GoOk W K M f (sts n f) ∧ ∀ top, BindOk W K M f top (binding n f top)
  | 0 => ⟨⟨fun h => by simp [sts] at h, fun _ h => by simp [sts] at h, fun _ _ _ _ h => by simp [sts] at h⟩, fun _ => ⟨fun _ h => by simp [binding] at h, fun _ _ _ _ h => by simp [binding] at h⟩⟩
  | n + 1 => by
    obtain ⟨hG, hB⟩ := sts_all hM n
    have hr := ex_does (W := W) (K := K) (M := M) hM n
    refine ⟨⟨fun h => by simpa only [sts] using h, ?_, ?_⟩, fun top => binding_ok hM hG (hB false) top⟩
    · intro c last later ss k b hk h
      unfold sts at h; split at h
      · exact hk _ _ h
      · split at h; · cases h
        exact stConst_normal hG hk h
      · split at h; · cases h
        exact (hB true).normal hk h
      · split at h; · cases h
        exact stLater_normal hG hk h
      · exact stSet_normal hG hk h
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨_, _, rfl⟩ := h; split; · trivial
        · exact normal_block _ _
      · cases h; exact normal_block _ _
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨_, h1, _, h2, rfl⟩ := h; exact normal_then (hG.normal done_normal h1) (hG.normal hk h2)
      · exact stIf_normal hG hk h
      · exact stSwitch_normal hG hk h
    · intro S c0 ρ0 σ0 c ρ σ γ last later ss k b o Q hA hk hS hkn h hf hd E
      unfold sts at h; split at h
      · cases hd
        exact E.1 _ _ _ _ h hA hf ⟨.refl, fun z hz => by simp [giving] at hz, fun _ _ _ => by simp [giving]⟩
      · split at h; · cases h
        rename_i x t e rest hh
        have hh : c.has x = false := by simpa using hh
        obtain ⟨hv, _⟩ := not_has hh
        cases hd with
        | subRet s | subCont s | subNext s => cases s
        | @const _ _ _ _ w _ _ h1 h2 =>
        obtain ⟨n1, n2, n3⟩ := hA.new (w := w) hh
        refine stConst_ok hr hG hA hA hk (fun x hx => hS x (by simpa [sets, sets1] using hx)) hkn h hf hv n3 (fun z hz => look_cons_ne hz) (fun u hu => by rw [look_cons_eq] at hu; cases hu; rfl) n1 n2 h1 h2
          (E.rest (declare_under hA hv) (fun _ z hz => by simp [giving1] at hz) fun _ _ _ _ => by simp [giving1])
      · split at h; · cases h
        rename_i x t s rest hh
        have hh : c.has x = false := by simpa using hh
        cases hd with
        | subRet s | subCont s | subNext s => cases s
        | @decl _ _ _ _ _ h2 =>
        obtain ⟨n1, n2, n3⟩ := hA.new (w := .undef) hh
        have hA' := hA.waits (w := .undef) hh
        have hu := ((At.start (S := S) hA.ghost).waits (w := .undef) hh).under
        refine (hB true).does (ρb := (x, .undef) :: ρ) hA' hk (fun x hx => hS x (by simpa [sets, sets1] using hx)) hkn h hf n3 ⟨[], rfl⟩ hA'.since.ext (fun hg => ?_) (fun _ => h2)
          (E.swap hu (fun z hz => ?_) nofun)
        · obtain ⟨o1, d1, d2⟩ := split_ok (a := [s]) h2
          have p := fun ρ' => single_pop (ρ' := ρ') (fun y t e => by constructor <;> rintro rfl <;> simp [giving1] at hg) d1
          refine ⟨o1, d1, ?_⟩
          cases o1 with
          | ret => exact d2
          | cont ρ' => exact d2.trans (by rw [p ρ' (.inr rfl)]; rfl)
          | next ρ' => simp only [Seq, p ρ' (.inl rfl)]; exact d2
        · rcases giving_tail hz with ⟨h, _⟩ | h; · cases h
          · exact h
      · split at h; · cases h
        rename_i x t rest _ hh
        have hh : c.has x = false := by simpa using hh
        cases hd with
        | subRet s | subCont s | subNext s => cases s
        | @decl _ _ _ _ _ h2 =>
        obtain ⟨n1, n2, n3⟩ := hA.new (w := .undef) hh
        exact stLater_ok hG hA hk (fun x hx => hS x (by simpa [sets, sets1] using hx)) hkn h hf (not_has hh).1 n3 (fun z hz => look_cons_ne hz) n1 n2 h2
          fun c' hu _ => E.rest hu (fun _ z hz => by simp [giving1] at hz) fun _ _ _ _ => by simp [giving1]
      · cases hd with
        | subRet s | subCont s | subNext s => cases s
        | set h1 h2 => exact stSet_ok hr hG hA hk hS hkn h hf h1 h2 E
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨x, hx, rfl⟩ := h
        cases hd with
        | subRet s | subCont s | subNext s => cases s
        | ret h1 =>
        split at hf
        · rename_i hl
          rw [ite_eq_left hl]
          simp only [uses_gives] at hf
          obtain ⟨v, hv, sv⟩ := ghost_ev hA.ghost hr hx hf h1
          exact .gives (evals_runs hv ((E v sv).2 (by simpa using hl) σ))
        · rename_i hl
          rw [ite_eq_right hl]
          simp only [uses_block, usesS, uses1, uses, usesO, Bool.or_false] at hf
          obtain ⟨v, hv, sv⟩ := ghost_ev hA.ghost hr hx hf h1
          obtain ⟨n, hv⟩ := hv
          exact runs_one (r := .ret v) ⟨n + 2, by simp only [Model.stmts, eval]; rw [show eval n M σ x = _ from hv n (Nat.le_refl _)]; rfl⟩ (fun _ e => by cases e; rfl) (E v sv).1
      · cases h
        cases hd with
        | subRet s | subCont s | subNext s => cases s
        | cont =>
        have := E σ hA.since
        split
        · rename_i hl; exact .empty (this.2 (by simpa using hl))
        · exact runs_one (r := .cont σ) ⟨2, by simp only [Model.stmts, eval]; rfl⟩ (fun _ e => by cases e; rfl) this.1
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨a, h1, bm, h2, rfl⟩ := h
        obtain ⟨bd, o', sel, d1, d2⟩ := sel_ok rfl hd
        cases sel
        exact stBlock_ok hG hA hk hS hkn h1 h2 hf d1 d2 E
      · obtain ⟨bd, o', sel, d1, d2⟩ := sel_ok rfl hd
        cases sel with
        | ifS hq => exact stIf_ok hr hG ⟨hA, hk, hS, hkn, hq, d1, d2, E⟩ h hf
      · exact stSwitch_ok hr hG hA hk hS hkn h hf hd E
theorem sts_ok (hM : World W K M) (n) : GoOk W K M f (sts n f) := (sts_all hM n).1
end Leanto.Backend.Rust.Tree
