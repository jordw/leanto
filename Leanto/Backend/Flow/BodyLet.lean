import Leanto.Backend.Flow.BodyProof
/-!
# `let x = …;` of a statement that gives `x` its value

A language whose blocks can be values has no variable without one where the proved tree has: `let x; if q x = a else x = b` is
`let x = if q { a } else { b };` there.
-/
namespace Leanto.Backend.Body
open Flow.Body (Lang Env Ctl Then Given)
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS Leanto.Backend.Tree
open Leanto.Backend.Go (Data Kind)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

variable {V β : Type} {L : Side V β}
variable [Verification.Lang] [JHost] {K : Calls} {T : Ty} {S S' : List String} {c c' c0 : Cx β} {ρ ρ' ρ0 ρ1 : JEnv} {σ σ' σ0 σ1 : Env V} {γ γ' : Env V}
  {t : Ty} {w : J} {v : V} {x y : String} {Q : Ctl V → Prop} {k : Rest L} {last la : Tail} {b : L.B} {ss : List JS} {o : Out}
variable {r : Rec L} {go : Go L} {rest : List JS} {o' : Out}
theorem look_sub (h : ∀ x u, ρ'.lookup x = some u → ρ.lookup x = some u) : ∀ {p : List String} {u}, look ρ' p = some u → look ρ p = some u
  | [], _, e => by simp [look] at e
  | [z], _, e => h z _ e
  | f :: g :: p, u, e => by
    rw [look_cons (p := g :: p) (by simp)] at e ⊢
    obtain ⟨w, h1, h2⟩ := Option.bind_eq_some_iff.1 e
    rw [look_sub h h1]; exact h2
theorem pop_sub {ρb : JEnv} (h : ∃ E, ρ.map (·.1) = E ++ ρb.map (·.1)) (hn : (ρ.map (·.1)).Nodup) {u : J} (hx : (Verification.pop ρb ρ).lookup x = some u) : ρ.lookup x = some u := by
  obtain ⟨p1, _, p3⟩ := jpop h hn
  rw [← p3 x (by rw [← p1]; exact in_vnames.2 (by rw [hx]; rfl))]; exact hx
theorem State.drop {ρb : JEnv} (hs : State L c ρ σ) (h : ∃ E, ρ.map (·.1) = E ++ ρb.map (·.1)) : State L c (Verification.pop ρb ρ) σ := by
  obtain ⟨p1, p2, p3⟩ := jpop h hs.once
  have sub : ∀ x u, (Verification.pop ρb ρ).lookup x = some u → ρ.lookup x = some u := fun x u => pop_sub h hs.once
  refine { hs with once := p2, only := ?_, vars := ?_, facts := ?_, named := ?_, nots := ?_ }
  · intro x hx; rw [p1] at hx
    obtain ⟨E, h⟩ := h; exact hs.only x (by rw [h]; exact List.mem_append_right _ hx)
  · intro x y t w a b d; exact hs.vars x y t w a b (sub _ _ d)
  · intro p t k ns a w v d b; exact hs.facts p t k ns a w v d (look_sub sub b)
  · intro p t k ns a w d b; exact hs.named p t k ns a w d (look_sub sub b)
  · intro p t k a w v d b; exact hs.nots p t k a w v d (look_sub sub b)
theorem Since.drop {ρb : JEnv} (hs : Since L S c0 ρ0 σ0 ρ σ) (h : ∃ E, ρ.map (·.1) = E ++ ρb.map (·.1)) (h0 : ∃ E, ρb.map (·.1) = E ++ ρ0.map (·.1)) :
    Since L S c0 ρ0 σ0 (Verification.pop ρb ρ) σ := by
  obtain ⟨p1, p2, p3⟩ := jpop h hs.once
  refine { hs with ext := by rw [p1]; exact h0, once := p2, same := ?_, vals := ?_ }
  · intro x hx hS; rw [p3 x (by obtain ⟨E, h0⟩ := h0; rw [h0]; exact List.mem_append_right _ hx)]; exact hs.same x hx hS
  · intro x y t w a b d; exact hs.vals x y t w a b (pop_sub h hs.once d)
/-- What is asked of statements is asked of others that give the same variables their values. -/
theorem Ends.swap (E : Ends L T S c0 ρ0 σ0 c last ss k Q o) (hu : Under c c') {ss' : List JS} (hg : ∀ z, giving z ss = true → giving z ss' = true) (hn : ss ≠ []) :
    Ends L T S c0 ρ0 σ0 c' last ss' k Q o := by
  cases o with
  | ret | cont => exact E
  | next ρ1 =>
    refine ⟨fun c1 b1 σ1 γ1 h1 hA hf he => E.1 c1 b1 σ1 γ1 h1 hA hf ⟨hu.trans he.under, fun z hz h => he.gave z (hg z hz) ?_, fun x t hl => ?_⟩,
      fun x t v w σ1 h1 h2 h3 h4 _ => E.2 x t v w σ1 h1 h2 h3 h4 hn⟩
    · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 h; rw [hu.vars _ _ hp]; rfl
    · have := he.still x t hl
      rw [Bool.eq_false_iff] at this ⊢; exact fun h => this (hg x h)
/-- One that Rust doesn't have yet. -/
theorem At.waits (hA : At L S c0 ρ0 σ0 c ρ σ γ) (h : c.has x = false) : At L S c0 ρ0 σ0 { c.forget x with unset := x :: (c.forget x).unset } ((x, w) :: ρ) σ γ := by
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
  · refine { hs with w := L.of (c := c) rfl hs.w, once := List.nodup_cons.2 ⟨hf, hs.once⟩, only := ?_, vars := ?_, facts := ?_, named := ?_, still := ?_, nots := ?_ }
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
theorem At.drop {ρb : JEnv} (hA : At L S c0 ρ0 σ0 c ρ σ γ) (h : ∃ E, ρ.map (·.1) = E ++ ρb.map (·.1)) (h0 : ∃ E, ρb.map (·.1) = E ++ ρ0.map (·.1)) :
    At L S c0 ρ0 σ0 c (Verification.pop ρb ρ) σ γ := ⟨⟨hA.state.drop h, hA.ghost.clear⟩, hA.since.drop h h0, hA.under, hA.used⟩
/-- What is asked at the end is the same where a variable more is declared. -/
theorem Ends.wider (E : Ends L T S c0 ρ0 σ0 c last ss k Q o) (hu : Under c c') : Ends L T S c0 ρ0 σ0 c' last ss k Q o := by
  cases o with
  | ret | cont => exact E
  | next ρ1 => 
    refine ⟨fun c1 b1 σ1 γ1 h1 hA hf he => E.1 c1 b1 σ1 γ1 h1 hA hf ⟨hu.trans he.under, fun z hz h => he.gave z hz ?_, he.still⟩, E.2⟩
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 h; rw [hu.vars _ _ hp]; rfl
theorem sets_app : ∀ {a b : List JS}, sets (a ++ b) = sets a ++ sets b
  | [], _ => rfl
  | s :: a, b => by simp only [List.cons_append, sets, sets_app (a := a), List.append_assoc]
theorem giving_last {s : JS} : ∀ {a : List JS}, giving x (a ++ [s]) = true → giving1 x s = true
  | [], h => by simpa only [List.nil_append, giving] using h
  | s' :: a, h => by
    rcases giving_tail (ss := a ++ [s]) (by simpa using h) with ⟨h, _⟩ | h
    · simp at h
    · exact giving_last h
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
theorem pop_twice {ρb : JEnv} (h : ∃ E, ρ.map (·.1) = E ++ ρb.map (·.1)) {ρ'} : Verification.pop ρb (Verification.pop ρ ρ') = Verification.pop ρb ρ' := by
  obtain ⟨E, h⟩ := h
  have := congrArg List.length h; simp only [List.length_append, List.length_map] at this
  simp only [Verification.pop, List.drop_drop, List.length_drop]; congr 1; omega
/-- What a statement that declares nothing leaves has the variables that were there. -/
theorem single_pop {s : JS} (hs : ∀ y t e, s ≠ .const y t e ∧ s ≠ .decl y t) (h : DSs K ρ [s] o') {ρ'} (he : o' = .next ρ' ∨ o' = .cont ρ') : Verification.pop ρ ρ' = ρ' := by
  have pp : ∀ ρ', Verification.pop ρ (Verification.pop ρ ρ') = Verification.pop ρ ρ' := fun ρ' => by
    simp only [Verification.pop, List.drop_drop, List.length_drop]; congr 1; omega
  cases h with
  | const => exact absurd rfl (hs _ _ _).1
  | decl => exact absurd rfl (hs _ _ .null).2
  | @set _ y e w _ _ h1 h2 =>
    cases h2
    rcases he with h | h <;> cases h
    have : (ρ.set y w).length = ρ.length := by have := congrArg List.length (jset_names (ρ := ρ) (x := y) (w := w)); simpa using this
    simp [Verification.pop, this]
  | ret | subRet => rcases he with h | h <;> cases h
  | cont => rcases he with h | h <;> cases h; simp [Verification.pop]
  | subCont => rcases he with h | h <;> cases h; exact pp _
  | subNext h1 h2 h3 => cases h3; rcases he with h | h <;> cases h; exact pp _
/-- Statements, as the first ones and then the others. -/
theorem split_ok : ∀ {a b : List JS} {ρ}, DSs K ρ (a ++ b) o → ∃ o', DSs K ρ a o' ∧ Seq K ρ b id o o'
  | [], _, ρ, h => ⟨.next ρ, .nil, h⟩
  | s :: a, b, ρ, h => by
    cases h with
    | const h1 h2 => obtain ⟨o', h3, h4⟩ := split_ok h2; exact ⟨o', .const h1 h3, by cases o' <;> exact h4⟩
    | decl h2 => obtain ⟨o', h3, h4⟩ := split_ok h2; exact ⟨o', .decl h3, by cases o' <;> exact h4⟩
    | set h1 h2 => obtain ⟨o', h3, h4⟩ := split_ok h2; exact ⟨o', .set h1 h3, by cases o' <;> exact h4⟩
    | ret h => exact ⟨.ret _, .ret h, rfl⟩
    | cont => exact ⟨.cont _, .cont, rfl⟩
    | subRet h1 h2 => exact ⟨.ret _, .subRet h1 h2, rfl⟩
    | subCont h1 h2 => exact ⟨.cont _, .subCont h1 h2, rfl⟩
    | subNext h1 h2 h3 => obtain ⟨o', h4, h5⟩ := split_ok h3; exact ⟨o', .subNext h1 h2 h4, by cases o' <;> exact h5⟩
/-- One variable at most is given its value at the end. -/
theorem gives_one {ρ ss o} : DSs K ρ ss o → ∀ {ρ'}, o = .next ρ' → giving x ss = true → giving y ss = true → x = y
  | .nil, _, _, h, _ => by simp [giving] at h
  | .const _ hs, _, e, h, h' | .decl hs, _, e, h, h' => by
    rcases giving_tail h with ⟨_, h⟩ | h; · simp [giving1] at h
    rcases giving_tail h' with ⟨_, h'⟩ | h'; · simp [giving1] at h'
    exact gives_one hs e h h'
  | .set _ hs, _, e, h, h' => by
    rcases giving_tail h with ⟨rfl, h⟩ | h <;> rcases giving_tail h' with ⟨h0, h'⟩ | h'
    · simp only [giving, giving1, beq_iff_eq] at h h'; rw [h, h']
    · simp [giving] at h'
    · subst h0; simp [giving] at h
    · exact gives_one hs e h h'
  | .ret _, _, e, _, _ | .cont, _, e, _, _ | .subRet _ _, _, e, _, _ | .subCont _ _, _, e, _, _ => by cases e
  | .subNext sel hb hs, _, e, h, h' => by
    rcases giving_tail h with ⟨rfl, h⟩ | h <;> rcases giving_tail h' with ⟨h0, h'⟩ | h'
    · exact gives_one hb rfl (dsel_giving sel h) (dsel_giving sel h')
    · simp [giving] at h'
    · subst h0; simp [giving] at h
    · exact gives_one hs e h h'
theorem stGives_normal (hG : GoOk L K T go) (hk : ∀ c b, k c = some b → L.Normal b) {s : JS} (h : stGives go c last x t s rest k = some b) : L.Normal b := by
  simp only [stGives, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨_, h1, _, h, rfl⟩ := h; exact L.normal_letB (hG.normal done_normal h1) (hG.normal hk h)
/-- Where `x`, which will be named `y`, doesn't have its value yet. -/
theorem At.pending (hA : At L S c0 ρ0 σ0 c ρ σ γ) (hx : c.vars.lookup x = none) :
    At L S c0 ρ0 σ0 { (c.declare x t).1 with vars := c.vars, unset := x :: (c.declare x t).1.unset } ρ σ γ := by
  have hs := hA.state
  have un : ∀ z, (x :: (c.declare x t).1.unset).contains z = true ↔ z = x ∨ c.unset.contains z = true := fun z => by
    by_cases h : z = x <;> simp [Cx.declare, Cx.forget, h]
  refine ⟨⟨?_, fun y hy => ?_⟩, hA.since, hA.under.trans ?_, hA.used⟩
  · refine { hs with w := L.of (c := c) rfl hs.w, keeps := L.keep (fun _ h => .tail _ h) hs.keeps, used := ?_, only := ?_, vars := ?_, facts := ?_, named := ?_, still := ?_, nots := ?_ }
    · exact fun a b d h => .tail _ (hs.used a b d h)
    · intro z hz
      have := hs.only z hz
      unfold Cx.has at this ⊢
      rcases Bool.or_eq_true_iff.1 this with h | h
      · exact Bool.or_eq_true_iff.2 (.inl h)
      · exact Bool.or_eq_true_iff.2 (.inr ((un z).2 (.inr h)))
    · intro a b d w h h'
      refine hs.vars a b d w h ?_
      rw [Bool.eq_false_iff] at h' ⊢; exact fun h => h' ((un a).2 (.inr h))
    · exact fun p t k ns h => hs.facts p t k ns (List.mem_filter.1 h).1
    · exact fun p t k ns h => hs.named p t k ns (List.mem_filter.1 h).1
    · intro p t k ns h y hy
      have := hs.still p t k ns (List.mem_filter.1 h).1 y hy; exact ⟨.tail _ this.1, this.2⟩
    · exact fun p t k h => hs.nots p t k (List.mem_filter.1 h).1
  · have := hA.ghost.clear y hy; exact ⟨.tail _ this.1, this.2⟩
  · refine ⟨fun _ _ h => h, fun _ h => .tail _ h, fun z hz h => ?_, fun _ _ _ h h' => by rw [show c.vars.lookup _ = _ from h] at h'; cases h'⟩
    rcases (un z).1 h with rfl | h
    · rw [hx] at hz; cases hz
    · exact h
/-- `ρb`: the variables that the rest has. -/
theorem stGives_ok {ρb : JEnv} (hT : L.tail = true) (hG : GoOk L K T go) (hA : At L S c0 ρ0 σ0 c ρ σ γ) (hk : last ≠ .more ∨ L.tail = false → k = done) {s : JS} (hS : ∀ x ∈ sets (s :: rest), x ∈ S)
    (hkn : ∀ c b, k c = some b → L.Normal b) (h : stGives go c last x t s rest k = some b) (hf : L.Free (Names γ) b)
    (hx : c.vars.lookup x = none) (hlx : last.gave x = none) (hS' : x ∈ ρ0.map (·.1) → x ∈ S) (hs : giving1 x s = true) (d1 : DSs K ρ [s] o') (d2 : Seq K ρ rest (Verification.pop ρb) o o')
    (hb : ∃ E, ρ.map (·.1) = E ++ ρb.map (·.1)) (hb0 : ∃ E, ρb.map (·.1) = E ++ ρ0.map (·.1))
    (E : Ends L T S c0 ρ0 σ0 c last (s :: rest) k Q o) : L.Runs σ b Q := by
  have hS1 : ∀ x ∈ sets1 s, x ∈ S := fun x hx => hS x (by rw [sets]; exact List.mem_append_left _ hx)
  have hS2 : ∀ x ∈ sets rest, x ∈ S := fun x hx => hS x (by rw [sets]; exact List.mem_append_right _ hx)
  simp only [stGives, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨b1, h1, bm, hm, rfl⟩ := h
  obtain ⟨f1, f2⟩ := L.free_letB hf
  have d3 := fun ρ' => single_pop (ρ' := ρ') (fun y t e => by constructor <;> rintro rfl <;> simp [giving1] at hs) d1
  refine L.run_letB hT (hG.normal hkn hm) hA.state.fresh (hG.does ((At.start (S := sets1 s) hA.ghost).pending hx) (fun _ => rfl) (fun x hx => by simpa [sets] using hx) done_normal h1 f1 d1 ?_)
  have ext' : ∀ {ρ' σ1}, Since L (sets1 s) c ρ σ ρ' σ1 → ∃ E, ρ'.map (·.1) = E ++ ρb.map (·.1) := fun h => by
    obtain ⟨E1, h1⟩ := h.ext; obtain ⟨E2, h2⟩ := hb; exact ⟨E1 ++ E2, by rw [h1, h2, List.append_assoc]⟩
  cases o' with
  | ret w => cases d2; exact fun v hv => ⟨(E v hv).1, nofun⟩
  | cont ρ' =>
    cases d2; intro σ1 h
    have := hA.since.scope hA.under hA.used hS1 h .pop
    rw [d3 ρ' (.inr rfl)] at this
    exact ⟨(E _ (this.drop (ext' h) hb0)).1, nofun⟩
  | next ρ' =>
    refine ⟨fun c1 b1 σ1 γ1 _ _ _ he => ?_, fun x' t' v w σ1 hl hx' sv h _ => ?_⟩
    · have := he.still x t rfl; rw [giving, hs] at this; cases this
    · cases hl
      have hv0 : ∀ z y t w, c.vars.lookup z = some (y, t) → giving1 z s = true → ρ'.lookup z = some w → ∃ v, σ1.lookup y = some v ∧ L.Same t w v := by
        intro z y t' w' a b _
        have := gives_one d1 rfl (x := z) (y := x) (by simpa only [giving] using b) (by simpa only [giving] using hs)
        subst this; rw [hx] at a; cases a
      have g := ghost_past hA.ghost h (fun _ h => h) hv0 .pop
      rw [d3 ρ' (.inl rfl)] at g
      have sn := hA.since.scope hA.under hA.used hS1 h .pop
      rw [d3 ρ' (.inl rfl)] at sn
      have g : Ghost L (c.past s) (Verification.pop ρb ρ') (Flow.Body.pop σ σ1) γ := ⟨g.state.drop (ext' h), g.clear⟩
      have sn := sn.drop (ext' h) hb0
      have hon := (jpop (ext' h) h.once).2.1
      have hx' : ∀ u, (Verification.pop ρb ρ').lookup x = some u → u = w := fun u hu => hx' u (pop_sub (ext' h) h.once hu)
      have hP : At L S c0 ρ0 σ0 (c.past s) (Verification.pop ρb ρ') (Flow.Body.pop σ σ1) γ := ⟨g, sn, hA.under.trans past_under, hA.used⟩
      have hD := hP.declare (x := x) (t := t) (v := v) (U := ((c.past s).declare x t).1.unset) hx hS' (fun _ _ => rfl) hon ⟨[], rfl⟩ (fun z hz => by simp [Cx.declare, Cx.forget, hz])
        fun _ u hu => hx' u hu ▸ sv
      have hu : Under c ((c.past s).declare x t).1 := (past_under (s := s)).trans ((At.start (S := [x]) g).declare (x := x) (t := t) (v := v) (U := ((c.past s).declare x t).1.unset) hx
        (fun _ => .head _) (fun _ _ => rfl) hon ⟨[], rfl⟩ (fun z hz => by simp [Cx.declare, Cx.forget, hz]) fun _ u hu => hx' u hu ▸ sv).under
      refine hG.does hD hk hS2 hkn hm f2 d2 (E.rest hu ?_ ?_)
      · intro _ z hz hv
        have := gives_one d1 rfl (x := z) (y := x) (by simpa only [giving] using hz) (by simpa only [giving] using hs)
        subst this; rw [hx] at hv; cases hv
      · rintro rfl z t' rfl
        rw [Bool.eq_false_iff]; intro hz
        have := gives_one d1 rfl (x := z) (y := x) (by simpa only [giving] using hz) (by simpa only [giving] using hs)
        subst this; simp [Tail.gave] at hlx
/-- `binding`, where `x` is there and has no value yet. `ρb`: the variables that the rest has, without those of a block that `s` ends. -/
structure BindOk (L : Side V β) (K : Calls) (T : Ty) (top : Bool) (bind : Cx β → Tail → String → Ty → JS → List JS → Rest L → Option L.B) : Prop where
  normal : ∀ {c last x t s rest k b}, (∀ c b, k c = some b → L.Normal b) → bind c last x t s rest k = some b → L.Normal b
  does : ∀ {S c0 ρ0 σ0 c ρ ρb σ γ last x t s rest k b o Q}, At L S c0 ρ0 σ0 c ρ σ γ → (last ≠ .more ∨ L.tail = false → k = done) → (∀ x ∈ sets (s :: rest), x ∈ S) →
    (∀ c b, k c = some b → L.Normal b) → bind c last x t s rest k = some b → L.Free (Names γ) b → (x ∈ ρ0.map (·.1) → x ∈ S) →
    (∃ E, ρ.map (·.1) = E ++ ρb.map (·.1)) → (∃ E, ρb.map (·.1) = E ++ ρ0.map (·.1)) →
    (giving1 x s = true → ∃ o', DSs K ρ [s] o' ∧ Seq K ρ rest (Verification.pop ρb) o o') → (top = true → DSs K ρ (s :: rest) o) →
    Ends L T S c0 ρ0 σ0 c last (s :: rest) k Q o → L.Runs σ b Q
theorem binding_ok (hT : L.tail = true) (hr : Good L K r) (hG : GoOk L K T go) {n} (hB : BindOk L K T false (binding r go n false)) (top : Bool) :
    BindOk L K T top (binding r go (n + 1) top) := by
  constructor
  · intro c last x t s rest k b hk h
    unfold binding at h; split at h; · cases h
    have other : (if top = true then stLater go c last x t (s :: rest) k else none) = some b → L.Normal b := by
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
  · intro S c0 ρ0 σ0 c ρ ρb σ γ last x t s rest k b o Q hA hk hS hkn h hf hS' hb hb0 hd ht E
    have hS2 : ∀ x ∈ sets rest, x ∈ S := fun x hx => hS x (by rw [sets]; exact List.mem_append_right _ hx)
    unfold binding at h; split at h; · cases h
    rename_i hc
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hc
    obtain ⟨hlx, hx⟩ := hc
    have other : (if top = true then stLater go c last x t (s :: rest) k else none) = some b → L.Runs σ b Q := by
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
          refine hG.does hA (fun h => h.elim (absurd rfl) fun h => by rw [hT] at h; cases h) hSp (fun _ _ h => hB.normal hkn h) h hf d5 ?_
          have ex : ∀ {ρ1 σ1}, Since L S c0 ρ0 σ0 ρ1 σ1 → (∃ E, ρ1.map (·.1) = E ++ ρ.map (·.1)) → ∃ E, ρ1.map (·.1) = E ++ ρb.map (·.1) := fun _ h => by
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
        refine stConst_ok hr hG (hA.drop hb hb0) hA hk hS2 hkn h hf hx hS' (fun z hz => ?_) (fun u hu => ?_) p2 ⟨[], by rw [p1, q1]; rfl⟩ h1 d2 (fun ns => E.rest (declare_under hA hx ns) ?_ ?_)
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
        exact stGives_ok hT hG hA hk hS hkn h hf hx hlx hS' hg d1 d2 hb hb0 E
      · exact other h
theorem bindings_ok (hT : L.tail = true) (hr : Good L K r) (hG : GoOk L K T go) : ∀ n top, BindOk L K T top (binding r go n top)
  | 0, _ => ⟨fun _ h => by simp [binding] at h, fun _ _ _ _ h => by simp [binding] at h⟩
  | _ + 1, top => binding_ok hT hr hG (bindings_ok hT hr hG _ false) top

theorem stDecl_normal (hr : Good L K r) (hG : GoOk L K T go) {n} (hk : ∀ c b, k c = some b → L.Normal b) (h : stDecl r go n c last x t rest k = some b) : L.Normal b := by
  unfold stDecl at h; split at h
  · split at h
    · exact (bindings_ok ‹_› hr hG _ _).normal hk h
    · exact stLater_normal hG hk h
  · exact stLater_normal hG hk h
theorem stDecl_ok (hr : Good L K r) (hG : GoOk L K T go) {n} (hA : At L S c0 ρ0 σ0 c ρ σ γ) (hk : last ≠ .more ∨ L.tail = false → k = done) (hS : ∀ y ∈ sets rest, y ∈ S)
    (hkn : ∀ c b, k c = some b → L.Normal b) (h : stDecl r go n c last x t rest k = some b) (hf : L.Free (Names γ) b) (hh : c.has x = false)
    (hd : DSs K ((x, .undef) :: ρ) rest o) (E : Ends L T S c0 ρ0 σ0 c last (.decl x t :: rest) k Q o) : L.Runs σ b Q := by
  obtain ⟨n1, n2, n3⟩ := hA.new (w := .undef) hh
  have E' : ∀ c', Under c c' → Ends L T S c0 ρ0 σ0 c' last rest k Q o := fun c' hu => E.rest hu (fun _ z hz => by simp [giving1] at hz) fun _ _ _ _ => by simp [giving1]
  have later : ∀ {b}, stLater go c last x t rest k = some b → L.Free (Names γ) b → L.Runs σ b Q := fun h hf =>
    stLater_ok hG hA hk hS hkn h hf (not_has hh).1 n3 (fun z hz => look_cons_ne hz) n1 n2 hd fun c' hu _ => E' c' hu
  unfold stDecl at h; split at h
  · split at h
    · have hW := hA.waits (w := .undef) hh
      refine (bindings_ok ‹_› hr hG _ _).does (ρb := (x, .undef) :: ρ) hW hk hS hkn h hf n3 ⟨[], rfl⟩ hW.since.ext (fun hg => ?_) (fun _ => hd)
        (E' _ ((At.start (S := S) hA.ghost).waits (w := .undef) hh).under)
      obtain ⟨o1, d1, d2⟩ := split_ok (a := [_]) hd
      have p := fun ρ' => single_pop (ρ' := ρ') (fun y t e => by constructor <;> rintro rfl <;> simp [giving1] at hg) d1
      refine ⟨o1, d1, ?_⟩
      cases o1 with
      | ret => exact d2
      | cont ρ' => exact d2.trans (by rw [p ρ' (.inr rfl)]; rfl)
      | next ρ' => simp only [Seq, p ρ' (.inl rfl)]; exact d2
    · exact later h hf
  · exact later h hf
end Leanto.Backend.Body
