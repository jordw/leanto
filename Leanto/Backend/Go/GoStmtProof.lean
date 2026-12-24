import Leanto.Backend.Go.GoSwitchProof
/-!
# Every statement does what the proved tree's does

Declaring and setting variables, and `sts_ok`: all of the statements of a function.
-/
namespace Leanto.Backend.Go.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Tree
open Leanto.Backend.TypeScript (leaves leavesS leavesC)
open Check.Read Model
attribute [local instance] goLang

variable [JHost] {W : W} {N : Names} {K : Calls} {M : Module} {c c' c1 : Cx} {ρ ρ' ρ1 : JEnv} {σ σ' σ1 : Model.Env} {T t u : Ty} {w : J} {v : Val} {x y : String}
  {last : Bool} {b rest : List JS} {o : Verification.Out} {r' : Ctl} {ss : Code} {r : Rec} {go : Go} {e : JE} {s s' : Tree.Out}

/-! ## Declaring -/

section
omit [JHost]
theorem not_has (h : ¬ c.has x = true) : c.vars.lookup x = none ∧ c.unset.contains x = false := by
  unfold Cx.has at h; simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h; exact h
/-- `x` is declared, as `y`: it has its value, or is in `U`. -/
theorem At.declare (hs : At W N c ρ σ) (hx : c.has x ≠ true) (hN : N.lookup x = some (y, t)) {U : List String} (hU : ∀ z, z ≠ x → U.contains z = c.unset.contains z)
    (hv : U.contains x = false → Same W u w v) :
    At W N { c.forget x with vars := (x, y, u) :: c.vars, unset := U } ((x, w) :: ρ) ((y, v) :: σ) := by
  obtain ⟨hx1, hx2⟩ := not_has hx
  have hst := hs.state
  have hxρ : x ∉ ρ.map (·.1) := fun h => hx (hst.only x h)
  have vs : ∀ x' p, List.lookup x' ((x, y, u) :: c.vars) = some p → (x' = x ∧ p = (y, u)) ∨ (x' ≠ x ∧ c.vars.lookup x' = some p) := by
    intro x' p h; by_cases e : x' = x
    · subst e; rw [look_cons_eq] at h; cases h; exact .inl ⟨rfl, rfl⟩
    · rw [look_cons_ne e] at h; exact .inr ⟨e, h⟩
  have other : ∀ {x' y' t'}, x' ≠ x → c.vars.lookup x' = some (y', t') → y' ≠ y := by
    rintro x' _ t' e h rfl
    obtain ⟨t2, h2⟩ := hs.fit.names _ _ _ h
    exact e (hs.fit.apart _ _ _ _ _ h2 hN)
  have fact : ∀ {p t' k y'}, (p, t', k, some y') ∈ c.facts → y' ≠ y := by
    rintro p t' k _ h rfl; exact hs.fit.facts _ _ _ _ h _ _ hN
  have root : ∀ {p : List String}, (p.getLast? != some x) = true → look ((x, w) :: ρ) p = look ρ p := fun h => look_new (by simpa using h)
  refine ⟨⟨hst.w, hst.ok, hst.free, hst.reserved, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, hs.fit.apart, hs.fit.taken, ?_⟩, ?_⟩
  · intro z hz
    rcases List.mem_cons.1 hz with rfl | hz; exact (hs.fit.taken _ _ _ hN).2; exact hst.names z hz
  · intro x' y' t' h
    rcases vs _ _ h with ⟨_, e⟩ | ⟨_, h⟩
    · cases e; exact hs.fit.taken _ _ _ hN
    · exact hst.used _ _ _ h
  · exact List.nodup_cons.2 ⟨hxρ, hst.once⟩
  · intro z hz
    show ((List.lookup z ((x, y, u) :: c.vars)).isSome || U.contains z) = true
    by_cases e : z = x
    · subst e; rw [look_cons_eq]; rfl
    · have := hst.only z (by rcases List.mem_cons.1 hz with h | h; exact absurd h e; exact h)
      rw [look_cons_ne e, hU z e]; exact this
  · intro a b y' s s' h h'
    rcases vs _ _ h with ⟨e1, e⟩ | ⟨e1, h⟩ <;> rcases vs _ _ h' with ⟨e2, e'⟩ | ⟨e2, h'⟩
    · rw [e1, e2]
    · cases e; exact absurd rfl (other e2 h')
    · cases e'; exact absurd rfl (other e1 h)
    · exact hst.apart _ _ _ _ _ h h'
  · intro x' y' t' w' h hu hw
    rcases vs _ _ h with ⟨rfl, e⟩ | ⟨e, h⟩
    · cases e; rw [look_cons_eq] at hw; cases hw; exact ⟨v, look_cons_eq, hv hu⟩
    · rw [look_cons_ne e] at hw
      rw [look_cons_ne (other e h)]
      exact hst.vars x' y' t' w' h ((hU x' e).symm.trans hu) hw
  · intro p t' k y' hm w' v' d a
    have hm := List.mem_filter.1 hm
    rw [root hm.2] at a; exact hst.facts _ _ _ _ hm.1 w' v' d a
  · intro p t' k y' hm w' a
    have hm := List.mem_filter.1 hm
    rw [root hm.2] at a; rw [look_cons_ne (fact hm.1)]; exact hst.named _ _ _ _ hm.1 w' a
  · intro p t' k y' hm
    have hm := (List.mem_filter.1 hm).1
    refine ⟨(hst.still _ _ _ _ hm).1, fun x' t2 h => ?_⟩
    rcases vs _ _ h with ⟨_, e⟩ | ⟨_, h⟩
    · cases e; exact fact hm rfl
    · exact (hst.still _ _ _ _ hm).2 _ _ h
  · intro p t' k hm w' v' d a
    have hm := List.mem_filter.1 hm
    rw [root hm.2] at a; exact hst.nots _ _ _ hm.1 w' v' d a
  · intro x' y' t' h
    rcases vs _ _ h with ⟨rfl, e⟩ | ⟨_, h⟩
    · cases e; exact ⟨_, hN⟩
    · exact hs.fit.names _ _ _ h
  · intro p t' k y' hm; exact hs.fit.facts _ _ _ _ (List.mem_filter.1 hm).1
  · intro x' y' t' h
    rcases vs _ _ h with ⟨rfl, e⟩ | ⟨e, h⟩
    · cases e; rw [look_cons_eq]; rfl
    · rw [look_cons_ne (other e h)]; exact hs.bound _ _ _ h
theorem After.declare (hs : At W N c ρ σ) (hx : c.has x ≠ true) (hN : N.lookup x = some (y, t)) : After W c [] (fun _ => false) ρ σ ((x, w) :: ρ) ((y, v) :: σ) := by
  obtain ⟨hx1, _⟩ := not_has hx
  have hxρ : x ∉ ρ.map (·.1) := fun h => hx (hs.state.only x h)
  have var : ∀ {x' t'}, c.vars.lookup x' = some (y, t') → False := by
    intro x' t' h
    obtain ⟨t2, h2⟩ := hs.fit.names _ _ _ h
    have := hs.fit.apart _ _ _ _ _ h2 hN; subst this; rw [hx1] at h; cases h
  refine ⟨⟨[x], rfl⟩, List.nodup_cons.2 ⟨hxρ, hs.state.once⟩, fun z hz _ => look_cons_ne fun e => hxρ (e ▸ hz), ⟨[y], rfl, fun z hz => ?_⟩, ?_, ?_, ?_⟩
  · simp at hz; subst hz
    refine ⟨?_, (hs.fit.taken _ _ _ hN).2⟩
    rintro (⟨x', t', h⟩ | ⟨p, t', k, h, _⟩)
    · exact var h
    · exact hs.fit.facts _ _ _ _ h _ _ hN
  · rintro p t' k z hm _; exact look_cons_ne fun e => hs.fit.facts _ _ _ _ hm _ _ (e ▸ hN)
  · intro x' z t' h; rw [look_cons_ne fun e => var (e ▸ h)]; exact hs.bound _ _ _ h
  · intro x' z t' w' h hu hw
    rw [look_cons_ne fun e => var (e ▸ h)]
    rw [look_cons_ne fun e => by subst e; rw [hx1] at h; cases h] at hw
    exact hs.state.vars _ _ _ _ h (hu.elim id nofun) hw
theorem Under.declare {S : List String} {G G1 : String → Bool} (hs : At W N c ρ σ) (hx : c.has x ≠ true) {U : List String} (hU : ∀ z, z ≠ x → U.contains z = c.unset.contains z)
    (hG : ∀ z, G z = true → G1 z = true) : Under c { c.forget x with vars := (x, y, u) :: c.vars, unset := U } ρ S G G1 := by
  obtain ⟨hx1, _⟩ := not_has hx
  have ne : ∀ {z}, (c.vars.lookup z).isSome → z ≠ x := by rintro z h rfl; rw [hx1] at h; cases h
  refine ⟨fun z p h => ?_, fun p t' k y' hm ⟨z, hz, hp, _⟩ => List.mem_filter.2 ⟨hm, ?_⟩, fun z hz h => ?_⟩
  · show List.lookup z ((x, y, u) :: c.vars) = some p
    rw [look_cons_ne (ne (by rw [h]; rfl))]; exact h
  · dsimp only; rw [hp]
    have : z ≠ x := by rintro rfl; exact hx (hs.state.only z hz)
    simpa using this
  · exact h.imp (fun h => (hU z (ne hz)).trans h) (hG z)
theorem forget_unset {z} (h : z ≠ x) : (c.forget x).unset.contains z = c.unset.contains z := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]
  show z ∈ c.unset.filter (· != x) ↔ _
  rw [List.mem_filter]; simp [h]
theorem forget_self : (c.forget x).unset.contains x = false := by
  cases h : (c.forget x).unset.contains x with
  | false => rfl
  | true => have := (List.mem_filter.1 (List.contains_iff_mem.1 h)).2; simp at this

/-! ## Setting -/

/-- `x`, which is `y`, has a new value in both. -/
theorem At.set (hs : At W N c ρ σ) (hx : c.vars.lookup x = some (y, t)) (hv : Same W t w v) (h1 : σ'.map (·.1) = σ.map (·.1)) (h2 : σ'.lookup y = some v)
    (h3 : ∀ z, z ≠ y → σ'.lookup z = σ.lookup z) : At W N (c.forget x) (ρ.set x w) σ' ∧ After W c [x] (· == x) ρ σ (ρ.set x w) σ' := by
  have hst := hs.state
  have jne : ∀ {z}, z ≠ x → (ρ.set x w).lookup z = ρ.lookup z := fun h => by rw [jset_look, ite_eq_right h]
  have root : ∀ {p : List String}, (p.getLast? != some x) = true → look (ρ.set x w) p = look ρ p := fun h => look_set (by simpa using h)
  have fact : ∀ {p t' k y'}, (p, t', k, some y') ∈ c.facts → y' ≠ y := by
    rintro p t' k _ h rfl; exact (hst.still _ _ _ _ h).2 _ _ hx
  have vars : ∀ x' y' t' w', c.vars.lookup x' = some (y', t') → (x' ≠ x → c.unset.contains x' = false) → (ρ.set x w).lookup x' = some w' → ∃ v, σ'.lookup y' = some v ∧ Same W t' w' v := by
    intro x' y' t' w' h hu hw
    by_cases e : x' = x
    · subst e; rw [hx] at h; cases h
      rw [jset_look, ite_eq_left rfl] at hw
      cases hl : ρ.lookup x' with
      | none => rw [hl] at hw; cases hw
      | some => rw [hl] at hw; cases hw; exact ⟨v, h2, hv⟩
    · rw [jne e] at hw; rw [h3 _ fun e' => e (hst.apart _ _ _ _ _ (e' ▸ h) hx)]
      exact hst.vars _ _ _ _ h (hu e) hw
  have bound : ∀ x' y' t', c.vars.lookup x' = some (y', t') → (σ'.lookup y').isSome := by
    intro x' y' t' h
    by_cases e : y' = y
    · rw [e, h2]; rfl
    · rw [h3 _ e]; exact hs.bound _ _ _ h
  refine ⟨⟨{ hst with names := by rw [h1]; exact hst.names, once := by rw [jset_names]; exact hst.once, only := ?_, vars := ?_, facts := ?_, named := ?_, still := ?_, nots := ?_ },
    { hs.fit with facts := fun p t' k y' hm => hs.fit.facts _ _ _ _ (List.mem_filter.1 hm).1 }, bound⟩, ⟨⟨[], by rw [jset_names]; rfl⟩, by rw [jset_names]; exact hst.once, ?_, ⟨[], by rw [h1]; rfl, nofun⟩, ?_, bound, ?_⟩⟩
  · intro z hz; rw [jset_names] at hz
    have := hst.only z hz
    show ((c.vars.lookup z).isSome || (c.forget x).unset.contains z) = true
    by_cases e : z = x
    · subst e; rw [hx]; rfl
    · rw [forget_unset e]; exact this
  · intro x' y' t' w' h hu hw
    exact vars _ _ _ _ h (fun e => by rw [← forget_unset e]; exact hu) hw
  · intro p t' k y' hm w' v' d a
    have hm := List.mem_filter.1 hm
    rw [root hm.2] at a; exact hst.facts _ _ _ _ hm.1 w' v' d a
  · intro p t' k y' hm w' a
    have hm := List.mem_filter.1 hm
    rw [root hm.2] at a; rw [h3 _ (fact hm.1)]; exact hst.named _ _ _ _ hm.1 w' a
  · intro p t' k y' hm; exact hst.still _ _ _ _ (List.mem_filter.1 hm).1
  · intro p t' k hm w' v' d a
    have hm := List.mem_filter.1 hm
    rw [root hm.2] at a; exact hst.nots _ _ _ hm.1 w' v' d a
  · intro z _ hz; exact jne (by simpa using hz)
  · intro p t' k y' hm _; exact h3 _ (fact hm)
  · intro x' y' t' w' h hu hw
    exact vars _ _ _ _ h (fun e => hu.elim id fun h => absurd (by simpa using h) e) hw
theorem Under.set {S : List String} {G G1 : String → Bool} (hS : x ∈ S) (hG : ∀ z, G z = true → z = x ∨ G1 z = true) : Under c (c.forget x) ρ S G G1 where
  vars := fun _ _ h => h
  facts := fun p t' k y' hm ⟨z, _, hp, hz⟩ => List.mem_filter.2 ⟨hm, by dsimp only; rw [hp]; simp; rintro rfl; exact hz hS⟩
  unset := fun z _ h => by
    by_cases e : z = x
    · subst e; exact .inl forget_self
    · rw [forget_unset e]; exact h.imp id fun h => (hG z h).resolve_left e

/-! ## Running -/

theorem run_blank {n : String} {x : X} (h : Evals M σ x v) (hv : held v = some v) : Gives (stmt · M σ (.decl "_" n (some x))) (.next σ) :=
  (Gives.map (k := fun _ => Ctl.next σ) (h.bind (k := fun _ => held) (.const hv))).succ fun _ => by rw [stmt]; simp only [ite_true]
theorem run_empty {n : String} : Gives (stmt · M σ (.decl y n none)) (.next ((y, .unset) :: σ)) := (Gives.const rfl).succ fun _ => by rw [stmt]
theorem run_set {x : X} (h : Evals M σ x v) (hv : held v = some v) (hy : (σ.lookup y).isSome) : Gives (stmt · M σ (.set y x)) (.next (Model.set σ y v)) :=
  (Gives.bind (h.bind (k := fun _ => held) (.const hv)) (k := fun _ v => if (σ.lookup y).isSome then some (.next (Model.set σ y v)) else none) (.const (by rw [hy]; rfl))).succ
    fun _ => by rw [stmt]
theorem run_ret {x : X} (h : Evals M σ x v) (hv : held v = some v) : Gives (stmt · M σ (.ret x)) (.ret v) :=
  (Gives.map (k := Ctl.ret) (h.bind (k := fun _ => held) (.const hv))).succ fun _ => by rw [stmt]
theorem gives_end {s : S} (hr : ∀ σ1, r' ≠ .next σ1) (h : Gives (stmt · M σ s) r') {more : Code} : Gives (stmts · M σ (s :: more)) r' :=
  gives_stop (a := [s]) (b := more) hr (gives_one h)
theorem id_value (h : Evals M σ (.id y) v) (hy : (σ.lookup y).isSome) : σ.lookup y = some v := by
  obtain ⟨n, h⟩ := h
  have := h (n + 1) (by omega)
  obtain ⟨v', hv⟩ := Option.isSome_iff_exists.1 hy
  simp only [eval, hv] at this
  rw [hv]; unfold held at this; split at this <;> simp_all
end

/-! ## Where a statement needs others before it -/

omit [JHost] in
/-- What `written` puts together does what is asked. -/
theorem written_ok {p : G Code} {S : List String} {G : String → Bool} (h : written c p = some ss) (hs : At W N c ρ σ)
    (h' : ∀ ss s', p { taken := c.taken } = some (ss, s') → ∃ σ' r, Step M { taken := c.taken } s' σ σ' ∧ Gives (stmts · M σ' ss) r ∧ Ok W T last c S G ρ σ' o r) :
    ∃ r, Gives (stmts · M σ ss) r ∧ Ok W T last c S G ρ σ o r := by
  obtain ⟨⟨a, s'⟩, h1, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨σ', r, st, h2, h3⟩ := h' a s' h1
  obtain ⟨new, e, run⟩ := st.runs
  obtain ⟨n, rfl, hn⟩ := st.more
  refine ⟨r, ?_, h3.new hs hn rfl rfl fun _ h => h⟩
  have e : s'.before = new := by simpa using e
  dsimp only; rw [e]; exact run.gives h2
omit [JHost] in
theorem rest_bind {go : Cx → Option Code} {q : Code → G Code} (h : (rest' c go >>= q) s = some (ss, s')) : ∃ a, go { c with taken := s.taken } = some a ∧ q a s = some (ss, s') := by
  obtain ⟨a, s₁, h1, h2⟩ := bind_eq.1 h
  have h1 := of_eq.1 h1
  exact ⟨a, h1.1, h1.2 ▸ h2⟩
omit [JHost] in
theorem of_written {α} {p : Option α} {q : α → G Code} (h : written c (do let x ← of p; q x) = some ss) : ∃ x, p = some x ∧ written c (q x) = some ss := by
  obtain ⟨⟨a, s'⟩, h1, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨x, h2, h3⟩ := of_bind.1 h1
  exact ⟨x, h2, Option.map_eq_some_iff.2 ⟨_, h3, rfl⟩⟩
theorem Right.wide {l : List String} (h : Right W N K M T { c with taken := l } last b ρ ss) (hl : ∀ y ∈ c.taken, y ∈ l) : Right W N K M T c last b ρ ss := fun σ o hs hd => by
  obtain ⟨r, a, b⟩ := h σ o (hs.wide hl) hd; exact ⟨r, a, b.same hs rfl rfl fun _ h => h⟩

/-! ## Each statement -/

theorem const_inv {q} (h : DSs K ρ (.const x q e :: b) o) : ∃ w, DEv K ρ e w ∧ DSs K ((x, w) :: ρ) b o := by
  cases h with | const h h' => exact ⟨_, h, h'⟩ | subRet h => cases h | subCont h => cases h | subNext h => cases h
theorem set_inv (h : DSs K ρ (.set x e :: b) o) : ∃ w, DEv K ρ e w ∧ DSs K (ρ.set x w) b o := by
  cases h with | set h h' => exact ⟨_, h, h'⟩ | subRet h => cases h | subCont h => cases h | subNext h => cases h
theorem decl_inv {q} (h : DSs K ρ (.decl x q :: b) o) : DSs K ((x, .undef) :: ρ) b o := by
  cases h with | decl h => exact h | subRet h => cases h | subCont h => cases h | subNext h => cases h
theorem ret_inv (h : DSs K ρ (.ret e :: b) o) : ∃ w, DEv K ρ e w ∧ o = .ret w := by
  cases h with | ret h => exact ⟨_, h, rfl⟩ | subRet h => cases h | subCont h => cases h | subNext h => cases h
theorem cont_inv (h : DSs K ρ (.cont :: b) o) : o = .cont ρ := by
  cases h with | cont => rfl | subRet h => cases h | subCont h => cases h | subNext h => cases h

theorem const_ok (hr : Good W K M r) (hgo : GoOk W N K M T go) {q} (hx : c.has x ≠ true) (hs : At W N c ρ σ) (hd : DSs K ρ (.const x q e :: b) o) (h : written c (do
      let s ← r c true u e
      let y ← of (N.lookup x)
      let ss ← rest' c fun c => go { c.forget x with vars := (x, y.1, u) :: c.vars } last b
      if usesS y.1 ss then pure (.decl y.1 "" (some s) :: ss) else if putsS y.1 ss then G.none else pure (.decl "_" "" (some s) :: ss)) = some ss) :
    ∃ r, Gives (stmts · M σ ss) r ∧ Ok W T last c (sets (.const x q e :: b)) (giving · (.const x q e :: b)) ρ σ o r := by
  obtain ⟨w, he, hd⟩ := const_inv hd
  refine written_ok h hs fun ss s' h => ?_
  obtain ⟨z, s₁, h1, h⟩ := bind_eq.1 h
  obtain ⟨⟨y, t⟩, hN, h⟩ := of_bind.1 h
  obtain ⟨more, h2, h⟩ := rest_bind h
  obtain ⟨σ', v, st, hz, hv⟩ := hr c true u e _ ρ σ _ hs.state (fun _ h => h) he z _ h1
  have hs1 := hs.more st.more
  obtain ⟨hy, hyr⟩ := hs.fit.taken _ _ _ hN
  have hy_ : y ≠ "_" := by rintro rfl; exact hyr (lits (by simp))
  have hU : ∀ z, z ≠ x → (c.forget x).unset.contains z = c.unset.contains z := fun _ h => forget_unset h
  have hs2 := ((hs1.declare (w := _) (v := v) hx hN hU fun _ => hv).wide (l := s₁.taken) st.taken)
  obtain ⟨r, h3, h4⟩ := hgo _ _ _ _ _ h2 _ o hs2 hd
  have h5 : Ok W T last c (sets (.const x q e :: b)) (giving · (.const x q e :: b)) ρ σ' o r := by
    have h4 := h4.same (hs1.declare (w := _) (v := v) hx hN hU fun _ => hv) rfl rfl fun _ h => h
    refine (After.declare hs1 hx hN).ok h4 (.declare hs1 hx hU fun z hz => ?_) (.declare hs1 hx hU fun _ => nofun) (fun _ _ => nofun) fun z _ hz => by simpa [sets, sets1] using hz
    rcases giving_tail hz with ⟨_, h⟩ | h; · simp [giving1] at h
    exact h
  dsimp only at h
  split at h
  · obtain ⟨rfl, rfl⟩ := pure_eq.1 h
    exact ⟨σ', r, st, stmts_cons (run_decl hz.now hv.held hy_) h3, h5⟩
  · rename_i hu
    split at h; · exact (none_eq.1 h).elim
    rename_i hp
    obtain ⟨rfl, rfl⟩ := pure_eq.1 h
    obtain ⟨r, h3, h5⟩ := unused_ok (by simpa using hu) (by simpa using hp) h3 h5
    exact ⟨σ', r, st, stmts_cons (run_blank hz.now hv.held) h3, h5⟩

theorem set_ok (hr : Good W K M r) (hgo : GoOk W N K M T go) (hs : At W N c ρ σ) (hd : DSs K ρ (.set x e :: b) o) (h : written c (do
      let y ← of (c.vars.lookup x)
      let s ← r c true y.2 e
      let ss ← rest' c fun c => go (c.forget x) last b
      pure (if sameX s (.id y.1) then ss else .set y.1 s :: ss)) = some ss) :
    ∃ r, Gives (stmts · M σ ss) r ∧ Ok W T last c (sets (.set x e :: b)) (giving · (.set x e :: b)) ρ σ o r := by
  obtain ⟨w, he, hd⟩ := set_inv hd
  refine written_ok h hs fun ss s' h => ?_
  obtain ⟨⟨y, t⟩, hx, h⟩ := of_bind.1 h
  obtain ⟨z, s₁, h1, h⟩ := bind_eq.1 h
  obtain ⟨more, h2, h⟩ := rest_bind h
  obtain ⟨rfl, rfl⟩ := pure_eq.1 h
  obtain ⟨σ', v, st, hz, hv⟩ := hr c true t e _ ρ σ _ hs.state (fun _ h => h) he z _ h1
  have hs1 := hs.more st.more
  have go : ∀ σ2 : Model.Env, σ2.map (·.1) = σ'.map (·.1) → σ2.lookup y = some v → (∀ z, z ≠ y → σ2.lookup z = σ'.lookup z) →
      ∃ r, Gives (stmts · M σ2 more) r ∧ Ok W T last c (sets (.set x e :: b)) (giving · (.set x e :: b)) ρ σ' o r := by
    intro σ2 e1 e2 e3
    obtain ⟨h3, h4⟩ := hs1.set hx hv e1 e2 e3
    obtain ⟨r, h5, h6⟩ := hgo _ _ _ _ _ h2 _ o (h3.wide st.taken) hd
    have h6 := h6.same h3 rfl rfl fun _ h => h
    refine ⟨r, h5, h4.ok h6 (.set (by simp [sets, sets1]) fun z hz => ?_) (.set (by simp [sets, sets1]) fun _ => nofun) (fun z _ hz => ?_) fun z _ hz => ?_⟩
    · rcases giving_tail hz with ⟨_, h⟩ | h; · exact .inl (by simpa [giving1] using h)
      exact .inr h
    · simp at hz; subst hz; simp [sets, sets1]
    · simp only [sets, List.mem_append]; exact .inr hz
  have hb := hs1.bound _ _ _ hx
  dsimp only
  split
  · rename_i hsame; have := sameX_eq hsame; subst this
    obtain ⟨r, a, b⟩ := go σ' rfl (id_value hz.now hb) fun _ _ => rfl
    exact ⟨σ', r, st, a, b⟩
  · obtain ⟨r, a, b⟩ := go (Model.set σ' y v) set_names (by rw [set_look, ite_eq_left rfl]; obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hb; rw [hu]; rfl)
      fun z hz => by rw [set_look, ite_eq_right hz]
    exact ⟨σ', r, st, stmts_cons (run_set hz.now hv.held hb) a, b⟩

/-- A variable that is given its value by statements of its own. -/
theorem decl_ok (hgo : GoOk W N K M T go) {q} {a : List JS} {a' more : Code} (hx : c.has x ≠ true) (hg : giving x a = true) (hN : N.lookup x = some (y, t)) (hs : At W N c ρ σ)
    (hd : DSs K ρ (.decl x q :: .block a :: b) o) {c' : Cx} (hc : c' = { c.forget x with vars := (x, y, u) :: c.vars, unset := x :: c.unset })
    (h1 : go c' false a = some a') (h2 : go (c'.past (.block a)) last b = some more) :
    ∃ r, Gives (stmts · M σ (.decl y "" none :: sequence a' (mention y more))) r ∧ Ok W T last c (sets (.decl x q :: .block a :: b)) (giving · (.decl x q :: .block a :: b)) ρ σ o r := by
  replace hd := decl_inv hd
  subst hc
  have hU : ∀ z, z ≠ x → (x :: c.unset).contains z = c.unset.contains z := fun z h => by simp [h]
  have hs1 := hs.declare (u := u) (w := .undef) (v := .unset) hx hN hU (by simp)
  obtain ⟨b0, o1, hb, hD, hj⟩ := sub_inv (s := .block a) trivial hd
  cases hb with | block =>
  obtain ⟨r, h3, h4⟩ := sequence_ok (last := last) hs1 .block hj (hgo _ _ _ _ _ h1 _ _ hs1 hD) (more := mention y more) fun ρ' _ hn => by
    have h5 := hgo _ _ _ _ (Verification.pop ((x, .undef) :: ρ) ρ') h2
    unfold mention; split; · exact h5
    intro σ o hs hd
    obtain ⟨r, h6, h7⟩ := h5 σ o hs hd
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (in_vnames.1 (show x ∈ (Verification.pop ((x, .undef) :: ρ) ρ').map (·.1) by rw [hn]; exact .head _))
    have hxv : List.lookup x ((x, y, u) :: c.vars) = some (y, u) := look_cons_eq
    obtain ⟨v, hy, hv⟩ := hs.state.vars x y u w hxv (past_unset (by exact hxv ▸ rfl) (.inr (by simpa only [giving1] using hg))) hw
    exact ⟨r, stmts_cons (run_blank (ev_var hy hv.held) hv.held) h6, h7⟩
  refine ⟨r, stmts_cons run_empty h3, (After.declare hs hx hN).ok h4 (.declare hs hx hU fun z hz => ?_) (.declare hs hx hU fun _ => nofun) (fun _ _ => nofun) fun z _ hz => by simpa [sets, sets1] using hz⟩
  rcases giving_tail hz with ⟨h, _⟩ | h; · cases h
  exact h

/-- `if`, where what is after it is known to be so as `hm` says. -/
theorem if_ok (hq : ∀ c t e, Quiet (r c false t e)) (hr : Good W K M r) (hgo : GoOk W N K M T go) {q : JE} {a a' : List JS} {a2 : Code} (hs : At W N c ρ σ)
    (hd : DSs K ρ (.ifS q a a' :: b) o) (hb : DEv K ρ q (.bool false) → Right W N K M T c false a' ρ a2) {more : Cx → Option Code} {cp : Cx}
    (hR : ∀ {tt o1}, DEv K ρ q (.bool tt) → DSs K ρ (if tt then a else a') o1 → Rest c cp ρ (.ifS q a a') (if tt then a else a') o1 b)
    (hm : ∀ {l tt o1 ρ' ss}, more { cp with taken := l } = some ss → DEv K ρ q (.bool tt) → DSs K ρ (if tt then a else a') o1 → o1 = .next ρ' →
      Right W N K M T { cp with taken := l } last b (Verification.pop ρ ρ') ss) (h : written c (do
      let s ← test r go c q a a2
      let ss ← rest' cp more
      pure (s :: ss)) = some ss) :
    ∃ r, Gives (stmts · M σ ss) r ∧ Ok W T last c (sets (.ifS q a a' :: b)) (giving · (.ifS q a a' :: b)) ρ σ o r := by
  obtain ⟨b0, o1, hsel, hD, hj⟩ := sub_inv (s := .ifS q a a') trivial hd
  cases hsel with | ifS hv =>
  rename_i tt
  refine written_ok h hs fun ss s' h => ?_
  obtain ⟨z, s₁, h1, h⟩ := bind_eq.1 h
  obtain ⟨ss1, h2, h⟩ := rest_bind h
  obtain ⟨rfl, rfl⟩ := pure_eq.1 h
  obtain ⟨σ', r, st, h3, h4⟩ := test_ok (o := o1) hq hr hgo h1 (fun e => by subst e; exact fun σ hs => hb hv σ o1 hs (by simpa using hD)) hs (fun _ h => h) hv hD
  obtain ⟨r, h5, h6⟩ := sub_ok' (last := last) (more := ss1) (hs.more st.more) (.ifS hv) hj ⟨r, gives_one h3, h4⟩ (hR hv hD) fun ρ' e _ => (hm h2 hv hD e).wide fun y hy => st.taken y ((hR hv hD).taken ▸ hy)
  exact ⟨σ', r, st, h5, h6⟩

/-! ## All of them -/

theorem sts_ok (hM : World W K M) : ∀ n, GoOk W N K M T (sts n N T)
  | 0 => fun _ _ _ _ _ h => by simp [sts] at h
  | n + 1 => fun c last b ss ρ h => by
    have hgo : GoOk W N K M T (sts n N T) := sts_ok hM n
    have hr := ex_does hM n
    have hq := ex_quiet n
    intro σ o hs hd
    unfold sts at h; dsimp only at h
    split at h
    · cases h; exact right_nil σ o hs hd
    · split at h; cases h
      rename_i hx; exact const_ok hr hgo hx hs hd h
    · split at h; cases h
      rename_i hx; simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hx
      obtain ⟨⟨y, t⟩, hN, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨a', h1, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨more, h2, h⟩ := Option.bind_eq_some_iff.1 h
      cases h
      exact decl_ok hgo hx.1 hx.2 hN hs hd rfl h1 h2
    · cases h
    · exact set_ok hr hgo hs hd h
    · obtain ⟨w, he, rfl⟩ := ret_inv hd
      refine written_ok h hs fun ss s' h => ?_
      obtain ⟨z, s₁, h1, h⟩ := bind_eq.1 h
      obtain ⟨rfl, rfl⟩ := pure_eq.1 h
      obtain ⟨σ', v, st, hz, hv⟩ := hr c true T _ _ ρ σ _ hs.state (fun _ h => h) he z _ h1
      exact ⟨σ', _, st, gives_end (by intro _ e; cases e) (run_ret hz.now hv.held), .ret hv⟩
    · cases cont_inv hd
      have := After.refl (S := sets (.cont :: ‹_›)) (G := fun _ => false) hs nofun
      split at h
      · rename_i hl; cases h; exact ⟨_, gives_nil, .last hl this⟩
      · cases h; exact ⟨_, gives_end (r' := .cont σ) (by intro _ e; cases e) ((Gives.const rfl).succ fun _ => by rw [stmt]), .cont this⟩
    · obtain ⟨a', h1, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨more, h2, h⟩ := Option.bind_eq_some_iff.1 h
      cases h
      obtain ⟨b0, o1, hb, hD, hj⟩ := sub_inv (s := .block _) trivial hd
      cases hb with | block =>
      exact sequence_ok hs .block hj (hgo _ _ _ _ _ h1 _ _ hs hD) fun _ _ _ => hgo _ _ _ _ _ h2
    · rename_i q a b
      refine if_ok hq hr hgo hs hd (fun _ => right_nil) (cp := if TypeScript.leaves a then c else c.past (.ifS q a [])) (fun {tt o1} hv hD => ?_)
        (fun {l tt o1 ρ' ss} h hv hD e => ?_) h
      · split
        · rename_i hl
          refine ⟨fun ρ' e => ?_, ?_, ?_, rfl⟩
          · cases tt with
            | true => exact absurd e (no_next (by simpa using hD) hl)
            | false => exact ⟨rfl, rfl, rfl, rfl, fun _ h => h, fun _ _ h => .inl h, fun _ h => ⟨h, fun _ _ => nofun⟩, fun _ h => ⟨h, fun _ _ => nofun⟩⟩
          · exact ⟨fun _ _ h => h, fun _ _ _ _ h _ => h, fun x _ h => h.imp id fun h => (giving_tail h).elim (fun h => absurd h.2 (by simp [giving1, giving])) id⟩
          · exact ⟨fun _ _ h => h, fun _ _ _ _ h _ => h, fun x _ h => h⟩
        · exact .past (.ifS hv)
      split at h
      · rename_i hl
        simp only [hl, ite_true] at h ⊢
        cases tt with
        | true => exact absurd e (no_next (by simpa using hD) hl)
        | false =>
          have hD : DSs K ρ [] o1 := by simpa using hD
          subst e; cases hD
          have : Verification.pop ρ ρ = ρ := by simp [Verification.pop]
          rw [this]
          exact assuming_ok hq hr hgo h fun p hp => by simp at hp; subst hp; exact hv
      · rename_i hl
        simp only [hl, Bool.false_eq_true, ite_false] at h ⊢
        exact hgo _ _ _ _ _ h
    · rename_i q a a' b _
      obtain ⟨a2, h1, h⟩ := of_written h
      refine if_ok hq hr hgo hs hd (fun hv => assuming_ok hq hr hgo h1 fun p hp => by simp at hp; subst hp; exact hv) (fun hv _ => .past (.ifS hv)) (fun h _ _ _ => hgo _ _ _ _ _ h) h
    · exact written_ok h hs fun ss s' h => switch_ok hq hr hgo h hs (fun _ h => h) hd

end Leanto.Backend.Go.Tree
