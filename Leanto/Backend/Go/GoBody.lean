import Leanto.Backend.Go.GoRun
import Leanto.Backend.Flow.Body
/-!
# How Go puts code together, as the general proof of statements has it

`body`: Go's code (GoStmts.lean) does what Flow/Body.lean asks. A variable that nothing uses isn't written, so where a block ends Go has
fewer variables than the proof tells of: `Near`.
-/
namespace Leanto.Backend.Go.Tree
open Leanto.Core
open Check.Read Model
open Leanto.Backend.Tree
open Flow.Body (Left After Then)

variable {M : Module} {σ σ' σ1 σ2 τ : Model.Env} {y : String} {v : Val} {r : Ctl} {ss a b : List S}

/-! ## The names that statements declare -/

theorem news_cons {s : S} : news (s :: ss) = news ss ++ news [s] := by
  unfold news; rw [List.filterMap_cons, List.filterMap_cons]; split <;> simp
theorem news_app : news (a ++ b) = news b ++ news a := by unfold news; rw [List.filterMap_append, List.reverse_append]
theorem pop_names {A : List String} (h : σ1.map (·.1) = A ++ σ.map (·.1)) : (Model.pop σ σ1).map (·.1) = σ.map (·.1) := by
  have hl := congrArg List.length h
  simp only [List.length_append, List.length_map] at hl
  rw [Model.pop, List.map_drop, h, show σ1.length - σ.length = A.length by omega, List.drop_left]
theorem pop_look {A : List String} (h : σ1.map (·.1) = A ++ σ.map (·.1)) {z} (hz : z ∉ A) : (Model.pop σ σ1).lookup z = σ1.lookup z := by
  obtain ⟨new, old, rfl, h1, h2⟩ := List.map_eq_append_iff.1 h
  have hl : old.length = σ.length := by simpa using congrArg List.length h2
  rw [show Model.pop σ (new ++ old) = old by simp [Model.pop, hl], look_app (by rw [h1]; exact hz)]
theorem run_names : ∀ n, (∀ {σ σ' : Model.Env} {s}, stmt n M σ s = some (.next σ') → σ'.map (·.1) = news [s] ++ σ.map (·.1)) ∧
    ∀ {σ σ' : Model.Env} {ss}, stmts n M σ ss = some (.next σ') → σ'.map (·.1) = news ss ++ σ.map (·.1)
  | 0 => ⟨fun h => by simp [stmt] at h, fun h => by simp [stmts] at h⟩
  | n + 1 => by
    obtain ⟨i1, i2⟩ := run_names n
    have inner : ∀ {σ σ' σ0 : Model.Env} {ss}, (∃ p, σ0 = p ++ σ) → (stmts n M σ0 ss).map (Ctl.leave σ) = some (.next σ') → σ'.map (·.1) = σ.map (·.1) := by
      intro σ σ' σ0 ss ⟨p, e⟩ h
      obtain ⟨r, h1, h2⟩ := Option.map_eq_some_iff.1 h
      cases r with
      | next σ1 =>
        cases h2; refine pop_names (A := news ss ++ p.map (·.1)) ?_
        rw [i2 h1, e, List.map_append, List.append_assoc]
      | ret | cont => cases h2
    refine ⟨fun {σ σ' s} h => ?_, fun {σ σ' ss} h => ?_⟩
    · rw [stmt.eq_def] at h; dsimp only at h
      cases s with
      | decl x t e =>
        cases e with
        | none => cases h; rfl
        | some e =>
          dsimp only at h; split at h
          · rename_i hm; cases h
            have : x = "_" := by unfold mentions at hm; split at hm <;> simp_all
            subst this; rfl
          · obtain ⟨v, _, h⟩ := Option.map_eq_some_iff.1 h
            by_cases hx : x = "_"
            · subst hx; cases h; rfl
            · simp only [hx, ite_false] at h; cases h; simp [news, hx]
      | set x e =>
        obtain ⟨v, _, h⟩ := Option.bind_eq_some_iff.1 h
        split at h <;> cases h; exact set_names
      | setF x f e =>
        dsimp only at h
        obtain ⟨v, _, h⟩ := Option.bind_eq_some_iff.1 h
        split at h
        · split at h <;> cases h; exact set_names
        · cases h
      | ret e => obtain ⟨v, _, h⟩ := Option.map_eq_some_iff.1 h; cases h
      | cont => cases h
      | block b => exact inner ⟨[], rfl⟩ h
      | ifS q a b =>
        have plain : ((eval n M σ q).bind fun v => match v with
            | .bool true => (stmts n M σ a).map (Ctl.leave σ) | .bool false => (stmts n M σ b).map (Ctl.leave σ) | _ => none) = some (.next σ') → σ'.map (·.1) = σ.map (·.1) := by
          intro h; obtain ⟨v, _, h⟩ := Option.bind_eq_some_iff.1 h
          split at h; · exact inner ⟨[], rfl⟩ h
          · exact inner ⟨[], rfl⟩ h
          · cases h
        cases q with
        | isA e ts z =>
          cases z with
          | none => exact plain h
          | some z =>
            obtain ⟨v, _, h⟩ := Option.bind_eq_some_iff.1 h
            obtain ⟨is, _, h⟩ := Option.bind_eq_some_iff.1 h
            split at h
            · exact inner ⟨[_], rfl⟩ h
            · exact inner ⟨[_], rfl⟩ h
        | _ => exact plain h
      | switch e cs d =>
        obtain ⟨v, _, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨b, _, h⟩ := Option.bind_eq_some_iff.1 h
        exact inner ⟨[], rfl⟩ h
      | loop b => obtain ⟨v, _, h⟩ := Option.map_eq_some_iff.1 h; cases h
      | run e => cases h
    · cases ss with
      | nil => simp only [stmts] at h; cases h; rfl
      | cons s ss =>
        simp only [stmts] at h
        cases hs : stmt n M σ s with
        | none => rw [hs] at h; cases h
        | some r =>
          rw [hs] at h
          cases r with
          | next σ1 => rw [i2 h, i1 hs, news_cons (s := s) (ss := ss), List.append_assoc]
          | ret | cont => cases h
theorem gives_names (h : Gives (stmts · M σ ss) (.next σ')) : σ'.map (·.1) = news ss ++ σ.map (·.1) := by
  obtain ⟨n, h⟩ := h; exact (run_names n).2 (h n (Nat.le_refl _))

/-! ## What the proof tells of, and what Go has -/

/-- Go ended so, where the proof tells of the other. -/
inductive Near (σ : Model.Env) : Ctl → Flow.Body.Ctl Val → Prop where
  | ret {v : Val} : Near σ (.ret v) (.ret v)
  | next {σ1 σ2 : Model.Env} : (∃ E, σ2.map (·.1) = E ++ σ.map (·.1)) → Left σ σ2 σ1 → Near σ (.next σ1) (.val .unset σ2)
  | cont {σ1 σ2 : Model.Env} : (∃ E, σ2.map (·.1) = E ++ σ.map (·.1)) → Left σ σ2 σ1 → Near σ (.cont σ1) (.cont σ2)
variable {r' : Flow.Body.Ctl Val}

theorem left_ext (h : ∃ E, τ.map (·.1) = E ++ σ.map (·.1)) (h1 : ∃ E, σ2.map (·.1) = E ++ τ.map (·.1)) (hl : Left τ σ2 σ1) :
    (∃ E, σ2.map (·.1) = E ++ σ.map (·.1)) ∧ Left σ σ2 σ1 := by
  obtain ⟨A, e⟩ := h; obtain ⟨B, e1⟩ := h1
  have e2 : σ2.map (·.1) = (B ++ A) ++ σ.map (·.1) := by rw [e1, e, List.append_assoc]
  refine ⟨⟨_, e2⟩, fun E h => ?_⟩
  obtain rfl : B ++ A = E := List.append_cancel_right (e2.symm.trans h)
  obtain ⟨F, f1, f2, f3⟩ := hl B e1
  exact ⟨F ++ A, by rw [f1, e, List.append_assoc], fun z hz => (List.mem_append.1 hz).elim (fun h => List.mem_append_left _ (f2 z h)) (List.mem_append_right _),
    fun z hz => f3 z fun h => hz (List.mem_append_left _ h)⟩
theorem Near.ext (h : ∃ E, τ.map (·.1) = E ++ σ.map (·.1)) (hn : Near τ r r') : Near σ r r' := by
  cases hn with
  | ret => exact .ret
  | next a b => obtain ⟨a, b⟩ := left_ext h a b; exact .next a b
  | cont a b => obtain ⟨a, b⟩ := left_ext h a b; exact .cont a b
theorem left_pop (hl : Left σ σ2 σ1) : Left σ σ2 (Model.pop σ σ1) := fun E e => by
  obtain ⟨F, f1, f2, f3⟩ := hl E e
  exact ⟨[], pop_names f1, nofun, fun z hz => (pop_look f1 fun h => hz (f2 z h)).trans (f3 z hz)⟩
/-- A block ends. -/
theorem Near.leave (h : Near σ r r') : Near σ (Ctl.leave σ r) r' := by
  cases h with
  | ret => exact .ret
  | next a b => exact .next a (left_pop b)
  | cont a b => exact .cont a (left_pop b)

/-- `ss` ends, with what `Q` says. -/
def BRuns (M : Module) (σ : Model.Env) (ss : List S) (Q : Flow.Body.Ctl Val → Prop) : Prop := ∃ r r', Gives (stmts · M σ ss) r ∧ Near σ r r' ∧ Q r'
variable {Q : Flow.Body.Ctl Val → Prop}
theorem BRuns.mono {Q'} (h : BRuns M σ ss Q) (hq : ∀ r, Q r → Q' r) : BRuns M σ ss Q' := h.imp fun _ h => h.imp fun _ h => ⟨h.1, h.2.1, hq _ h.2.2⟩
/-- One statement whose variables end with it. -/
theorem BRuns.inside {s : S} (hE : ∃ E, τ.map (·.1) = E ++ σ.map (·.1)) (h : ∀ r, Gives (stmts · M τ ss) r → Gives (stmt · M σ s) (Ctl.leave σ r)) (hr : BRuns M τ ss Q) : BRuns M σ [s] Q := by
  obtain ⟨r, r', a, b, d⟩ := hr; exact ⟨_, r', gives_one (h r a), (b.ext hE).leave, d⟩
theorem BRuns.block (h : BRuns M σ ss Q) : BRuns M σ [.block ss] Q := h.inside ⟨[], rfl⟩ fun _ => run_block
/-- After statements that come to their end. -/
theorem BRuns.after (h : Gives (stmts · M σ a) (.next τ)) (hr : BRuns M τ b Q) : BRuns M σ (a ++ b) Q := by
  obtain ⟨r, r', g, n, q⟩ := hr; exact ⟨r, r', gives_app h g, n.ext ⟨_, gives_names h⟩, q⟩
/-- What doesn't use a new name does the same without it. -/
theorem BRuns.unused (hu : usesS y ss = false) (hp : putsS y ss = false) (h : BRuns M ((y, v) :: σ) ss Q) : BRuns M σ ss Q := by
  obtain ⟨r, r', ⟨n, h⟩, hn, q⟩ := h
  have e := h n (Nat.le_refl _)
  have := (without (y := y) (m := σ.length) (M := M) n).sts (.here (v := v) rfl) hu hp
  dsimp only at e; rw [e] at this
  generalize e' : stmts n M σ ss = b at this
  have up' : ∀ r1, b = some r1 → Gives (stmts · M σ ss) r1 := fun r1 e1 => once_gives (fun n => (up n).sts _ _) (e'.trans e1)
  have key : ∀ {σ1 σ2 σ3 : Model.Env}, Skip y σ.length σ1 σ3 → (∃ E, σ2.map (·.1) = E ++ ((y, v) :: σ).map (·.1)) → Left ((y, v) :: σ) σ2 σ1 → (∃ E, σ2.map (·.1) = E ++ σ.map (·.1)) ∧ Left σ σ2 σ3 := by
    intro σ1 σ2 σ3 hk ⟨B, e⟩ hl
    have e2 : σ2.map (·.1) = (B ++ [y]) ++ σ.map (·.1) := by rw [e]; simp
    refine ⟨⟨_, e2⟩, fun E h => ?_⟩
    obtain rfl : B ++ [y] = E := List.append_cancel_right (e2.symm.trans h)
    obtain ⟨F, f1, f2, f3⟩ := hl B e
    obtain ⟨A, C, a1, a2, a3⟩ := Skip.names hk
    obtain ⟨h1, h2⟩ : A ++ [y] = F ++ [y] ∧ C = σ.map (·.1) := List.append_inj' (by rw [List.append_assoc, List.append_assoc]; exact a1.symm.trans f1) (by simp [a3])
    obtain rfl : A = F := List.append_cancel_right h1
    exact ⟨A, by rw [a2, h2], fun z hz => List.mem_append_left _ (f2 z hz), fun z hz => by
      rw [← hk.lookup fun e => hz (by simp [e])]; exact f3 z fun h => hz (List.mem_append_left _ h)⟩
  cases hn with
  | ret => cases this; exact ⟨_, _, up' _ rfl, .ret, q⟩
  | next a1 a2 => cases this with | next hk => have := key hk a1 a2; exact ⟨_, _, up' _ rfl, .next this.1 this.2, q⟩
  | cont a1 a2 => cases this with | cont hk => have := key hk a1 a2; exact ⟨_, _, up' _ rfl, .cont this.1 this.2, q⟩

/-! ## Mentions -/

theorem run_blanked (h : (σ.lookup y).isSome) (g : Gives (stmts · M σ ss) r) : Gives (stmts · M σ (blank y :: ss)) r := stmts_cons (run_mention h) g
theorem isSome_names {σ : Model.Env} : (σ.lookup y).isSome ↔ y ∈ σ.map (·.1) := by
  rw [Option.isSome_iff_ne_none, ne_eq, List.lookup_eq_none_iff]
  constructor
  · intro h; exact Decidable.byContradiction fun hn => h fun p hp => bne_iff_ne.2 fun e => hn (e ▸ List.mem_map_of_mem hp)
  · intro h hn; obtain ⟨p, hp, e⟩ := List.mem_map.1 h; exact bne_iff_ne.1 (hn p hp) e.symm
theorem run_mentioned : ∀ {ss : List S} {σ : Model.Env}, (σ.lookup y).isSome → ∀ {n}, stmts n M σ ss = some r → Gives (stmts · M σ (mention y ss)) r
  | [], σ, h, n, g => by
    have : r = .next σ := by cases n <;> simp [stmts] at g; exact g.symm
    subst this; exact run_blanked h gives_nil
  | s :: ss, σ, h, n, g => by
    cases n with
    | zero => simp [stmts] at g
    | succ n =>
      have whole := once_gives (f := (stmts · M σ (s :: ss))) (fun n => (up n).sts _ _) g
      simp only [stmts] at g
      cases hs : stmt n M σ s with
      | none => rw [hs] at g; cases g
      | some r0 =>
        have hs' := once_gives (f := (stmt · M σ s)) (fun n => (up n).st _ _) hs
        rw [hs] at g
        have still : ∀ {r1 : Ctl}, (∀ σ1, r1 ≠ .next σ1) → Gives (stmt · M σ s) r1 → Gives (stmts · M σ (mention y (s :: ss))) r1 := fun hr h1 => by
          unfold mention; split; exact gives_end hr h1; exact gives_end hr h1
        cases r0 with
        | ret => cases g; exact still nofun hs'
        | cont => cases g; exact still nofun hs'
        | next σ1 =>
          have h1 : (σ1.lookup y).isSome := isSome_names.2 (by rw [(run_names n).1 hs]; exact List.mem_append_right _ (isSome_names.1 h))
          unfold mention; split
          · split
            · exact whole
            · exact stmts_cons hs' (run_blanked h1 (once_gives (fun n => (up n).sts _ _) g))
          · exact stmts_cons hs' (run_mentioned h1 g)
theorem BRuns.mention (h : (σ.lookup y).isSome) (g : BRuns M σ ss Q) : BRuns M σ (mention y ss) Q := by
  obtain ⟨r, r', ⟨n, g⟩, a, b⟩ := g; exact ⟨r, r', run_mentioned h (g n (Nat.le_refl _)), a, b⟩
theorem BRuns.cons {s : S} (h : Gives (stmt · M σ s) (.next τ)) (hr : BRuns M τ b Q) : BRuns M σ (s :: b) Q := .after (a := [s]) (gives_one h) hr
theorem set_eq : ∀ {σ : Model.Env}, Flow.Body.set σ y v = Model.set σ y v
  | [] => rfl
  | (z, w) :: σ => by unfold Flow.Body.set Model.set; rw [set_eq]
theorem set_back : ∀ {σ : Model.Env}, σ.lookup y = some v → Model.set σ y v = σ
  | [], h => by cases h
  | (z, w) :: σ, h => by
    unfold Model.set; split
    · rename_i e; subst e; rw [look_cons_eq] at h; cases h; rfl
    · rename_i e; rw [look_cons_ne (Ne.symm e)] at h; rw [set_back h]
/-- `b`, wherever `a` comes to its end. -/
theorem BRuns.then {P Q : Flow.Body.Ctl Val → Prop} (h : BRuns M τ a P) (hn : ∀ σ1 σ2, (∃ E, σ2.map (·.1) = E ++ τ.map (·.1)) → Left τ σ2 σ1 → P (.val .unset σ2) → BRuns M σ1 b Q)
    (hr : ∀ v, P (.ret v) → Q (.ret v)) (hc : ∀ σ1 σ2, (∃ E, σ2.map (·.1) = E ++ τ.map (·.1)) → Left τ σ2 σ1 → P (.cont σ2) → Q (.cont σ1)) : BRuns M τ (a ++ b) Q := by
  obtain ⟨r, r', g, n, q⟩ := h
  cases n with
  | ret => exact ⟨_, _, gives_stop (by intro _ e; cases e) g, .ret, hr _ q⟩
  | cont e l => exact ⟨_, _, gives_stop (by intro _ e; cases e) g, .cont ⟨_, (l _ e.choose_spec).choose_spec.1⟩ .refl, hc _ _ e l q⟩
  | next e l => exact .after g (hn _ _ e l q)
theorem BRuns.nil (h : Q (.val .unset σ)) : BRuns M σ [] Q := ⟨_, _, gives_nil, .next ⟨[], rfl⟩ .refl, h⟩
/-- (`σ`: where the block began that `τ` is in.) -/
theorem app_ok (hE : ∃ E, τ.map (·.1) = E ++ σ.map (·.1)) (h : BRuns M τ a (After σ (Then (b = []) .unset (BRuns M · b Q) Q))) : BRuns M τ (a ++ b) Q :=
  h.then (fun σ1 σ2 e l q => by
    rcases q _ (left_ext hE e l).2 with ⟨rfl, q1⟩ | ⟨_, q1⟩
    · exact .nil q1
    · exact q1) (fun _ q => q) fun _ _ e l q => q _ (left_ext hE e l).2
theorem sequence_ok (hE : ∃ E, τ.map (·.1) = E ++ σ.map (·.1)) (h : BRuns M τ a (After σ (Then (b = []) .unset (BRuns M · b Q) Q))) : BRuns M τ (sequence a b) Q := by
  unfold sequence; split
  · exact app_ok hE h.block
  · exact app_ok hE h

/-- **Go's code does what the general proof of statements asks.** `R`: the names that mean something else. -/
def body (R : String → Prop) (h_ : R "_") (M : Module) : Flow.Body.Lang Val where
  toCode := code
  R := R
  unit := .unset
  hole := .unset
  Ev σ x P := ∃ new v, Gives (stmts · M σ x.1) (.next (new ++ σ)) ∧ Evals M (new ++ σ) x.2 v ∧ held v = some v ∧ P v
  Runs := BRuns M
  Normal _ := True
  Free D _ := D = []
  FreeX D _ := D = []
  normal_empty := trivial
  normal_letE _ := trivial
  normal_letN _ := trivial
  normal_assign _ := trivial
  normal_seq _ _ := trivial
  normal_ret := trivial
  normal_cont := trivial
  normal_value := trivial
  normal_letB _ _ := trivial
  free_letE h := ⟨h, h⟩
  free_letN h := h
  free_assign h := ⟨h, h⟩
  free_ret h := h
  free_value h := h
  free_seq h := ⟨h, h⟩
  free_letB h := ⟨h, h⟩
  there {γ σ x P} h := by obtain rfl := List.map_eq_nil_iff.1 h; exact id
  run_mono h g := g.mono h
  run_empty := .nil
  run_letE := by
    rintro σ t y x P b Q - hy ⟨new, v, h1, h2, h3, h4⟩ hb
    have hy' : y ≠ "_" := fun e => hy (e ▸ h_)
    have hn : new.map (·.1) = news x.1 := by
      have := gives_names h1; rw [List.map_append] at this; exact List.append_cancel_right this
    have hb := hb v new h4 hn
    refine .after h1 ?_
    unfold first; split
    · exact .cons (run_decl h2 h3 hy') hb
    · rename_i hu; split
      · exact .cons (run_decl h2 h3 hy') (.cons (run_mention (by rw [look_cons_eq]; rfl)) hb)
      · rename_i hp; exact .cons (run_blank h2 h3) (hb.unused (by simpa using hu) (by simpa using hp))
  run_letN _ _ h := .cons run_empty (h.mention (by rw [look_cons_eq]; rfl))
  run_assign := by
    rintro σ y x P b Q - _ ⟨new, v, h1, h2, h3, h4⟩ hs hb
    have hn : new.map (·.1) = news x.1 := by
      have := gives_names h1; rw [List.map_append] at this; exact List.append_cancel_right this
    have hb := hb v new h4 hn
    have hs : ((new ++ σ).lookup y).isSome := isSome_names.2 (by rw [List.map_append]; exact List.mem_append_right _ (isSome_names.1 hs))
    rw [set_eq] at hb
    refine .after h1 ?_
    split
    · rename_i e
      rw [Leanto.Backend.Check.Read.sameX_eq e] at h2
      rw [set_back (id_value h2 hs)] at hb; exact hb
    · exact .cons (run_set h2 h3 hs) hb
  run_ret := by
    rintro σ x P Q ⟨new, v, h1, h2, h3, h4⟩ h
    exact .after h1 ⟨_, _, gives_end (by intro _ e; cases e) (run_ret h2 h3), .ret, h v h4⟩
  run_cont h := ⟨_, _, gives_end (by intro _ e; cases e) ((Gives.const rfl).succ fun _ => by rw [stmt]), .cont ⟨[], rfl⟩ .refl, h⟩
  run_seq _ h := sequence_ok ⟨[], rfl⟩ h
  run_value h := by cases h
  run_letB h := by cases h

end Leanto.Backend.Go.Tree
