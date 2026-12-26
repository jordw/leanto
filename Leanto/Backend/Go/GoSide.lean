import Leanto.Backend.Go.GoBody
import Leanto.Backend.Flow.BodyBranch
/-!
# Go's side of the general proof

`goSide`: Go's code with its values. What is known of values has the names that Go gives to those whose constructor is known.
-/
namespace Leanto.Backend.Go.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Tree
open Check.Read Model
open Flow.Body (Left After Then)
attribute [local instance] goLang

/-- What the proof of statements asks of Go, and Go's values. -/
def goSide (W : W) (M : Module) (cx : Cx) : Body.Side Val String where
  toLang := body (· ∈ W.reserved) (lits (by simp)) M
  Same := Same W
  cx := cx
  Of (c : Cx) := c.w = W
  of h := (congrArg Cx.w h).trans
  Keep l := ∀ y ∈ W.reserved, y ∈ l
  keep h k y hy := h y (k y hy)
  Named t _ σ _ w y := ∃ v, σ.lookup y = some v ∧ Same W t w v
  called y := [y]
  named h := fun ⟨v, a, b⟩ => ⟨v, (h _ (.head _)).trans a, b⟩

variable [JHost] {W : W} {K : Calls} {M : Module} {cx c c0 c' : Cx} {ρ : JEnv} {σ σ0 σ1 : Model.Env} {y n : String} {t : Ty} {d : Data} {e : JE} {w : J} {v : Val} {r : Rec}

omit [JHost] in
theorem side_data (hW : W.ok = true ∧ cx.w = W) (h : Body.State (goSide W M cx) c ρ σ) : c.data = (goSide W M cx).cx.data := funext fun t => (data_w h.w t).trans (data_w hW.2 t).symm
omit [JHost] in
theorem side_state (hW : W.ok = true ∧ cx.w = W) (h : Body.State (goSide W M cx) c ρ σ) : State W c ρ σ where
  w := h.w
  ok := hW.1
  free l x := (h.free l x).1
  reserved := h.keeps
  names y hy hr := by
    have := h.reserved y hr; have hs := isSome_names.2 hy
    rw [this] at hs; cases hs
  used x y t hx := ⟨h.used x y t hx, fun hr => by
    have := h.reserved y hr; have hs := h.bound x y t hx
    rw [this] at hs; cases hs⟩
  once := h.once
  only := h.only
  apart := h.apart
  vars := h.vars
  facts p t k ns m w v d a b := h.facts p t k ns m w v d a ((data_w hW.2 t).trans b)
  named p t k ns m w d a b := h.named p t k ns m w d a ((data_w hW.2 t).trans b)
  still p t k ns m := h.still p t k ns m ns (.head _)
  nots p t k m w v d a b := h.nots p t k m w v d a ((data_w hW.2 t).trans b)
omit [JHost] in
theorem side_kinds (hW : W.ok = true ∧ cx.w = W) (h : Body.State (goSide W M cx) c ρ σ) : Kinds (goSide W M cx).cx.data fun t w => ∃ v, (goSide W M cx).Same t w v :=
  side_data hW h ▸ (side_state hW h).kinds

/-- What `ex` writes, where it may need statements before it. -/
theorem before_good (hW : W.ok = true ∧ cx.w = W) (hr : Good W K M r) : Body.Good (goSide W M cx) K (before r) := by
  intro c t e x ρ σ hs h0 w he
  obtain ⟨⟨x, s⟩, h, rfl⟩ := Option.map_eq_some_iff.1 h0
  obtain ⟨σ', v, st, hx, hv⟩ := hr _ _ _ _ _ _ _ _ (side_state hW hs) (fun _ h => h) he _ _ h
  obtain ⟨new, e, run⟩ := st.runs
  obtain ⟨more, rfl, hn⟩ := st.more
  have g : Gives (stmts · M σ s.before) (.next (more ++ σ)) := by rw [show s.before = new ++ [] by simpa using e]; exact run.gives gives_nil
  have names : more.map (·.1) = news s.before := by
    have := gives_names g; rw [List.map_append] at this; exact List.append_cancel_right this
  refine ⟨fun y hy => ?_, more, v, g, hx.now, hv.held, hv⟩
  have := hn y (names ▸ hy)
  exact ⟨this, fun hr => this (hs.keeps y hr)⟩
/-- What it writes where nothing can go before it. -/
theorem bare_ok (hr : Good W K M r) (hq : ∀ c t e, Quiet (r c false t e)) {x} (h : bare r c t e = some x) (hs : State W c ρ σ) (he : DEv K ρ e w) : ∃ v, Evals M σ x v ∧ Same W t w v := by
  obtain ⟨⟨x, s⟩, h1, rfl⟩ := Option.map_eq_some_iff.1 h
  replace h := h1
  obtain ⟨σ', v, st, hx, hv⟩ := hr _ _ _ _ _ _ _ _ hs (fun _ h => h) he _ _ h
  obtain ⟨new, e, run⟩ := st.runs
  have := hq _ _ _ _ _ _ h; subst this
  obtain rfl : new = [] := by simpa using e
  cases run; exact ⟨v, hx.now, hv⟩

/-! ## More variables -/

section
omit [JHost]
variable {L : Body.Side Val String}
/-- `σ1` has more than `σ`, of names that aren't in use: what is so where `σ` is, is where `σ1` is. -/
theorem at_same (hA : Body.At L [] c0 ρ σ0 c ρ σ []) (h : Body.At L [] c ρ σ c' ρ σ1 []) : Body.At L [] c0 ρ σ0 c ρ σ1 [] :=
  hA.wider h.since.ext' (fun y hy => h.since.same' y hy nofun) h.since.clear []
/-- Some of its variables are gone. -/
theorem at_left (hg : Body.Ghost L c ρ σ []) (h : Body.At L [] c ρ σ c' ρ σ1 []) (hl : Left σ σ1 σ') (ns : List String) : Body.At L [] c ρ σ (Body.uses ns c) ρ σ' [] := by
  obtain ⟨E, e, hE⟩ := h.since.ext'
  obtain ⟨F, f1, f2, f3⟩ := hl E e
  refine (Body.At.start hg).wider ⟨F, f1, fun y hy => hE y (f2 y hy)⟩ (fun y hy => (f3 y fun h => hE y h hy).trans (h.since.same' y hy nofun)) (fun y hy => ?_) ns
  refine Decidable.byContradiction fun hn => ?_
  have h1 := isSome_names.1 (Option.isSome_iff_ne_none.2 hn)
  rw [f1] at h1
  have h0 := h.since.clear y hy
  have : (σ1.lookup y).isSome := isSome_names.2 (by show y ∈ Body.Names σ1; rw [e]; exact (List.mem_append.1 h1).elim (fun h => List.mem_append_left _ (f2 y h)) (List.mem_append_right _))
  rw [h0] at this; cases this
end
omit [JHost] in
theorem at_one (hA : Body.At (goSide W M cx) [] c0 ρ σ0 c ρ σ []) (hy : y ∉ c.taken) (ns : List String) : Body.At (goSide W M cx) [] c0 ρ σ0 (Body.uses ns c) ρ ((y, v) :: σ) [] :=
  hA.grow (new := [(y, v)]) (by intro z hz; obtain rfl := List.mem_singleton.1 hz; exact ⟨hy, fun hr => hy (hA.state.keeps _ hr)⟩) ns
/-- `y` holds the value at `e`, whose constructor is `n`. -/
theorem at_fact (hW : W.ok = true ∧ cx.w = W) (hA : Body.At (goSide W M cx) [] c0 ρ σ0 c ρ σ []) (hy : y ∉ c.taken) (he : DEv K ρ e w) {p} (hp : key e = some p) (hv : Same W t w v) (hd : W.data t = some d) (hi : Is d n w) :
    Body.At (goSide W M cx) [] c0 ρ σ0 { c with facts := (p, t, n, some y) :: c.facts, taken := y :: c.taken } ρ ((y, v) :: σ) [] := by
  have h := at_one (v := v) hA hy [y]
  have hl := (key_look he hp).2
  have hs := h.state
  refine { h with ghost := ⟨{ hs with w := hA.state.w, facts := ?_, named := ?_, still := ?_ }, nofun⟩, under := ⟨h.under.vars, h.under.taken, h.under.unset, h.under.fresh⟩ }
  · intro p' t' k ns m w' v' d' a b s
    rcases List.mem_cons.1 m with e | m
    · cases e; rw [hl] at a; cases a
      rw [show (goSide W M cx).cx.data t = W.data t from data_w hW.2 t, hd] at b; cases b; exact hi
    · exact hs.facts p' t' k ns m w' v' d' a b s
  · intro p' t' k ns m w' d' a b
    rcases List.mem_cons.1 m with e | m
    · cases e; rw [hl] at a; cases a; exact ⟨v, look_cons_eq, hv⟩
    · exact hs.named p' t' k ns m w' d' a b
  · intro p' t' k ns m z hz
    rcases List.mem_cons.1 m with e | m
    · cases e; obtain rfl := List.mem_singleton.1 hz
      exact ⟨.head _, fun x t' hx => hy (hA.state.used x _ t' hx)⟩
    · exact hs.still p' t' k ns m z hz

end Leanto.Backend.Go.Tree
