import Leanto.Backend.Dyn.ExprProof
import Leanto.Backend.Dyn.Stmts
import Leanto.Backend.Branch
/-!
# Variables while statements run

`At`: what is so where statements are. `After`: what statements have changed when they end. The variables of the proved tree end with
their blocks, and those of the code don't; so no two variables of a function have one name.
-/
namespace Leanto.Backend.Dyn.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Check.Read hiding Lang
open Leanto.Backend.Tree Leanto.Backend.Dyn

variable {W : W} {R : String → Prop} {N : Names} {K : Calls} {M : Module} {c c' c1 : Cx} {ρ ρ' ρ1 : JEnv} {σ σ' : Env} {T t : Ty} {w : J} {v : Val} {x y : String}
  {S S1 : List String} {G G1 : String → Bool} {last : Bool}

/-- What is so of the names of a function's variables. -/
structure Fit (R : String → Prop) (N : Names) : Prop where
  apart : ∀ x x' y t t', N.lookup x = some (y, t) → N.lookup x' = some (y, t') → x = x'
  clear : ∀ x y t, N.lookup x = some (y, t) → ¬ R y

section
variable [Verification.Lang] [JHost] [Hold]
structure At (W : Dyn.W) (R : String → Prop) (N : Names) (c : Cx) (ρ : JEnv) (σ : Env) : Prop where
  state : State W R c ρ σ
  names : ∀ x y t, c.vars.lookup x = some (y, t) → ∃ t', N.lookup x = some (y, t')
  once : (ρ.map (·.1)).Nodup
  only : ∀ x ∈ ρ.map (·.1), (c.vars.lookup x).isSome

omit [Verification.Lang] [JHost] [Hold] in
theorem knows_over {P : Ty → J → Prop} (h : Knows P c ρ) (hd : ∀ t, c'.data t = c.data t) (S : String → Prop)
    (hf : ∀ f ∈ c'.facts, f ∈ c.facts ∧ ∀ z, f.1.getLast? = some z → ¬ S z) (hn : ∀ f ∈ c'.nots, f ∈ c.nots ∧ ∀ z, f.1.getLast? = some z → ¬ S z)
    (hl : ∀ z, ¬ S z → ρ'.lookup z = ρ.lookup z) : Knows P c' ρ' where
  facts := fun p t k ns hm w d a b e => by
    obtain ⟨h1, h2⟩ := hf _ hm
    rw [look_roots hl h2] at a; rw [hd] at b; exact h.facts p t k ns h1 w d a b e
  nots := fun p t k hm w d a b e => by
    obtain ⟨h1, h2⟩ := hn _ hm
    rw [look_roots hl h2] at a; rw [hd] at b; exact h.nots p t k h1 w d a b e

omit [Lang] [JHost] in
/-- `x` gets a value, in both. -/
theorem At.put (hs : At W R N c ρ σ) (hF : Fit R N) (hN : ∃ t', N.lookup x = some (y, t')) (hl : ∀ z, z ≠ x → ρ'.lookup z = ρ.lookup z)
    (h1 : (ρ'.map (·.1)).Nodup) (h2 : ∀ z ∈ ρ'.map (·.1), z = x ∨ z ∈ ρ.map (·.1)) (hw : c'.w = c.w) (hf : c'.facts = (c.forget x).facts) (hn : c'.nots = (c.forget x).nots)
    (hv : ∀ z, z ≠ x → c'.vars.lookup z = c.vars.lookup z) (hx : c'.vars.lookup x = some (y, t)) (hu : ∀ z, z ≠ x → c'.unset.contains z = false → c.unset.contains z = false)
    (hval : c'.unset.contains x = false → ∀ w, ρ'.lookup x = some w → Same W t w v) : At W R N c' ρ' ((y, v) :: σ) := by
  have hst := hs.state
  obtain ⟨tx, hN⟩ := hN
  have ne : ∀ {z y' t'}, z ≠ x → c.vars.lookup z = some (y', t') → y' ≠ y := by
    rintro z y' t' hz h rfl
    obtain ⟨_, h⟩ := hs.names _ _ _ h; exact hz (hF.apart _ _ _ _ _ h hN)
  refine ⟨⟨hw.trans hst.w, hst.ok, ?_, ?_, ?_⟩, ?_, h1, ?_⟩
  · intro z hz; rw [look_cons_ne (by rintro rfl; exact hF.clear _ _ _ hN hz)]; exact hst.clear z hz
  · intro z y' t' w a b d
    by_cases hz : z = x
    · subst hz; rw [hx] at a; cases a; exact ⟨v, look_cons_eq, hval b w d⟩
    · rw [hv z hz] at a; rw [hl z hz] at d
      obtain ⟨u, h1, h2⟩ := hst.vars z y' t' w a (hu z hz b) d
      exact ⟨u, by rw [look_cons_ne (ne hz a)]; exact h1, h2⟩
  · refine knows_over hst.knows (fun t => (data_w hw t).trans (data_w (c := c) rfl t).symm) (· = x) (fun f h => ?_) (fun f h => ?_) hl
    · rw [hf] at h; obtain ⟨a, b⟩ := List.mem_filter.1 h
      exact ⟨a, fun z hz e => by simp [hz, e] at b⟩
    · rw [hn] at h; obtain ⟨a, b⟩ := List.mem_filter.1 h
      exact ⟨a, fun z hz e => by simp [hz, e] at b⟩
  · intro z y' t' a
    by_cases hz : z = x
    · subst hz; rw [hx] at a; cases a; exact ⟨_, hN⟩
    · rw [hv z hz] at a; exact hs.names _ _ _ a
  · intro z hz
    by_cases e : z = x
    · subst e; rw [hx]; rfl
    · rw [hv z e]; exact hs.only z ((h2 z hz).resolve_left e)
omit [Lang] [JHost] in
/-- A variable that has no value yet needn't be written. -/
theorem At.none (h : At W R N c' ρ' ((y, v) :: σ)) (hc : ∀ z, R z → σ.lookup z = Option.none) (hF : Fit R N) (hy : N.lookup x = some (y, t)) (hu : c'.unset.contains x = true) : At W R N c' ρ' σ := by
  have hst := h.state
  refine ⟨⟨hst.w, hst.ok, hc, fun z y' t' w a b d => ?_, hst.knows⟩, h.names, h.once, h.only⟩
  obtain ⟨u, h1, h2⟩ := hst.vars z y' t' w a b d
  refine ⟨u, ?_, h2⟩
  rwa [look_cons_ne] at h1
  rintro rfl
  obtain ⟨_, hz⟩ := h.names _ _ _ a
  rw [hF.apart _ _ _ _ _ hz hy, hu] at b; cases b
theorem At.learn (hs : At W R N c ρ σ) {e : JE} {b} (h : DEv K ρ e (.bool b)) : At W R N (c.learn b e) ρ σ := by
  obtain ⟨a, _, _⟩ := learn_rest (e := e) (c := c) (b := b)
  exact ⟨learn_ok hs.state h, by rw [a]; exact hs.names, hs.once, by rw [a]; exact hs.only⟩

/-! ## What has changed -/

/-- From `ρ`, where `c` was known, to `ρ'` and `σ'`: no variable but those of `S` has a new value, and those of `G` have one. -/
structure After (W : Dyn.W) (R : String → Prop) (c : Cx) (S : List String) (G : String → Bool) (ρ ρ' : JEnv) (σ' : Env) : Prop where
  ext : ∃ E, ρ'.map (·.1) = E ++ ρ.map (·.1)
  once : (ρ'.map (·.1)).Nodup
  same : ∀ x ∈ ρ.map (·.1), x ∉ S → ρ'.lookup x = ρ.lookup x
  clear : ∀ y, R y → σ'.lookup y = none
  vals : ∀ x y t w, x ∈ ρ.map (·.1) → c.vars.lookup x = some (y, t) → (c.unset.contains x = false ∨ G x = true) → ρ'.lookup x = some w → ∃ v, σ'.lookup y = some v ∧ Same W t w v

omit [Verification.Lang] [JHost] in
/-- The variables of a block end with it. -/
theorem After.pop (h : After W R c S G ρ ρ' σ') : After W R c S G ρ (Verification.pop ρ ρ') σ' := by
  obtain ⟨p1, p2, p3⟩ := jpop h.ext h.once
  exact ⟨⟨[], by rw [p1]; rfl⟩, p2, fun x hx hS => by rw [p3 x hx]; exact h.same x hx hS, h.clear, fun x y t w hx a b d => h.vals x y t w hx a b (by rw [← p3 x hx]; exact d)⟩
omit [Verification.Lang] [JHost] in
/-- What came before is counted too: it went from `ρ` to `ρ1`. -/
theorem After.back (h : After W R c1 S1 G1 ρ1 ρ' σ') (he : ∃ E, ρ1.map (·.1) = E ++ ρ.map (·.1)) (hl : ∀ x ∈ ρ.map (·.1), x ∉ S → ρ1.lookup x = ρ.lookup x)
    (hS : ∀ x ∈ ρ.map (·.1), x ∈ S1 → x ∈ S) (hv : ∀ x p, x ∈ ρ.map (·.1) → c.vars.lookup x = some p → c1.vars.lookup x = some p)
    (hu : ∀ x ∈ ρ.map (·.1), c.unset.contains x = false ∨ G x = true → c1.unset.contains x = false ∨ G1 x = true) : After W R c S G ρ ρ' σ' := by
  obtain ⟨E, e⟩ := he; obtain ⟨F, f⟩ := h.ext
  have mem : ∀ x ∈ ρ.map (·.1), x ∈ ρ1.map (·.1) := fun x hx => by rw [e]; exact List.mem_append_right _ hx
  exact ⟨⟨F ++ E, by rw [f, e, List.append_assoc]⟩, h.once, fun x hx hs => by rw [h.same x (mem x hx) fun a => hs (hS x hx a), hl x hx hs], h.clear,
    fun x y t w hx a b d => h.vals x y t w (mem x hx) (hv x _ hx a) (hu x hx b) d⟩

/-- How statements end in both; at the end of a loop's body, no `continue` is written. -/
inductive Ok (W : Dyn.W) (R : String → Prop) (T : Ty) (last : Bool) (c : Cx) (S : List String) (G : String → Bool) (ρ : JEnv) : Out → Ctl → Prop where
  | ret {w : J} {v : Val} : Same W T w v → Ok W R T last c S G ρ (.ret w) (.ret v)
  | next {ρ' : JEnv} {σ' : Env} : After W R c S G ρ ρ' σ' → Ok W R T last c S G ρ (.next ρ') (.next σ')
  | cont {ρ' : JEnv} {σ' : Env} : After W R c S (fun _ => false) ρ ρ' σ' → Ok W R T last c S G ρ (.cont ρ') (.cont σ')
  | last {ρ' : JEnv} {σ' : Env} : last = true → After W R c S (fun _ => false) ρ ρ' σ' → Ok W R T last c S G ρ (.cont ρ') (.next σ')
omit [Verification.Lang] [JHost] in
theorem Ok.back {o r} (h : Ok W R T last c1 S1 G1 ρ1 o r) (he : ∃ E, ρ1.map (·.1) = E ++ ρ.map (·.1)) (hl : ∀ x ∈ ρ.map (·.1), x ∉ S → ρ1.lookup x = ρ.lookup x)
    (hS : ∀ x ∈ ρ.map (·.1), x ∈ S1 → x ∈ S) (hv : ∀ x p, x ∈ ρ.map (·.1) → c.vars.lookup x = some p → c1.vars.lookup x = some p)
    (hu : ∀ x ∈ ρ.map (·.1), c.unset.contains x = false → c1.unset.contains x = false)
    (hG : ∀ x ∈ ρ.map (·.1), G x = true → c1.unset.contains x = false ∨ G1 x = true) : Ok W R T last c S G ρ o r := by
  cases h with
  | ret h => exact .ret h
  | next h => exact .next (h.back he hl hS hv fun x hx a => a.elim (fun a => .inl (hu x hx a)) (hG x hx))
  | cont h => exact .cont (h.back he hl hS hv fun x hx a => a.elim (fun a => .inl (hu x hx a)) nofun)
  | last e h => exact .last e (h.back he hl hS hv fun x hx a => a.elim (fun a => .inl (hu x hx a)) nofun)

/-- Where `s` has been, of which `b` ran. -/
theorem After.past {s : JS} {b : List JS} (hs : At W R N c ρ σ) (hb : DSel K ρ s b) (h : After W R c (sets b) (giving · b) ρ ρ' σ') (he : ρ'.map (·.1) = ρ.map (·.1)) :
    At W R N (c.past s) ρ' σ' := by
  have hst := hs.state
  refine ⟨⟨hst.w, hst.ok, h.clear, ?_, ?_⟩, hs.names, h.once, by rw [he]; exact hs.only⟩
  · intro x y t w a b' d
    have hx : x ∈ ρ.map (·.1) := by rw [← he]; exact in_vnames.2 (by rw [d]; rfl)
    refine h.vals x y t w hx a ?_ d
    cases hc : c.unset.contains x with
    | false => exact .inl rfl
    | true =>
      refine .inr (dsel_giving hb ?_)
      cases hg : giving1 x s with
      | true => rfl
      | false => rw [show (c.past s).unset.contains x = true from List.contains_iff_mem.2 (List.mem_filter.2 ⟨List.contains_iff_mem.1 hc, by simp [hg]⟩)] at b'; cases b'
  · refine knows_over hst.knows (fun t => (data_w (c := c.past s) (W := c.w) rfl t).trans (data_w (c := c) rfl t).symm) (· ∈ sets b) (fun f h => ?_) (fun f h => ?_) (fun z hz => ?_)
    · obtain ⟨a, b'⟩ := List.mem_filter.1 h; exact ⟨a, fun z hz hm => past_other b' hz (dsel_sets hb z hm)⟩
    · obtain ⟨a, b'⟩ := List.mem_filter.1 h; exact ⟨a, fun z hz hm => past_other b' hz (dsel_sets hb z hm)⟩
    · by_cases hm : z ∈ ρ.map (·.1)
      · exact h.same z hm hz
      · rw [look_none hm, look_none (by rw [he]; exact hm)]
end
end Leanto.Backend.Dyn.Tree
