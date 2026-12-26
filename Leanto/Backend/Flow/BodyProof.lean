import Leanto.Backend.Flow.Body
import Leanto.Backend.Branch
/-!
# Variables, assignments, `return` and blocks, in any language

The proof is told of one that has a scope for every block, whose bodies can end with a value, and that is given what comes after some
statements where it writes them, so that names can be used there. A language that has less of that uses less.
-/
namespace Leanto.Backend.Body
open Flow.Body (Lang Env Ctl Then)
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS Leanto.Backend.Tree
open Leanto.Backend.Go (Data Kind)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-! ## What is written -/

/-- What comes after some statements: something else, the next round of the loop, the function's end (the last value is
the result), or the end of what gives a variable its value. -/
inductive Tail where | more | round | result | gives (x : String) (t : Ty) deriving DecidableEq
def Tail.gave (x : String) : Tail → Option Ty | .gives z t => if z = x then some t else none | _ => none
def Tail.no (t : Tail) (b : Bool) : Tail := if b then .more else t

/-- What of `c` is the whole file's. -/
def fixed {β} (c : Tree.Cx β) : Tree.Cx β := { c with vars := [], taken := [], unset := [], facts := [], nots := [] }
/-- A language, and how its values are those of the proved tree. `β`: what it calls the parts of a value whose constructor is known. -/
structure Side (V β : Type) extends Lang V where
  Same : Ty → J → V → Prop
  cx : Tree.Cx β
  /-- it is of this file -/
  Of : Tree.Cx β → Prop
  of : ∀ {c c'}, fixed c' = fixed c → Of c → Of c'
  /-- a name that it has for such a value, or for a part of it, holds what it should -/
  Named : Data → Env V → String → J → β → Prop
  called : β → List String
  named : ∀ {d σ σ' k w n}, (∀ y ∈ called n, σ'.lookup y = σ.lookup y) → Named d σ k w n → Named d σ' k w n

abbrev Names {V} (σ : Env V) : List String := σ.map (·.1)
variable {V β : Type} {L : Side V β}
abbrev Cx (β : Type) := Tree.Cx β
abbrev Rec (L : Side V β) := Cx β → Ty → JE → Option L.X
abbrev Rest (L : Side V β) := Cx β → Option L.B
def done : Rest L := fun _ => some L.empty
abbrev Go (L : Side V β) := Cx β → Tail → List JS → Rest L → Option L.B
section
variable (T : Ty) (r : Rec L) (go : Go L)
def stLater (c : Cx β) (last : Tail) (x : String) (t : Ty) (rest : List JS) (k : Rest L) : Option L.B :=
  let (c, y) := c.declare x t
  do some (L.letN y (← go { c with unset := x :: c.unset } last rest k))
def stConst (c : Cx β) (last : Tail) (x : String) (t : Ty) (e : JE) (rest : List JS) (k : Rest L) : Option L.B := do
  let s ← r c t e
  let (c, y) := c.declare x t
  some (L.letE y s (← go c last rest k))
def stSet (c : Cx β) (last : Tail) (x : String) (e : JE) (rest : List JS) (k : Rest L) : Option L.B :=
  match if rest.isEmpty then last.gave x else none, c.vars.lookup x with
  | some t, none => if L.tail then do some (L.value (← r c t e)) else none
  | none, some (y, t) => do
    let s ← r c t e
    some (L.assign y s (← go (c.forget x) last rest k))
  | _, _ => none
end
/-- `more`: how the other statements are written. -/
def sts (T : Ty) (ex : Nat → Rec L) (more : Nat → Go L → Go L) : Nat → Go L
  | 0, _, _, _, _ => none
  | n + 1, c, last, ss, k => match ss with
    | [] => k c
    | .const x t e :: rest => if c.has x then none else stConst (ex n) (sts T ex more n) c last x t e rest k
    | .decl x t :: rest => if c.has x then none else stLater (sts T ex more n) c last x t rest k
    | .set x e :: rest => stSet (ex n) (sts T ex more n) c last x e rest k
    | .ret e :: _ => do
      let s ← ex n c T e
      some (if L.tail ∧ last = .result then L.value s else L.ret s)
    | .cont :: _ => some (if last = .round then L.empty else L.cont)
    | .block b :: rest => do
      some (L.seq (← sts T ex more n c (last.no !rest.isEmpty) b done) (← sts T ex more n (c.past (.block b)) last rest k))
    | ss => more n (sts T ex more n) c last ss k

/-! ## Variables -/

section
variable {c c' c0 : Cx β} {ρ ρ' ρ0 ρ1 : JEnv} {σ σ' σ0 σ1 : Env V} {t : Ty} {w : J} {v : V} {x y : String}
theorem set_look {z} : ∀ {σ : Env V}, (Flow.Body.set σ y v).lookup z = if z = y then (σ.lookup y).map (fun _ => v) else σ.lookup z
  | [] => by simp [Flow.Body.set]
  | (x, w) :: σ => by
    unfold Flow.Body.set
    by_cases e : x = y
    · subst e; by_cases e' : z = x
      · subst e'; simp
      · simp [e', look_cons_ne]
    · rw [ite_eq_right e]
      by_cases e' : z = x
      · subst e'; simp [e]
      · rw [look_cons_ne e', look_cons_ne e', set_look, look_cons_ne (Ne.symm e)]
theorem names_set {x} {v : V} : ∀ {σ : Env V}, Names (Flow.Body.set σ x v) = Names σ
  | [] => rfl
  | (y, w) :: σ => by
    unfold Flow.Body.set; split
    · rename_i e; subst e; rfl
    · have ih := names_set (x := x) (v := v) (σ := σ)
      simp only [Names, List.map_cons] at ih ⊢; rw [ih]
theorem names_pop (h : ∃ E, Names σ1 = E ++ Names σ) : Names (Flow.Body.pop σ σ1) = Names σ := by
  obtain ⟨E, h⟩ := h
  have hl := congrArg List.length h
  simp only [Names, List.length_append, List.length_map] at hl
  simp only [Names, Flow.Body.pop, List.map_drop] at h ⊢
  rw [h, show σ1.length - σ.length = E.length by omega, List.drop_left]

structure State (L : Side V β) (c : Cx β) (ρ : JEnv) (σ : Env V) : Prop where
  w : L.Of c
  free : ∀ l x, c.free l x ∉ l
  reserved : ∀ y, L.R y → y ∈ c.taken ∧ σ.lookup y = none
  bound : ∀ x y t, c.vars.lookup x = some (y, t) → (σ.lookup y).isSome
  used : ∀ x y t, c.vars.lookup x = some (y, t) → y ∈ c.taken
  once : (ρ.map (·.1)).Nodup
  only : ∀ x ∈ ρ.map (·.1), c.has x = true
  apart : ∀ x x' y t t', c.vars.lookup x = some (y, t) → c.vars.lookup x' = some (y, t') → x = x'
  vars : ∀ x y t w, c.vars.lookup x = some (y, t) → c.unset.contains x = false → ρ.lookup x = some w → ∃ v, σ.lookup y = some v ∧ L.Same t w v
  facts : ∀ p t k ns, (p, t, k, ns) ∈ c.facts → ∀ w v d, look ρ p = some w → L.cx.data t = some d → L.Same t w v → Is d k w
  named : ∀ p t k ns, (p, t, k, some ns) ∈ c.facts → ∀ w d, look ρ p = some w → L.cx.data t = some d → L.Named d σ k w ns
  still : ∀ p t k ns, (p, t, k, some ns) ∈ c.facts → ∀ y ∈ L.called ns, y ∈ c.taken ∧ ∀ x t', c.vars.lookup x ≠ some (y, t')
  nots : ∀ p t k, (p, t, k) ∈ c.nots → ∀ w v d, look ρ p = some w → L.cx.data t = some d → L.Same t w v → ¬ Is d k w
/-- The same in Rust, for names that no new variable has. -/
theorem rpop {T : List String} (h : ∃ E, Names σ1 = E ++ Names σ ∧ ∀ y ∈ E, y ∉ T) (hy : y ∈ T) : (Flow.Body.pop σ σ1).lookup y = σ1.lookup y := by
  obtain ⟨E, h, hE⟩ := h
  have hl := congrArg List.length h; simp only [Names, List.length_append, List.length_map] at hl
  have e2 : σ1 = σ1.take (σ1.length - σ.length) ++ Flow.Body.pop σ σ1 := (List.take_append_drop _ _).symm
  have : (σ1.take (σ1.length - σ.length)).map (·.1) = E := by
    simp only [Names] at h; rw [List.map_take, h, show σ1.length - σ.length = E.length by omega, List.take_left]
  conv => rhs; rw [e2]
  rw [look_app (by rw [this]; exact fun h => hE y h hy)]
theorem State.congr (h : ∀ y, σ'.lookup y = σ.lookup y) (hs : State L c ρ σ) : State L c ρ σ' := by
  refine { hs with reserved := ?_, bound := ?_, vars := ?_, named := ?_ }
  · intro y hy; rw [h]; exact hs.reserved y hy
  · intro x y t hx; rw [h]; exact hs.bound x y t hx
  · intro x y t w a b d; rw [h]; exact hs.vars x y t w a b d
  · intro p t k ns a w d b e; exact L.named (fun y _ => h y) (hs.named p t k ns a w d b e)
/-- The state, but for the Names of `γ`, which nothing uses. -/
structure Ghost (L : Side V β) (c : Cx β) (ρ : JEnv) (σ γ : Env V) : Prop where
  state : State L c ρ (γ ++ σ)
  clear : ∀ y ∈ Names γ, y ∈ c.taken ∧ ∀ x t, c.vars.lookup x ≠ some (y, t)
variable {γ : Env V}
theorem Ghost.look (h : Ghost L c ρ σ γ) (hx : c.vars.lookup x = some (y, t)) : (γ ++ σ).lookup y = σ.lookup y :=
  look_app fun hy => (h.clear y hy).2 x t hx
theorem State.fresh {τ : Env V} (hs : State L c ρ τ) : ¬ L.R (c.declare x t).2 := fun h => hs.free _ _ (hs.reserved _ h).1
/-- `x`, which wasn't declared in Rust, is now, as `y`; it has its value, or is unset. -/
theorem state_declare {τ : Env V} (hs : State L c ρ τ) (hx : c.vars.lookup x = none) (hl : ∀ z, z ≠ x → ρ'.lookup z = ρ.lookup z)
    (hn : (ρ'.map (·.1)).Nodup) {U : List String} (hU : ∀ z, z ≠ x → c.unset.contains z = true → U.contains z = true)
    (hv : U.contains x = false → ∀ w, ρ'.lookup x = some w → L.Same t w v) (hU' : ∀ z, z ≠ x → U.contains z = true → c.unset.contains z = true) :
    State L { (c.declare x t).1 with unset := U } ρ' (((c.declare x t).2, v) :: τ) := by
  have hy : c.free c.taken x ∉ c.taken := hs.free _ _
  have old : ∀ z ∈ c.taken, List.lookup z ((c.free c.taken x, v) :: τ) = τ.lookup z := fun z hz => look_cons_ne fun e => hy (e ▸ hz)
  have vs : ∀ x' p, List.lookup x' ((x, c.free c.taken x, t) :: c.vars) = some p → (x' = x ∧ p = (c.free c.taken x, t)) ∨ (x' ≠ x ∧ c.vars.lookup x' = some p) := by
    intro x' p h; by_cases e : x' = x
    · subst e; rw [look_cons_eq] at h; cases h; exact .inl ⟨rfl, rfl⟩
    · rw [look_cons_ne e] at h; exact .inr ⟨e, h⟩
  have root : ∀ {p : List String}, (p.getLast? != some x) = true → look ρ' p = look ρ p := fun h => look_root hl (by simpa using h)
  refine ⟨L.of (c := c) rfl hs.w, hs.free, ?_, ?_, ?_, hn, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz; have := hs.reserved z hz; exact ⟨.tail _ this.1, by show List.lookup z ((c.free c.taken x, v) :: τ) = none; rw [old z this.1]; exact this.2⟩
  · intro x' y t' h
    rcases vs _ _ h with ⟨_, e⟩ | ⟨_, h⟩
    · cases e; show (List.lookup _ ((c.free c.taken x, v) :: τ)).isSome; rw [look_cons_eq]; rfl
    · show (List.lookup y ((c.free c.taken x, v) :: τ)).isSome; rw [old y (hs.used _ _ _ h)]; exact hs.bound _ _ _ h
  · intro x' y t' h
    rcases vs _ _ h with ⟨_, e⟩ | ⟨_, h⟩
    · cases e; exact .head _
    · exact .tail _ (hs.used _ _ _ h)
  · intro z hz
    by_cases e : z = x
    · subst e; show ((List.lookup z ((z, _) :: c.vars)).isSome || _) = true; rw [look_cons_eq]; rfl
    · have h1 := hs.only z (in_vnames.2 (by rw [← hl z e]; exact in_vnames.1 hz))
      show ((List.lookup z ((x, _) :: c.vars)).isSome || U.contains z) = true
      rw [look_cons_ne e]; unfold Cx.has at h1
      rcases Bool.or_eq_true_iff.1 h1 with h | h
      · rw [h]; rfl
      · rw [hU z e h, Bool.or_true]
  · intro a b y s s' h h'
    rcases vs _ _ h with ⟨e1, e⟩ | ⟨_, h⟩ <;> rcases vs _ _ h' with ⟨e2, e'⟩ | ⟨_, h'⟩
    · rw [e1, e2]
    · cases e; exact absurd (hs.used _ _ _ h') hy
    · cases e'; exact absurd (hs.used _ _ _ h) hy
    · exact hs.apart _ _ _ _ _ h h'
  · intro x' y t' w h hu hw
    rcases vs _ _ h with ⟨rfl, e⟩ | ⟨e, h⟩
    · cases e; exact ⟨v, look_cons_eq, hv hu w hw⟩
    · obtain ⟨v', a, b⟩ := hs.vars x' y t' w h (by cases hc : c.unset.contains x' with | false => rfl | true => rw [hU _ e hc] at hu; cases hu) (by rw [← hl _ e]; exact hw)
      exact ⟨v', (old y (hs.used _ _ _ h)).trans a, b⟩
  · intro p t' k ns hm w v' d h1 h2 h3
    have hm := List.mem_filter.1 hm
    exact hs.facts p t' k ns hm.1 w v' d (by rw [← root hm.2]; exact h1) h2 h3
  · intro p t' k ns hm w d h1 h2
    have hm := List.mem_filter.1 hm
    exact L.named (fun y hy => old y (hs.still _ _ _ _ hm.1 y hy).1) (hs.named p t' k ns hm.1 w d (by rw [← root hm.2]; exact h1) h2)
  · intro p t' k ns hm y hy
    have hm := List.mem_filter.1 hm
    have := hs.still p t' k ns hm.1 y hy
    refine ⟨.tail _ this.1, fun x' t2 h => ?_⟩
    rcases vs _ _ h with ⟨_, e⟩ | ⟨_, h⟩
    · cases e; exact absurd this.1 (hs.free _ _)
    · exact this.2 _ _ h
  · intro p t' k hm w v' d h1 h2 h3
    have hm := List.mem_filter.1 hm
    exact hs.nots p t' k hm.1 w v' d (by rw [← root hm.2]; exact h1) h2 h3
theorem state_set {τ : Env V} (hs : State L c ρ τ) (hx : c.vars.lookup x = some (y, t)) (hv : L.Same t w v) :
    State L (c.forget x) (ρ.set x w) (Flow.Body.set τ y v) := by
  have hb := hs.bound _ _ _ hx
  have ne : ∀ {z}, z ≠ y → (Flow.Body.set τ y v).lookup z = τ.lookup z := fun h => by rw [set_look, ite_eq_right h]
  have jne : ∀ {z}, z ≠ x → (ρ.set x w).lookup z = ρ.lookup z := fun h => by rw [jset_look, ite_eq_right h]
  have root : ∀ {p : List String}, (p.getLast? != some x) = true → look (ρ.set x w) p = look ρ p := fun h => look_root (fun _ => jne) (by simpa using h)
  refine { hs with w := L.of (c := c) rfl hs.w, reserved := ?_, bound := ?_, once := ?_, only := ?_, vars := ?_, facts := ?_, named := ?_, still := ?_, nots := ?_ }
  · intro z hz; have := hs.reserved z hz
    exact ⟨this.1, by rw [ne fun e => by subst e; rw [this.2] at hb; cases hb]; exact this.2⟩
  · intro x' y' t' h; rw [set_look]; split
    · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hb; rw [hu]; rfl
    · exact hs.bound _ _ _ h
  · rw [jset_names]; exact hs.once
  · intro z hz; rw [jset_names] at hz
    have := hs.only z hz
    show ((c.vars.lookup z).isSome || (c.unset.filter (· != x)).contains z) = true
    by_cases e : z = x
    · subst e; rw [hx]; rfl
    · unfold Cx.has at this; rcases Bool.or_eq_true_iff.1 this with h | h
      · rw [h]; rfl
      · rw [List.contains_iff_mem.2 (List.mem_filter.2 ⟨List.contains_iff_mem.1 h, by simpa using e⟩), Bool.or_true]
  · intro x' y' t' w' h hu hw
    by_cases e : x' = x
    · subst e; have h : c.vars.lookup x' = _ := h; rw [hx] at h; cases h
      rw [jset_look, ite_eq_left rfl] at hw
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hb
      cases hl : ρ.lookup x' with
      | none => rw [hl] at hw; cases hw
      | some => rw [hl] at hw; cases hw; exact ⟨v, by rw [set_look, ite_eq_left rfl, ha]; rfl, hv⟩
    · have hy' : y' ≠ y := fun e' => e (hs.apart _ _ _ _ _ (e' ▸ h) hx)
      rw [jne e] at hw; rw [ne hy']
      refine hs.vars x' y' t' w' h ?_ hw
      cases hc : c.unset.contains x' with
      | false => rfl
      | true => rw [show (c.forget x).unset.contains x' = true from List.contains_iff_mem.2 (List.mem_filter.2 ⟨List.contains_iff_mem.1 hc, by simpa using e⟩)] at hu; cases hu
  · intro p t' k ns hm w v' d h1 h2 h3
    have hm := List.mem_filter.1 hm
    exact hs.facts p t' k ns hm.1 w v' d (by rw [← root hm.2]; exact h1) h2 h3
  · intro p t' k ns hm w d h1 h2
    have hm := List.mem_filter.1 hm
    refine L.named (fun z hz => ne fun e => ?_) (hs.named p t' k ns hm.1 w d (by rw [← root hm.2]; exact h1) h2)
    exact (hs.still _ _ _ _ hm.1 z hz).2 x t (e ▸ hx)
  · intro p t' k ns hm z hz; exact hs.still p t' k ns (List.mem_filter.1 hm).1 z hz
  · intro p t' k hm w v' d h1 h2 h3
    have hm := List.mem_filter.1 hm
    exact hs.nots p t' k hm.1 w v' d (by rw [← root hm.2]; exact h1) h2 h3
/-- From `ρ0` and `σ0`, where `c0` was known, to `ρ` and `σ`: no variable but those of `S` has a new value. -/
structure Since (L : Side V β) (S : List String) (c0 : Cx β) (ρ0 : JEnv) (σ0 : Env V) (ρ : JEnv) (σ : Env V) : Prop where
  ext : ∃ E, ρ.map (·.1) = E ++ ρ0.map (·.1)
  once : (ρ.map (·.1)).Nodup
  same : ∀ x ∈ ρ0.map (·.1), x ∉ S → ρ.lookup x = ρ0.lookup x
  ext' : ∃ E, Names σ = E ++ Names σ0 ∧ ∀ y ∈ E, y ∉ c0.taken
  same' : ∀ y ∈ c0.taken, (∀ x ∈ S, ∀ t, c0.vars.lookup x ≠ some (y, t)) → σ.lookup y = σ0.lookup y
  vals : ∀ x y t w, c0.vars.lookup x = some (y, t) → c0.unset.contains x = false → ρ.lookup x = some w → ∃ v, σ.lookup y = some v ∧ L.Same t w v
/-- `c` is `c0` with more. -/
structure Under (c0 c : Cx β) : Prop where
  vars : ∀ x p, c0.vars.lookup x = some p → c.vars.lookup x = some p
  taken : ∀ y ∈ c0.taken, y ∈ c.taken
  unset : ∀ x, (c0.vars.lookup x).isSome → c.unset.contains x = true → c0.unset.contains x = true
  fresh : ∀ x y t, c.vars.lookup x = some (y, t) → c0.vars.lookup x = none → y ∉ c0.taken
variable {S S' : List String}
theorem Under.refl : Under c c := ⟨fun _ _ h => h, fun _ h => h, fun _ _ h => h, fun _ _ _ h h' => by rw [h] at h'; cases h'⟩
theorem Under.trans {c1 c2 c3 : Cx β} (h : Under c1 c2) (h' : Under c2 c3) : Under c1 c3 := by
  refine ⟨fun x p a => h'.vars _ _ (h.vars _ _ a), fun y a => h'.taken _ (h.taken _ a), fun x a b => h.unset _ a (h'.unset _ ?_ b), fun x y t a b => ?_⟩
  · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 a; rw [h.vars _ _ hp]; rfl
  · cases e : c2.vars.lookup x with
    | none => exact fun hy => h'.fresh _ _ _ a e (h.taken _ hy)
    | some p => have := h'.vars _ _ e; rw [a] at this; cases this; exact h.fresh _ _ _ e b
theorem Since.refl (h : Ghost L c ρ σ γ) : Since L S c ρ σ ρ σ :=
  ⟨⟨[], rfl⟩, h.state.once, fun _ _ _ => rfl, ⟨[], rfl, nofun⟩, fun _ _ _ => rfl, fun x y t w a b d => by
    obtain ⟨v, e, s⟩ := h.state.vars x y t w a b d; exact ⟨v, by rw [h.look a] at e; exact e, s⟩⟩
theorem Since.vars_mem (h : Since L S c0 ρ0 σ0 ρ σ) {z} (hz : z ∈ ρ0.map (·.1)) : z ∈ ρ.map (·.1) := by
  obtain ⟨E, h⟩ := h.ext; rw [h]; exact List.mem_append_right _ hz
/-- Rust has more Names. -/
theorem Since.grow (h : Since L S c0 ρ0 σ0 ρ σ) {new : Env V} (hn : ∀ y ∈ Names new, y ∉ c0.taken) (hu : ∀ x y t, c0.vars.lookup x = some (y, t) → y ∈ c0.taken) :
    Since L S c0 ρ0 σ0 ρ (new ++ σ) := by
  have old : ∀ y ∈ c0.taken, (new ++ σ).lookup y = σ.lookup y := fun y hy => look_app fun h => hn y h hy
  refine { h with ext' := ?_, same' := ?_, vals := ?_ }
  · obtain ⟨E, h1, h2⟩ := h.ext'
    refine ⟨Names new ++ E, by simp only [Names, List.map_append] at h1 ⊢; rw [h1, List.append_assoc], fun y hy => ?_⟩
    rcases List.mem_append.1 hy with h | h; exact hn y h; exact h2 y h
  · intro y hy hs; rw [old y hy]; exact h.same' y hy hs
  · intro x y t w a b d; rw [old y (hu _ _ _ a)]; exact h.vals x y t w a b d
/-- A variable of the proved tree that `c0` doesn't know is declared, or has another value. -/
theorem Since.own (h : Since L S c0 ρ0 σ0 ρ σ) (hx : x ∈ ρ0.map (·.1) → x ∈ S) (hn : (ρ'.map (·.1)).Nodup) (he : ∃ E, ρ'.map (·.1) = E ++ ρ.map (·.1))
    (hl : ∀ z, z ≠ x → ρ'.lookup z = ρ.lookup z) (hx' : c0.vars.lookup x = none) : Since L S c0 ρ0 σ0 ρ' σ := by
  refine { h with ext := ?_, once := hn, same := ?_, vals := ?_ }
  · obtain ⟨E, h1⟩ := h.ext; obtain ⟨F, h2⟩ := he; exact ⟨F ++ E, by rw [h2, h1, List.append_assoc]⟩
  · intro z hz hS; rw [hl z fun e => by subst e; exact hS (hx hz)]; exact h.same z hz hS
  · intro z y t w a b d; rw [hl z fun e => by subst e; rw [hx'] at a; cases a] at d; exact h.vals z y t w a b d
/-- A variable has a new value. -/
theorem Since.set (h : Since L S c0 ρ0 σ0 ρ σ) (hu : Under c0 c) (hs : Ghost L c ρ σ γ) (_h0 : ∀ x y t, c0.vars.lookup x = some (y, t) → y ∈ c0.taken)
    (hx : c.vars.lookup x = some (y, t)) (hS : x ∈ S) (hv : L.Same t w v) : Since L S c0 ρ0 σ0 (ρ.set x w) (Flow.Body.set σ y v) := by
  have hb := hs.state.bound _ _ _ hx; rw [hs.look hx] at hb
  refine ⟨by rw [jset_names]; exact h.ext, by rw [jset_names]; exact h.once, ?_, by rw [names_set]; exact h.ext', ?_, ?_⟩
  · intro z hz hz'; rw [jset_look, ite_eq_right fun (e : z = x) => hz' (e ▸ hS)]; exact h.same z hz hz'
  · intro z hz hz'
    rw [set_look, ite_eq_right]; exact h.same' z hz hz'
    rintro rfl
    cases e : c0.vars.lookup x with
    | none => exact hu.fresh _ _ _ hx e hz
    | some p => have := hu.vars _ _ e; rw [hx] at this; cases this; exact hz' x hS t e
  · intro x' y' t' w' a b d
    have a' := hu.vars _ _ a
    by_cases e : x' = x
    · subst e; rw [hx] at a'; cases a'
      rw [jset_look, ite_eq_left rfl] at d
      obtain ⟨u, hb⟩ := Option.isSome_iff_exists.1 hb
      cases hl : ρ.lookup x' with
      | none => rw [hl] at d; cases d
      | some => rw [hl] at d; cases d; exact ⟨v, by rw [set_look, ite_eq_left rfl, hb]; rfl, hv⟩
    · rw [jset_look, ite_eq_right e] at d
      rw [set_look, ite_eq_right fun e' => e (hs.state.apart _ _ _ _ _ (e' ▸ a') hx)]
      exact h.vals x' y' t' w' a b d
/-- What statements in a scope of their own have done, seen from before. -/
theorem Since.scope (h : Since L S c0 ρ0 σ0 ρ σ) (hu : Under c0 c) (h0 : ∀ x y t, c0.vars.lookup x = some (y, t) → y ∈ c0.taken)
    (hS : ∀ x ∈ S', x ∈ S) (h1 : Since L S' c ρ σ ρ1 σ1) {σ2} (h2 : σ2 = σ1 ∨ σ2 = Flow.Body.pop σ σ1) : Since L S c0 ρ0 σ0 (Verification.pop ρ ρ1) σ2 := by
  obtain ⟨p1, p2, p3⟩ := jpop h1.ext h1.once
  have look2 : ∀ y ∈ c.taken, σ2.lookup y = σ1.lookup y := by
    intro y hy; rcases h2 with rfl | rfl; rfl; exact rpop h1.ext' hy
  refine ⟨by rw [p1]; exact h.ext, p2, ?_, ?_, ?_, ?_⟩
  · intro x hx hS'; have hx1 := h.vars_mem hx
    rw [p3 x hx1, h1.same x hx1 fun h => hS' (hS x h)]; exact h.same x hx hS'
  · obtain ⟨E, e1, e2⟩ := h.ext'
    rcases h2 with rfl | rfl
    · obtain ⟨F, f1, f2⟩ := h1.ext'
      refine ⟨F ++ E, by rw [f1, e1, List.append_assoc], fun y hy => ?_⟩
      rcases List.mem_append.1 hy with h | h; exact fun h' => f2 y h (hu.taken _ h'); exact e2 y h
    · obtain ⟨F, f1, _⟩ := h1.ext'
      exact ⟨E, by rw [names_pop ⟨F, f1⟩]; exact e1, e2⟩
  · intro y hy hy'
    have hy1 := hu.taken _ hy
    rw [look2 y hy1, h1.same' y hy1 ?_]; exact h.same' y hy hy'
    intro x hx t hx1
    cases e : c0.vars.lookup x with
    | none => exact hu.fresh _ _ _ hx1 e hy
    | some p => have := hu.vars _ _ e; rw [hx1] at this; cases this; exact hy' x (hS x hx) t e
  · intro x y t w a b d
    have a' := hu.vars _ _ a
    rw [look2 y (hu.taken _ (h0 _ _ _ a))]
    refine h1.vals x y t w a' ?_ ?_
    · cases e : c.unset.contains x with
      | false => rfl
      | true => rw [hu.unset x (by rw [a]; rfl) e] at b; cases b
    · rw [← p3 x (by rw [← p1]; exact in_vnames.2 (by rw [d]; rfl))]; exact d
/-- What is known after the statement `s`, which changed what it sets and gave the variables that it gives. -/
theorem ghost_past (hs : Ghost L c ρ σ γ) {s} (h1 : Since L S' c ρ σ ρ1 σ1) (hS : ∀ x ∈ S', x ∈ sets1 s)
    (hg : ∀ x y t w, c.vars.lookup x = some (y, t) → giving1 x s = true → ρ1.lookup x = some w → ∃ v, σ1.lookup y = some v ∧ L.Same t w v)
    {σ2} (h2 : σ2 = σ1 ∨ σ2 = Flow.Body.pop σ σ1) : Ghost L (c.past s) (Verification.pop ρ ρ1) σ2 γ := by
  obtain ⟨p1, p2, p3⟩ := jpop h1.ext h1.once
  have H := hs.state
  have look2 : ∀ y ∈ c.taken, σ2.lookup y = σ1.lookup y := by
    intro y hy; rcases h2 with rfl | rfl; rfl; exact rpop h1.ext' hy
  -- a name that isn't of a variable that has changed
  have keep : ∀ y ∈ c.taken, (∀ x ∈ S', ∀ t, c.vars.lookup x ≠ some (y, t)) → (γ ++ σ2).lookup y = (γ ++ σ).lookup y := by
    intro y hy hn; rw [lookup_append, lookup_append, look2 y hy, h1.same' y hy hn]
  have hv : ∀ x y t, c.vars.lookup x = some (y, t) → (γ ++ σ2).lookup y = σ1.lookup y := by
    intro x y t h; rw [look_app fun hy => (hs.clear y hy).2 x t h, look2 y (H.used _ _ _ h)]
  have root : ∀ {p : List String}, (!(sets1 s).any fun x => p.getLast? == some x) = true → look (Verification.pop ρ ρ1) p = look ρ p := by
    intro p hp
    refine look_roots (S := fun x => x ∈ sets1 s) (fun z hz => ?_) fun x hx hm => ?_
    · by_cases hz' : z ∈ ρ.map (·.1)
      · rw [p3 z hz', h1.same z hz' fun h => hz (hS z h)]
      · rw [look_none hz', look_none (by rw [p1]; exact hz')]
    · simp only [Bool.not_eq_true', List.any_eq_false] at hp; exact hp x hm (by rw [hx]; exact beq_self_eq_true _)
  have still {p t k ns} (hm : (p, t, k, some ns) ∈ c.facts) {y} (hy : y ∈ L.called ns) := H.still p t k ns hm y hy
  refine ⟨{ H with w := L.of (c := c) rfl H.w, reserved := ?_, bound := ?_, once := p2, only := ?_, vars := ?_, facts := ?_, named := ?_, still := ?_, nots := ?_ }, hs.clear⟩
  · intro y hy; have := H.reserved y hy
    refine ⟨this.1, ?_⟩
    rw [keep y this.1 fun x _ t h => ?_]; exact this.2
    have := H.bound _ _ _ h; rw [(H.reserved y hy).2] at this; cases this
  · intro x y t h
    have hb := H.bound _ _ _ h; rw [hs.look h] at hb
    rw [hv x y t h, ← look2 y (H.used _ _ _ h)]
    have hb := in_vnames.2 hb
    refine in_vnames.1 ?_
    obtain ⟨F, f1, _⟩ := h1.ext'
    rcases h2 with rfl | rfl
    · show y ∈ Names _; rw [f1]; exact List.mem_append_right _ hb
    · show y ∈ Names _; rw [names_pop ⟨F, f1⟩]; exact hb
  · intro x hx; rw [p1] at hx
    have := H.only x hx
    unfold Cx.has at this ⊢
    show ((c.vars.lookup x).isSome || (c.unset.filter _).contains x) = true
    cases hv : (c.vars.lookup x).isSome with
    | true => rfl
    | false =>
      rw [hv, Bool.false_or] at this
      rw [Bool.false_or]
      exact List.contains_iff_mem.2 (List.mem_filter.2 ⟨List.contains_iff_mem.1 this, by simp [hv]⟩)
  · intro x y t w h hu hw
    rw [hv x y t h]
    have hw1 : ρ1.lookup x = some w := by rw [← p3 x (by rw [← p1]; exact in_vnames.2 (by rw [hw]; rfl))]; exact hw
    cases hc : c.unset.contains x with
    | false => exact h1.vals x y t w h hc hw1
    | true =>
      refine hg x y t w h ?_ hw1
      cases hg : giving1 x s with
      | true => rfl
      | false =>
        have : (c.past s).unset.contains x = true := List.contains_iff_mem.2 (List.mem_filter.2 ⟨List.contains_iff_mem.1 hc, by simp [hg]⟩)
        rw [this] at hu; cases hu
  · intro p t' k ns hm w v' d a b e
    have hm := List.mem_filter.1 hm
    exact H.facts p t' k ns hm.1 w v' d (by rw [← root hm.2]; exact a) b e
  · intro p t' k ns hm w d a b
    have hm := List.mem_filter.1 hm
    refine L.named (fun y hy => ?_) (H.named p t' k ns hm.1 w d (by rw [← root hm.2]; exact a) b)
    have := still hm.1 hy
    exact keep y this.1 fun x _ t => this.2 x t
  · intro p t' k ns hm y hy; exact still (List.mem_filter.1 hm).1 hy
  · intro p t' k hm w v' d a b e
    have hm := List.mem_filter.1 hm
    exact H.nots p t' k hm.1 w v' d (by rw [← root hm.2]; exact a) b e
theorem past_under {s} : Under c (c.past s) :=
  ⟨fun _ _ h => h, fun _ h => h, fun _ _ h => List.contains_iff_mem.2 (List.mem_filter.1 (List.contains_iff_mem.1 h)).1, fun _ _ _ h h' => by
    rw [show c.vars.lookup _ = _ from h] at h'; cases h'⟩
end

/-! ## Statements -/

variable [Verification.Lang] [JHost] {K : Calls} {T : Ty} {S S' : List String} {c c' c0 : Cx β} {ρ ρ' ρ0 ρ1 : JEnv} {σ σ' σ0 σ1 : Env V} {γ γ' : Env V}
  {t : Ty} {w : J} {v : V} {x y : String} {Q : Ctl V → Prop} {k : Rest L} {last la : Tail} {b : L.B} {ss : List JS} {o : Out}
/-- What `r` writes for an expression gives what it gives. -/
def Good (L : Side V β) (K : Calls) (r : Rec L) : Prop :=
  ∀ c t e x ρ σ, State L c ρ σ → r c t e = some x → ∀ w, DEv K ρ e w → L.Ev σ x (L.Same t w)
theorem ghost_ev (h : Ghost L c ρ σ γ) {r : Rec L} (hr : Good L K r) {e x} (hx : r c t e = some x) (hf : L.FreeX (Names γ) x) (hw : DEv K ρ e w) :
    L.Ev σ x (L.Same t w) := L.there hf (hr _ _ _ _ _ _ h.state hx _ hw)
/-- `c` tells of `ρ` and of `γ ++ σ`, and what has changed since `c0`. -/
structure At (L : Side V β) (S : List String) (c0 : Cx β) (ρ0 : JEnv) (σ0 : Env V) (c : Cx β) (ρ : JEnv) (σ γ : Env V) : Prop where
  ghost : Ghost L c ρ σ γ
  since : Since L S c0 ρ0 σ0 ρ σ
  under : Under c0 c
  used : ∀ x y t, c0.vars.lookup x = some (y, t) → y ∈ c0.taken
theorem At.start (h : Ghost L c ρ σ γ) : At L S c ρ σ c ρ σ γ := ⟨h, .refl h, .refl, h.state.used⟩
theorem At.state (h : At L S c0 ρ0 σ0 c ρ σ γ) : State L c ρ (γ ++ σ) := h.ghost.state
/-- What the end of `ss` is known to be, where the rest begins with `c1`. -/
structure Ended (c : Cx β) (last : Tail) (ss : List JS) (c1 : Cx β) : Prop where
  under : Under c c1
  gave : ∀ z, giving z ss = true → (c.vars.lookup z).isSome → c1.unset.contains z = false
  still : ∀ x t, last = .gives x t → giving x ss = false
/-- What is asked where `ss` end, for `Q` to be so of all. -/
def Ends (L : Side V β) (T : Ty) (S : List String) (c0 : Cx β) (ρ0 : JEnv) (σ0 : Env V) (c : Cx β) (last : Tail) (ss : List JS) (k : Rest L) (Q : Ctl V → Prop) : Out → Prop
  | .ret w => ∀ v, L.Same T w v → Q (.ret v) ∧ (last = .result → ∀ σ1, Q (.val v σ1))
  | .cont ρ1 => ∀ σ1, Since L S c0 ρ0 σ0 ρ1 σ1 → Q (.cont σ1) ∧ (last = .round → Q (.val L.unit σ1))
  | .next ρ1 =>
    (∀ c1 b1 σ1 γ1, k c1 = some b1 → At L S c0 ρ0 σ0 c1 ρ1 σ1 γ1 → L.Free (Names γ1) b1 → Ended c last ss c1 → L.Runs σ1 b1 Q) ∧
    ∀ x t v w σ1, last = .gives x t → (∀ u, ρ1.lookup x = some u → u = w) → L.Same t w v → Since L S c0 ρ0 σ0 ρ1 σ1 → ss ≠ [] →
      Q (.val v σ1)
structure GoOk (L : Side V β) (K : Calls) (T : Ty) (go : Go L) : Prop where
  nil : ∀ {c last k b}, go c last [] k = some b → k c = some b
  normal : ∀ {c last ss k b}, (∀ c b, k c = some b → L.Normal b) → go c last ss k = some b → L.Normal b
  does : ∀ {S c0 ρ0 σ0 c ρ σ γ last ss k b o Q}, At L S c0 ρ0 σ0 c ρ σ γ → (last ≠ .more → k = done) → (∀ x ∈ sets ss, x ∈ S) →
    (∀ c b, k c = some b → L.Normal b) → go c last ss k = some b → L.Free (Names γ) b → DSs K ρ ss o →
    Ends L T S c0 ρ0 σ0 c last ss k Q o → L.Runs σ b Q
theorem done_normal : ∀ c b, (done : Rest L) c = some b → L.Normal b := fun _ _ h => by cases h; exact L.normal_empty
/-- What the statements after `s` have to do, where `o'` came of `s` itself. -/
def Seq (K : Calls) (_ρ : JEnv) (rest : List JS) (g : JEnv → JEnv) (o : Out) : Out → Prop
  | .ret w => o = .ret w
  | .cont ρ' => o = .cont (g ρ')
  | .next ρ' => DSs K (g ρ') rest o
/-- What is asked of `s :: rest` is asked of `rest`. -/
theorem Ends.rest {s : JS} (E : Ends L T S c0 ρ0 σ0 c last (s :: ss) k Q o) (hu : Under c c')
    (hg : ss = [] → ∀ z, giving1 z s = true → (c.vars.lookup z).isSome → c'.unset.contains z = false)
    (hn : ss = [] → ∀ x t, last = .gives x t → giving1 x s = false) : Ends L T S c0 ρ0 σ0 c' last ss k Q o := by
  cases o with
  | ret | cont => exact E
  | next ρ1 =>
    refine ⟨fun c1 b1 σ1 γ1 h1 hA hf he => E.1 c1 b1 σ1 γ1 h1 hA hf ⟨hu.trans he.under, fun z hz hv => ?_, fun x t ht => ?_⟩, fun x t v w σ1 h1 h2 h3 h4 _ => E.2 x t v w σ1 h1 h2 h3 h4 (by simp)⟩
    · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hv
      have hv' : (c'.vars.lookup z).isSome := by rw [hu.vars _ _ hp]; rfl
      cases ss with
      | nil =>
        cases e : c1.unset.contains z with
        | false => rfl
        | true => have := he.under.unset z hv' e; rw [hg rfl z hz hv] at this; cases this
      | cons s' ss =>
        rw [giving] at hz; · exact he.gave z (Bool.and_eq_true _ _ ▸ hz).2 hv'
        · nofun
    · cases ss with
      | nil => exact hn rfl x t ht
      | cons s' ss => rw [giving, he.still x t ht, Bool.and_false]; nofun
theorem no_more {rest : List JS} {go : Go L} {bm} (hG : GoOk L K T go) (hk : last ≠ .more → k = done) (hm : go c last rest k = some bm)
    (h : (last.no !rest.isEmpty) ≠ .more) : rest = [] ∧ (last.no !rest.isEmpty) = last ∧ bm = L.empty := by
  cases rest with
  | cons => exact absurd rfl h
  | nil =>
    have hl : last ≠ .more := h
    refine ⟨rfl, rfl, ?_⟩
    have := hG.nil hm; rw [hk hl] at this; cases this; rfl
/-- What `P` says of code is so where the block it is in ended, whether or not its variables are gone then. -/
def After (σ : Env V) (P : Ctl V → Prop) : Ctl V → Prop
  | .ret v => P (.ret v)
  | .cont σ1 => ∀ σ2, (σ2 = σ1 ∨ σ2 = Flow.Body.pop σ σ1) → P (.cont σ2)
  | .val v σ1 => ∀ σ2, (σ2 = σ1 ∨ σ2 = Flow.Body.pop σ σ1) → P (.val v σ2)
/-- What is asked of a scope of its own, for the whole and the statements after it to do what they should. -/
theorem scope_ends {s : JS} {rest : List JS} {go : Go L} {bm bd ci o'} (hG : GoOk L K T go) (hA : At L S c0 ρ0 σ0 c ρ σ γ) (hk : last ≠ .more → k = done)
    (hS : ∀ x ∈ sets (s :: rest), x ∈ S) (hkn : ∀ c b, k c = some b → L.Normal b) (hm : go (c.past s) last rest k = some bm) (hf : L.Free (Names γ) bm)
    (hgive : ∀ z, giving1 z s = true → giving z bd = true) (_hci : Under c ci) (hcv : ci.vars = c.vars)
    (hs : Seq K ρ rest (Verification.pop ρ) o o') (E : Ends L T S c0 ρ0 σ0 c last (s :: rest) k Q o) :
    Ends L T (sets1 s) c ρ σ ci (last.no !rest.isEmpty) bd done (After σ (Then (bm = L.empty) L.unit (L.Runs · bm Q) Q)) o' := by
  have hS' : ∀ x ∈ sets1 s, x ∈ S := fun x hx => hS x (by rw [sets]; exact List.mem_append_left _ hx)
  have hS2 : ∀ x ∈ sets rest, x ∈ S := fun x hx => hS x (by rw [sets]; exact List.mem_append_right _ hx)
  have stop : ∀ {la}, (last.no !rest.isEmpty) = la → la ≠ .more → rest = [] ∧ last = la ∧ bm = L.empty := by
    rintro _ rfl h; obtain ⟨a, b, d⟩ := no_more hG hk hm h; exact ⟨a, b.symm, d⟩
  cases o' with
  | ret w =>
    cases hs
    refine fun v hv => ⟨(E v hv).1, fun hl σ1 σ2 _ => ?_⟩
    obtain ⟨_, h1, rfl⟩ := stop hl nofun
    exact (.inl ⟨rfl, (E v hv).2 h1 σ2⟩)
  | cont ρ' =>
    cases hs
    intro σ1 h1
    have E := fun σ2 h2 => E σ2 (hA.since.scope hA.under hA.used hS' h1 h2)
    refine ⟨fun σ2 h2 => (E σ2 h2).1, fun hl σ2 h2 => ?_⟩
    obtain ⟨_, h1, rfl⟩ := stop hl nofun
    exact .inl ⟨rfl, (E σ2 h2).2 h1⟩
  | next ρ' =>
    refine ⟨fun c1 b1 σ1 γ1 h1 hB _ he => ?_, fun x t v w σ1 hl hx hv h1 _ => ?_⟩
    · cases h1
      refine L.run_empty fun σ2 h2 => .inr ⟨.inl rfl, ?_⟩
      have hgave : ∀ x y t w, c.vars.lookup x = some (y, t) → giving1 x s = true → ρ'.lookup x = some w → ∃ v, σ1.lookup y = some v ∧ L.Same t w v := by
        intro x y t w a b d
        have a' := hB.under.vars _ _ a
        obtain ⟨v, e1, e2⟩ := hB.state.vars x y t w a' (he.gave x (hgive x b) (by rw [hcv, a]; rfl)) d
        exact ⟨v, by rw [hB.ghost.look a'] at e1; exact e1, e2⟩
      have hP : At L S c0 ρ0 σ0 (c.past s) (Verification.pop ρ ρ') σ2 γ :=
        ⟨ghost_past hA.ghost hB.since (fun _ h => h) hgave h2, hA.since.scope hA.under hA.used hS' hB.since h2, hA.under.trans past_under, hA.used⟩
      refine hG.does hP hk hS2 hkn hm hf hs (E.rest past_under ?_ ?_)
      · intro _ z hz hv
        rw [Bool.eq_false_iff]; intro h
        have := (List.mem_filter.1 (List.contains_iff_mem.1 h)).2
        simp [hz, hv] at this
      · rintro rfl x t rfl
        cases e : giving1 x s with
        | false => rfl
        | true => have := he.still x t rfl; rw [hgive x e] at this; cases this
    · intro σ2 h2
      obtain ⟨rfl, h5, rfl⟩ := stop hl nofun
      cases hs
      refine .inl ⟨rfl, E.2 x t v w σ2 h5 (fun u hu => hx u ?_) hv (hA.since.scope hA.under hA.used hS' h1 h2) nofun⟩
      obtain ⟨p1, _, p3⟩ := jpop h1.ext h1.once
      rw [← p3 x (by rw [← p1]; exact in_vnames.2 (by rw [hu]; rfl))]; exact hu
theorem At.declare (hA : At L S c0 ρ0 σ0 c ρ σ γ) (hx : c.vars.lookup x = none) (hS : x ∈ ρ0.map (·.1) → x ∈ S) (hl : ∀ z, z ≠ x → ρ'.lookup z = ρ.lookup z)
    (hn : (ρ'.map (·.1)).Nodup) (he : ∃ E, ρ'.map (·.1) = E ++ ρ.map (·.1)) {U : List String} (hU : ∀ z, z ≠ x → (U.contains z = true ↔ c.unset.contains z = true))
    (hv : U.contains x = false → ∀ w, ρ'.lookup x = some w → L.Same t w v) :
    At L S c0 ρ0 σ0 { (c.declare x t).1 with unset := U } ρ' (((c.declare x t).2, v) :: σ) γ := by
  have hs := hA.state
  have fr : (c.declare x t).2 ∉ c.taken := hs.free _ _
  have h0 : c0.vars.lookup x = none := by
    cases e : c0.vars.lookup x with
    | none => rfl
    | some p => rw [hA.under.vars _ _ e] at hx; cases hx
  refine ⟨⟨(state_declare hs hx hl hn (fun z hz h => (hU z hz).2 h) hv (fun z hz h => (hU z hz).1 h)).congr fun z => ?_, fun y hy => ?_⟩, ?_, ?_, hA.used⟩
  · by_cases hz : z = (c.declare x t).2
    · subst hz; rw [look_cons_eq, look_app fun h => fr (hA.ghost.clear _ h).1, look_cons_eq]
    · rw [look_cons_ne hz, lookup_append, lookup_append, look_cons_ne hz]
  · have := hA.ghost.clear y hy
    refine ⟨.tail _ this.1, fun z t' h => ?_⟩
    by_cases hz : z = x
    · subst hz; have h : List.lookup z ((z, (c.declare z t).2, t) :: c.vars) = _ := h
      rw [look_cons_eq] at h; cases h; exact fr this.1
    · have h : List.lookup z ((x, (c.declare x t).2, t) :: c.vars) = _ := h
      rw [look_cons_ne hz] at h; exact this.2 z t' h
  · refine .own (.grow (new := [_]) hA.since ?_ hA.used) hS hn he hl h0
    intro y hy h; simp only [Names, List.map_cons, List.map_nil, List.mem_singleton] at hy; subst hy
    exact fr (hA.under.taken _ h)
  · refine hA.under.trans ⟨fun z p h => ?_, fun _ h => .tail _ h, fun z hz h => ?_, fun z y t' h h' => ?_⟩
    · have : z ≠ x := fun e => by subst e; rw [hx] at h; cases h
      exact (look_cons_ne this).trans h
    · exact (hU z fun e => by subst e; rw [hx] at hz; cases hz).1 h
    · by_cases hz : z = x
      · subst hz; have h : List.lookup z ((z, (c.declare z t).2, t) :: c.vars) = _ := h
        rw [look_cons_eq] at h; cases h; exact fr
      · have h : List.lookup z ((x, (c.declare x t).2, t) :: c.vars) = _ := h
        rw [look_cons_ne hz, h'] at h; cases h
variable {r : Rec L} {go : Go L} {rest : List JS}
theorem stConst_normal (hG : GoOk L K T go) (hk : ∀ c b, k c = some b → L.Normal b) {e} (h : stConst r go c last x t e rest k = some b) : L.Normal b := by
  simp only [stConst, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨_, _, _, h, rfl⟩ := h; exact L.normal_letE (hG.normal hk h)
/-- (The value is told where more of the proved tree's variables are there, `ρ1`, than the statements after it have.) -/
theorem stConst_ok (hr : Good L K r) (hG : GoOk L K T go) (hA : At L S c0 ρ0 σ0 c ρ σ γ) (hA1 : At L S c0 ρ0 σ0 c ρ1 σ γ) (hk : last ≠ .more → k = done) (hS : ∀ x ∈ sets rest, x ∈ S)
    (hkn : ∀ c b, k c = some b → L.Normal b) {e} (h : stConst r go c last x t e rest k = some b) (hf : L.Free (Names γ) b)
    (hx : c.vars.lookup x = none) (hS' : x ∈ ρ0.map (·.1) → x ∈ S) (hl : ∀ z, z ≠ x → ρ'.lookup z = ρ.lookup z) (hl' : ∀ u, ρ'.lookup x = some u → u = w)
    (hn : (ρ'.map (·.1)).Nodup) (he : ∃ E, ρ'.map (·.1) = E ++ ρ.map (·.1)) (hw : DEv K ρ1 e w) (hd : DSs K ρ' rest o)
    (E : Ends L T S c0 ρ0 σ0 (c.declare x t).1 last rest k Q o) : L.Runs σ b Q := by
  simp only [stConst, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨s, hs, bm, hm, rfl⟩ := h
  obtain ⟨f1, f2⟩ := L.free_letE hf
  refine L.run_letE (hG.normal hkn hm) hA.state.fresh (ghost_ev hA1.ghost hr hs f1 hw) fun v sv => hG.does ?_ hk hS hkn hm f2 hd E
  refine hA.declare (U := c.unset.filter (· != x)) hx hS' hl hn he (fun z hz => ?_) fun _ u hu => hl' u hu ▸ sv
  simp [hz]
theorem stLater_normal (hG : GoOk L K T go) (hk : ∀ c b, k c = some b → L.Normal b) (h : stLater go c last x t rest k = some b) : L.Normal b := by
  simp only [stLater, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨_, h, rfl⟩ := h; exact L.normal_letN (hG.normal hk h)
theorem stLater_ok (hG : GoOk L K T go) (hA : At L S c0 ρ0 σ0 c ρ σ γ) (hk : last ≠ .more → k = done) (hS : ∀ x ∈ sets rest, x ∈ S)
    (hkn : ∀ c b, k c = some b → L.Normal b) (h : stLater go c last x t rest k = some b) (hf : L.Free (Names γ) b)
    (hx : c.vars.lookup x = none) (hS' : x ∈ ρ0.map (·.1) → x ∈ S) (hl : ∀ z, z ≠ x → ρ'.lookup z = ρ.lookup z)
    (hn : (ρ'.map (·.1)).Nodup) (he : ∃ E, ρ'.map (·.1) = E ++ ρ.map (·.1)) (hd : DSs K ρ' rest o)
    (E : ∀ c', Under c c' → (∀ z, z ≠ x → c'.vars.lookup z = c.vars.lookup z) → Ends L T S c0 ρ0 σ0 c' last rest k Q o) : L.Runs σ b Q := by
  simp only [stLater, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨bm, hm, rfl⟩ := h
  have f2 := L.free_letN hf
  have hD : At L S c0 ρ0 σ0 { (c.declare x t).1 with unset := x :: (c.declare x t).1.unset } ρ' (((c.declare x t).2, L.hole) :: σ) γ :=
    hA.declare hx hS' hl hn he (fun z hz => by simp [hz, Cx.declare, Cx.forget]) fun h => by simp at h
  refine L.run_letN (hG.normal hkn hm) hA.state.fresh (hG.does hD hk hS hkn hm f2 hd (E _ ?_ fun z hz => look_cons_ne hz))
  have hD' := (At.start hA.ghost).declare (S := x :: S) (ρ' := ρ') (t := t) (v := L.hole) (U := x :: (c.declare x t).1.unset) hx (fun _ => .head _) hl hn he (fun z hz => by simp [hz, Cx.declare, Cx.forget]) fun h => by simp at h
  exact hD'.under
theorem stSet_normal (hG : GoOk L K T go) (hk : ∀ c b, k c = some b → L.Normal b) {e} (h : stSet r go c last x e rest k = some b) : L.Normal b := by
  unfold stSet at h; split at h
  · split at h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨_, _, rfl⟩ := h; exact L.normal_value
    · cases h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨_, _, _, h, rfl⟩ := h; exact L.normal_assign (hG.normal hk h)
  · cases h
theorem stSet_ok (hr : Good L K r) (hG : GoOk L K T go) (hA : At L S c0 ρ0 σ0 c ρ σ γ) (hk : last ≠ .more → k = done) {e} (hS : ∀ z ∈ sets (.set x e :: rest), z ∈ S)
    (hkn : ∀ c b, k c = some b → L.Normal b) (h : stSet r go c last x e rest k = some b) (hf : L.Free (Names γ) b)
    (hw : DEv K ρ e w) (hd : DSs K (ρ.set x w) rest o) (E : Ends L T S c0 ρ0 σ0 c last (.set x e :: rest) k Q o) : L.Runs σ b Q := by
  have hxS : x ∈ S := hS x (by simp [sets, sets1])
  have hS2 : ∀ x ∈ sets rest, x ∈ S := fun x hx => hS x (by rw [sets]; exact List.mem_append_right _ hx)
  unfold stSet at h; split at h
  · rename_i t hg hx
    split at h
    case isFalse => cases h
    rename_i htail
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨s, hs, rfl⟩ := h
    split at hg <;> try cases hg
    rename_i hrest; have hrest := List.isEmpty_iff.1 hrest; subst hrest
    have hl : last = .gives x t := by
      unfold Tail.gave at hg; split at hg
      · split at hg <;> cases hg; rename_i e; rw [e]
      · cases hg
    have hf := L.free_value hf
    cases hd
    refine L.run_value htail (ghost_ev hA.ghost hr hs hf hw) fun v sv => E.2 x t v w σ hl (fun u hu => ?_) sv ?_ (by simp)
    · rw [jset_look, ite_eq_left rfl] at hu
      cases hl : ρ.lookup x with
      | none => rw [hl] at hu; cases hu
      | some => rw [hl] at hu; cases hu; rfl
    · refine hA.since.own (x := x) (fun _ => hxS) (by rw [jset_names]; exact hA.state.once) ⟨[], by rw [jset_names]; rfl⟩ (fun z hz => by rw [jset_look, ite_eq_right hz]) ?_
      cases e : c0.vars.lookup x with
      | none => rfl
      | some p => rw [hA.under.vars _ _ e] at hx; cases hx
  · rename_i y t hg hx
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨s, hs, bm, hm, rfl⟩ := h
    obtain ⟨f1, f2⟩ := L.free_assign hf
    have hb := hA.state.bound _ _ _ hx; rw [hA.ghost.look hx] at hb
    have hyγ : y ∉ γ.map (·.1) := fun h => (hA.ghost.clear y h).2 x t hx
    have hu : Under c (c.forget x) := ⟨fun _ _ h => h, fun _ h => h, fun z _ h => List.contains_iff_mem.2 (List.mem_filter.1 (List.contains_iff_mem.1 h)).1,
      fun _ _ _ h h' => by rw [show c.vars.lookup _ = _ from h] at h'; cases h'⟩
    have hA' : ∀ v, L.Same t w v → At L S c0 ρ0 σ0 (c.forget x) (ρ.set x w) (Flow.Body.set σ y v) γ := fun v sv => by
      refine ⟨⟨(state_set hA.state hx sv).congr fun z => ?_, hA.ghost.clear⟩, hA.since.set hA.under hA.ghost hA.used hx hxS sv, hA.under.trans hu, hA.used⟩
      rw [set_look, lookup_append, set_look, look_app hyγ]
      by_cases hz : z = y
      · subst hz; rw [look_none hyγ]; simp
      · simp only [ite_eq_right hz, lookup_append]
    have hR : ¬ L.R y := fun h => by have := hA.state.bound _ _ _ hx; rw [(hA.state.reserved y h).2] at this; cases this
    refine L.run_assign (hG.normal hkn hm) hR (ghost_ev hA.ghost hr hs f1 hw) hb fun v sv => hG.does (hA' v sv) hk hS2 hkn hm f2 hd (E.rest hu ?_ ?_)
    · intro _ z hz _
      simp only [giving1, beq_iff_eq] at hz; subst hz
      rw [Bool.eq_false_iff]; intro h
      have := (List.mem_filter.1 (List.contains_iff_mem.1 h)).2; simp at this
    · rintro rfl z t' rfl
      rw [giving1, beq_eq_false_iff_ne]; rintro rfl
      simp [Tail.gave] at hg
  · cases h
theorem not_has (h : c.has x = false) : c.vars.lookup x = none ∧ c.unset.contains x = false := by
  unfold Cx.has at h; simp only [Bool.or_eq_false_iff] at h
  refine ⟨?_, h.2⟩
  cases e : c.vars.lookup x with
  | none => rfl
  | some => rw [e] at h; cases h.1
theorem At.fresh (hA : At L S c0 ρ0 σ0 c ρ σ γ) (h : c.has x = false) : x ∉ ρ.map (·.1) := fun hm => by
  rw [hA.state.only x hm] at h; cases h
/-- The proved tree has a new variable. -/
theorem At.new (hA : At L S c0 ρ0 σ0 c ρ σ γ) (h : c.has x = false) : (((x, w) :: ρ).map (·.1)).Nodup ∧ (∃ E, ((x, w) :: ρ).map (·.1) = E ++ ρ.map (·.1)) ∧
    (x ∈ ρ0.map (·.1) → x ∈ S) :=
  ⟨List.nodup_cons.2 ⟨hA.fresh h, hA.state.once⟩, ⟨[x], rfl⟩, fun hm => absurd (hA.since.vars_mem hm) (hA.fresh h)⟩
theorem declare_under (hA : At L S c0 ρ0 σ0 c ρ σ γ) (hv : c.vars.lookup x = none) : Under c (c.declare x t).1 := by
  have fr : (c.declare x t).2 ∉ c.taken := hA.state.free _ _
  refine ⟨fun z p h => ?_, fun _ h => .tail _ h, fun z _ h => List.contains_iff_mem.2 (List.mem_filter.1 (List.contains_iff_mem.1 h)).1, fun z y t' h h' => ?_⟩
  · have : z ≠ x := fun e => by subst e; rw [hv] at h; cases h
    exact (look_cons_ne this).trans h
  · by_cases hz : z = x
    · subst hz; have h : List.lookup z ((z, (c.declare z t).2, t) :: c.vars) = _ := h
      rw [look_cons_eq] at h; cases h; exact fr
    · have h : List.lookup z ((x, (c.declare x t).2, t) :: c.vars) = _ := h
      rw [look_cons_ne hz, h'] at h; cases h
/-- Its declarations stay where the rest is run. -/
theorem stBlock_ok (hG : GoOk L K T go) (hA : At L S c0 ρ0 σ0 c ρ σ γ) (hk : last ≠ .more → k = done) {bd} (hS : ∀ x ∈ sets (.block bd :: rest), x ∈ S)
    (hkn : ∀ c b, k c = some b → L.Normal b) {a bm} (ha : go c (last.no !rest.isEmpty) bd done = some a) (hm : go (c.past (.block bd)) last rest k = some bm)
    (hf : L.Free (Names γ) (L.seq a bm)) (hd : DSs K ρ bd o') (hs : Seq K ρ rest (Verification.pop ρ) o o') (E : Ends L T S c0 ρ0 σ0 c last (.block bd :: rest) k Q o) :
    L.Runs σ (L.seq a bm) Q := by
  obtain ⟨f1, f2⟩ := L.free_seq hf
  refine L.run_seq (hG.normal hkn hm) (L.run_mono (fun r h => ?_) (hG.does (.start hA.ghost) (fun _ => rfl) (S := sets1 (.block bd)) (fun x hx => by simpa only [sets1] using hx) done_normal ha f1 hd
    (scope_ends hG hA hk hS hkn hm f2 (fun z h => by simpa only [giving1] using h) .refl rfl hs E)))
  cases r with
  | ret => exact h
  | cont | val => exact h _ (.inl rfl)
def compound : JS → Bool | .block _ | .ifS .. | .switch .. => true | _ => false
theorem sel_ok {s : JS} (hs : compound s = true) (h : DSs K ρ (s :: ss) o) : ∃ b o', DSel K ρ s b ∧ DSs K ρ b o' ∧ Seq K ρ ss (Verification.pop ρ) o o' := by
  cases h <;> simp [compound] at hs
  · exact ⟨_, .ret _, ‹_›, ‹_›, rfl⟩
  · exact ⟨_, .cont _, ‹_›, ‹_›, rfl⟩
  · exact ⟨_, _, ‹_›, ‹_›, ‹_›⟩

variable {ex : Nat → Rec L} {more : Nat → Go L → Go L}
/-- **What `sts` writes for statements does what they do**, where the expressions and the other statements do. -/
theorem sts_ok (hr : ∀ n, Good L K (ex n)) (hM : ∀ n go, GoOk L K T go → GoOk L K T (more n go)) : ∀ n, GoOk L K T (sts T ex more n)
  | 0 => ⟨fun h => by simp [sts] at h, fun _ h => by simp [sts] at h, fun _ _ _ _ h => by simp [sts] at h⟩
  | n + 1 => by
    have hG := sts_ok hr hM n
    refine ⟨fun h => by simpa only [sts] using h, ?_, ?_⟩
    · intro c last ss k b hk h
      unfold sts at h; split at h
      · exact hk _ _ h
      · split at h; · cases h
        exact stConst_normal hG hk h
      · split at h; · cases h
        exact stLater_normal hG hk h
      · exact stSet_normal hG hk h
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨_, _, rfl⟩ := h; split; · exact L.normal_value
        · exact L.normal_ret
      · cases h; split; · exact L.normal_empty
        · exact L.normal_cont
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨_, h1, _, h2, rfl⟩ := h; exact L.normal_seq (hG.normal done_normal h1) (hG.normal hk h2)
      · exact (hM n _ hG).normal hk h
    · intro S c0 ρ0 σ0 c ρ σ γ last ss k b o Q hA hk hS hkn h hf hd E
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
        exact stConst_ok (hr n) hG hA hA hk (fun x hx => hS x (by simpa [sets, sets1] using hx)) hkn h hf hv n3 (fun z hz => look_cons_ne hz) (fun u hu => by rw [look_cons_eq] at hu; cases hu; rfl) n1 n2 h1 h2
          (E.rest (declare_under hA hv) (fun _ z hz => by simp [giving1] at hz) fun _ _ _ _ => by simp [giving1])
      · split at h; · cases h
        rename_i x t rest hh
        have hh : c.has x = false := by simpa using hh
        cases hd with
        | subRet s | subCont s | subNext s => cases s
        | @decl _ _ _ _ _ h2 =>
        obtain ⟨n1, n2, n3⟩ := hA.new (w := .undef) hh
        exact stLater_ok hG hA hk (fun x hx => hS x (by simpa [sets, sets1] using hx)) hkn h hf (not_has hh).1 n3 (fun z hz => look_cons_ne hz) n1 n2 h2
          fun c' hu _ => E.rest hu (fun _ z hz => by simp [giving1] at hz) fun _ _ _ _ => by simp [giving1]
      · cases hd with
        | subRet s | subCont s | subNext s => cases s
        | set h1 h2 => exact stSet_ok (hr n) hG hA hk hS hkn h hf h1 h2 E
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨x, hx, rfl⟩ := h
        cases hd with
        | subRet s | subCont s | subNext s => cases s
        | ret h1 =>
        split at hf
        · rename_i hl
          rw [ite_eq_left hl]
          exact L.run_value hl.1 (ghost_ev hA.ghost (hr n) hx (L.free_value hf) h1) fun v sv => (E v sv).2 hl.2 σ
        · rename_i hl
          rw [ite_eq_right hl]
          exact L.run_ret (ghost_ev hA.ghost (hr n) hx (L.free_ret hf) h1) fun v sv => (E v sv).1
      · cases h
        cases hd with
        | subRet s | subCont s | subNext s => cases s
        | cont =>
        have := E σ hA.since
        split
        · rename_i hl; exact L.run_empty (this.2 hl)
        · exact L.run_cont this.1
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨a, h1, bm, h2, rfl⟩ := h
        obtain ⟨bd, o', sel, d1, d2⟩ := sel_ok rfl hd
        cases sel
        exact stBlock_ok hG hA hk hS hkn h1 h2 hf d1 d2 E
      · exact (hM n _ hG).does hA hk hS hkn h hf hd E
end Leanto.Backend.Body
