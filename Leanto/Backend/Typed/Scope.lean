import Leanto.Backend.Known
/-!
# Block-scoped environments for typed backends

Operations and lemmas on `Env V := List (String × V)` shared by the typed backends (Go, Rust):
extending an environment with fresh names (`More`) and popping a block's declarations (`pop`).
-/
namespace Leanto.Backend.Typed
open Leanto.Backend.Tree

abbrev Env (V : Type) := List (String × V)

/-- `σ'` is `σ` with more variables, whose names aren't in `l`. -/
def More {V} (l : List String) (σ σ' : Env V) : Prop :=
  ∃ new : Env V, σ' = new ++ σ ∧ ∀ y ∈ new.map (·.1), y ∉ l

/-- What is left of `σ'` where a block ends that began in `σ`. -/
def pop {V} (σ σ' : Env V) : Env V := σ'.drop (σ'.length - σ.length)

section
variable {V : Type} {l l' : List String} {σ σ' σ'' : Env V}

theorem More.refl (σ : Env V) : More l σ σ := ⟨[], rfl, by simp⟩

theorem More.trans (h : More l σ σ') (h' : More l' σ' σ'') (hl : ∀ y ∈ l, y ∈ l') : More l σ σ'' := by
  obtain ⟨a, rfl, ha⟩ := h; obtain ⟨b, rfl, hb⟩ := h'
  refine ⟨b ++ a, by simp, fun y hy => ?_⟩
  rw [List.map_append] at hy
  rcases List.mem_append.1 hy with hy | hy
  · exact fun h => hb y hy (hl y h)
  · exact ha y hy

theorem More.less (h : More l' σ σ') (hl : ∀ y ∈ l, y ∈ l') : More l σ σ' :=
  h.imp fun _ h => ⟨h.1, fun y hy hm => h.2 y hy (hl y hm)⟩

theorem More.lookup (h : More l σ σ') {y} (hy : y ∈ l) : σ'.lookup y = σ.lookup y := by
  obtain ⟨new, rfl, hn⟩ := h
  have : new.lookup y = none := by
    rw [List.lookup_eq_none_iff]; intro p hp
    exact bne_iff_ne.2 fun e => hn p.1 (List.mem_map_of_mem hp) (e ▸ hy)
  rw [List.lookup_append, this]; rfl

theorem pop_names {A : List String} (h : σ'.map (·.1) = A ++ σ.map (·.1)) : (pop σ σ').map (·.1) = σ.map (·.1) := by
  have hl := congrArg List.length h
  simp only [List.length_append, List.length_map] at hl
  rw [pop, List.map_drop, h, show σ'.length - σ.length = A.length by omega, List.drop_left]

theorem pop_look {A : List String} (h : σ'.map (·.1) = A ++ σ.map (·.1)) {z} (hz : z ∉ A) : (pop σ σ').lookup z = σ'.lookup z := by
  obtain ⟨new, old, rfl, h1, h2⟩ := List.map_eq_append_iff.1 h
  have hl : old.length = σ.length := by simpa using congrArg List.length h2
  rw [show pop σ (new ++ old) = old by simp [pop, hl], look_app (by rw [h1]; exact hz)]

end
end Leanto.Backend.Typed
