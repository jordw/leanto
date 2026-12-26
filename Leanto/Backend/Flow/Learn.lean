import Leanto.Backend.Known
/-!
# What a test tells
-/
namespace Leanto.Backend.Flow
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS Leanto.Backend.Tree

variable {β : Type} {c : Cx β} {ρ : JEnv}
/-- What a `Cx` says of a whole file. -/
def Cx.fixed (c : Cx β) : Cx β := { c with vars := [], taken := [], unset := [], facts := [], nots := [] }
theorem data_fixed (t : Ty) : (Cx.fixed c).data t = c.data t := by cases t <;> rfl

theorem learn_named : ∀ {e : JE} {c : Cx β} {b}, Cx.fixed (c.learn b e) = Cx.fixed c ∧ (∀ f ∈ c.facts, f ∈ (c.learn b e).facts) ∧ ∀ p t k y, (p, t, k, some y) ∈ (c.learn b e).facts → (p, t, k, some y) ∈ c.facts
  | .and x y, c, b => by
    simp only [Cx.learn]; split
    · obtain ⟨a1, a2, a3⟩ := learn_named (e := y) (c := c.learn true x) (b := true); obtain ⟨b1, b2, b3⟩ := learn_named (e := x) (c := c) (b := true)
      exact ⟨a1.trans b1, fun f h => a2 f (b2 f h), fun p t k y h => b3 _ _ _ _ (a3 _ _ _ _ h)⟩
    · exact ⟨rfl, fun _ h => h, fun _ _ _ _ h => h⟩
  | .or x y, c, b => by
    simp only [Cx.learn]; split
    · exact ⟨rfl, fun _ h => h, fun _ _ _ _ h => h⟩
    · obtain ⟨a1, a2, a3⟩ := learn_named (e := y) (c := c.learn false x) (b := false); obtain ⟨b1, b2, b3⟩ := learn_named (e := x) (c := c) (b := false)
      exact ⟨a1.trans b1, fun f h => a2 f (b2 f h), fun p t k y h => b3 _ _ _ _ (a3 _ _ _ _ h)⟩
  | .not e, c, b => by simp only [Cx.learn]; exact learn_named (e := e)
  | .var _, _, _ | .big .., _, _ | .num .., _, _ | .str _, _, _ | .bool _, _, _ | .null, _, _ | .obj .., _, _
  | .arr _, _, _ | .spread .., _, _ | .mem .., _, _ | .idx .., _, _ | .cond .., _, _ | .call .., _, _
  | .prim .., _, _ | .host .., _, _ | .isNull _, _, _ | .ncmp .., _, _ | .eqs .., _, _ => ⟨rfl, fun _ h => List.mem_append_right _ h, fun _ _ _ _ h => learn'_named h⟩

/-- A path that has a value begins with a variable. -/
theorem root_in : ∀ {p : List String} {w}, look ρ p = some w → ∃ x, p.getLast? = some x ∧ x ∈ ρ.map (·.1)
  | [], _, h => by cases h
  | [x], w, h => ⟨x, rfl, in_vnames.2 (by rw [show ρ.lookup x = some w from h]; rfl)⟩
  | f :: g :: p, w, h => by
    rw [look_cons (by simp)] at h
    obtain ⟨_, h, _⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨x, a, b⟩ := root_in h; exact ⟨x, by rwa [List.getLast?_cons_cons], b⟩
variable [Lang] [JHost] {K : Calls}
theorem learn_knows {P : Ty → J → Prop} : ∀ {e : JE} {c : Cx β} {b}, Kinds c.data P → Knows P c ρ → DEv K ρ e (.bool b) → Knows P (c.learn b e) ρ
  | .and x y, c, b, hk, hs, h => by
    cases b
    · simpa [Cx.learn] using hs
    · cases h with | andT h1 h2 =>
      have e : (c.learn true x).data = c.data := funext fun t => by rw [← data_fixed, learn_named.1, data_fixed]
      simpa [Cx.learn] using learn_knows (by rw [e]; exact hk) (learn_knows hk hs h1) h2
  | .or x y, c, b, hk, hs, h => by
    cases b
    · cases h with | orF h1 h2 =>
      have e : (c.learn false x).data = c.data := funext fun t => by rw [← data_fixed, learn_named.1, data_fixed]
      simpa [Cx.learn] using learn_knows (by rw [e]; exact hk) (learn_knows hk hs h1) h2
    · simpa [Cx.learn] using hs
  | .not e, c, b, hk, hs, h => by
    generalize hj : J.bool b = j at h
    cases h with | not h => cases hj; simpa only [Cx.learn, Bool.not_not] using learn_knows hk hs h
  | .var _, _, _, hk, hs, h | .big .., _, _, hk, hs, h | .num .., _, _, hk, hs, h | .str _, _, _, hk, hs, h | .bool _, _, _, hk, hs, h | .null, _, _, hk, hs, h
  | .obj .., _, _, hk, hs, h | .arr _, _, _, hk, hs, h | .spread .., _, _, hk, hs, h | .mem .., _, _, hk, hs, h | .idx .., _, _, hk, hs, h | .cond .., _, _, hk, hs, h
  | .call .., _, _, hk, hs, h | .prim .., _, _, hk, hs, h | .host .., _, _, hk, hs, h | .isNull _, _, _, hk, hs, h | .ncmp .., _, _, hk, hs, h | .eqs .., _, _, hk, hs, h =>
    hs.learn' hk (norm_means h)

end Leanto.Backend.Flow
