import Leanto.Backend.Rust.RustData
import Leanto.Backend.Typed.State
/-!
# What is known where an expression is

`State`: the variables of the proved tree and of Rust hold the same values, and what a `Cx` says of the constructors of values is
so. `norm` keeps what an expression means, and `learn` what is known.
-/
namespace Leanto.Backend.Rust.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data Kind)
open Leanto.Backend.Tree
open Read Model

attribute [local instance] rustLang

/-! ## The state -/

/-- What `ns` names are the fields of `w`, which constructor `k` made. -/
def Named (W : W) (d : Data) (σ : Model.Env) (k : String) (w : J) (ns : List (String × String)) : Prop :=
  ∀ fs, d.ctors.lookup k = some fs → ∀ f y, ns.lookup f = some y → ∃ u j v, fs.lookup f = some u ∧ part f w = some j ∧ σ.lookup y = some v ∧ Same W u j v

theorem Named.congr {W : W} {d : Data} {σ σ' : Model.Env} {k w ns}
    (h : ∀ f y, ns.lookup f = some y → σ'.lookup y = σ.lookup y) (hn : Named W d σ k w ns) : Named W d σ' k w ns := by
  intro fs hl f y hy
  obtain ⟨u, j, v, a, b, e, g⟩ := hn fs hl f y hy
  exact ⟨u, j, v, a, b, by rw [h f y hy]; exact e, g⟩

/-- Rust's `StateSpec`: reserved names and pattern-matched field bindings. -/
@[reducible] def rustStateSpec : Typed.StateSpec Val (List String) (List (String × String)) where
  reserved := W.reserved
  Named W _ d σ k w ns := Named W d σ k w ns
  called ns := ns.map (·.2)
  named_congr h hn := hn.congr fun _ _ hy => h _ (List.mem_map_of_mem (f := (·.2)) (lookup_mem hy))

abbrev State (W : W) (c : Cx) (ρ : JEnv) (σ : Model.Env) : Prop := Typed.State rustStateSpec W c ρ σ
abbrev Typed (W : Tree.W) := Backend.Tree.Typed Val W

variable [JHost] {W : W} {K : Calls} {c : Cx} {ρ : JEnv} {σ : Model.Env} {t : Ty} {d : Data} {e : JE} {w : J} {v : Val}

/-- What is known of a value's constructor is so. -/
theorem known_ok (hs : State W c ρ σ) (hd : W.data t = some d) (ht : tagged d) (h : Same W t w v) (he : DEv K ρ e w) {k ns}
    (hk : c.known t d e = some (k, ns)) : Is d k w := hs.known_ok hd ht h he hk
theorem tests_ok (hs : State W c ρ σ) {e0 s b} (h : Tests K c ρ e0 s b) :
    ∃ w, DEv K ρ e0 w ∧ ∀ t v d, W.data t = some d → Same W t w v → (∀ t', ty c e0 = some t' → t' = t) → tagged d ∧ (b = true ↔ Is d s w) :=
  hs.tests_ok h
/-- What a name is that a pattern gave a field. -/
theorem named_ok (hs : State W c ρ σ) (hd : W.data t = some d) (he : DEv K ρ e w) {k ns} (hk : c.known t d e = some (k, some ns)) : Named W d σ k w ns :=
  hs.named_ok hd he hk
theorem learn'_ok (hs : State W c ρ σ) {e b} (h : Means K c ρ e (.bool b)) : State W (c.learn' b e) ρ σ :=
  hs.learn'_ok h
theorem learn_ok {e : JE} {c : Cx} {b} (hs : State W c ρ σ) (h : DEv K ρ e (.bool b)) : State W (c.learn b e) ρ σ :=
  hs.learn_ok h

end Leanto.Backend.Rust.Tree
