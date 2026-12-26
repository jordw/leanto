import Leanto.Backend.Go.GoSame
/-!
# More fuel changes nothing

What the model gives with some fuel, it gives with more.
-/
namespace Leanto.Backend.Go.Model
open Check.Read

/-- `b` gives all that `a` does. -/
def Le {α} (a b : Option α) : Prop := ∀ v, a = some v → b = some v
theorem Le.refl {α} (a : Option α) : Le a a := fun _ h => h
theorem Le.none {α} {a : Option α} : Le Option.none a := nofun
theorem Le.bind {α β} {a b : Option α} {f g : α → Option β} (h : Le a b) (h' : ∀ v, Le (f v) (g v)) : Le (a.bind f) (b.bind g) := by
  intro r e; obtain ⟨v, h1, h2⟩ := Option.bind_eq_some_iff.1 e
  rw [h v h1]; exact h' v r h2
theorem Le.map {α β} {a b : Option α} {f : α → β} (h : Le a b) : Le (a.map f) (b.map f) := by
  intro r e; obtain ⟨v, h1, h2⟩ := Option.map_eq_some_iff.1 e
  rw [h v h1]; exact congrArg some h2

/-- One more is enough for all that `n` was. -/
structure Up (M : Module) (n : Nat) : Prop where
  ev : ∀ σ x, Le (eval n M σ x) (eval (n + 1) M σ x)
  evs : ∀ σ xs, Le (evals n M σ xs) (evals (n + 1) M σ xs)
  sts : ∀ σ ss, Le (stmts n M σ ss) (stmts (n + 1) M σ ss)
  st : ∀ σ s, Le (stmt n M σ s) (stmt (n + 1) M σ s)
  lp : ∀ σ b, Le (loop n M σ b) (loop (n + 1) M σ b)
  cl : ∀ f vs, Le (call n M f vs) (call (n + 1) M f vs)
theorem up {M : Module} : ∀ n, Up M n
  | 0 => ⟨fun _ _ => by rw [eval]; exact .none, fun _ _ => by rw [evals]; exact .none, fun _ _ => by rw [stmts]; exact .none, fun _ _ => by rw [stmt]; exact .none,
      fun _ _ => by rw [loop]; exact .none, fun _ _ => by rw [call]; exact .none⟩
  | n + 1 => by
    have ih := up (M := M) n
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro σ x
      rw [eval.eq_def, eval.eq_def (n + 1 + 1)]; dsimp only
      split
      · exact .refl _
      · exact .refl _
      · exact .refl _
      · exact .refl _
      · split
        · split; exact (ih.ev _ _).map; exact .refl _
        · exact (ih.ev _ _).bind fun _ => .refl _
      · refine (ih.ev _ _).bind fun v => ?_
        split
        · split; exact ih.ev _ _; exact .refl _; exact .refl _
        · split
          · split; exact ih.ev _ _; exact .refl _; exact .refl _
          · exact (ih.ev _ _).bind fun _ => .refl _
      · exact (ih.ev _ _).bind fun _ => .refl _
      · exact (ih.ev _ _).bind fun _ => (ih.ev _ _).bind fun _ => .refl _
      · exact (ih.evs _ _).bind fun _ => .refl _
      · exact (ih.ev _ _).bind fun _ => .refl _
      · exact (ih.ev _ _).bind fun _ => .refl _
      · split
        · refine (ih.ev _ _).bind fun _ => ?_
          split
          · split; exact .refl _; exact (Le.refl _).bind fun _ => (ih.cl _ _).bind fun _ => .refl _
          · exact .refl _
        · exact (ih.ev _ _).bind fun _ => (ih.evs _ _).bind fun _ => .refl _
      · split
        · exact (ih.ev _ _).bind fun _ => .refl _
        · refine (ih.evs _ _).bind fun vs => ?_
          split
          · exact .refl _
          · exact .refl _
          · split
            · exact (Le.refl _).bind fun _ => ih.cl _ _
            · exact .refl _
      · exact .refl _
    · intro σ xs
      rw [evals.eq_def, evals.eq_def (n + 1 + 1)]; dsimp only
      split
      · exact .refl _
      · exact (ih.ev _ _).bind fun _ => (ih.evs _ _).map
    · intro σ ss
      rw [stmts.eq_def, stmts.eq_def (n + 1 + 1)]; dsimp only
      split
      · exact .refl _
      · rename_i s ss
        intro r e
        cases h : stmt n M σ s with
        | none => rw [h] at e; cases e
        | some a =>
          rw [h] at e; rw [ih.st _ _ _ h]
          cases a with
          | next => exact ih.sts _ _ _ e
          | ret => exact e
          | cont => exact e
    · intro σ s
      rw [stmt.eq_def, stmt.eq_def (n + 1 + 1)]; dsimp only
      split
      · split; exact .refl _; exact ((ih.ev _ _).bind fun _ => .refl _).map
      · exact .refl _
      · exact ((ih.ev _ _).bind fun _ => .refl _).bind fun _ => .refl _
      · exact ((ih.ev _ _).bind fun _ => .refl _).bind fun _ => .refl _
      · exact ((ih.ev _ _).bind fun _ => .refl _).map
      · exact .refl _
      · exact (ih.sts _ _).map
      · refine (ih.ev _ _).bind fun _ => (Le.refl _).bind fun is => ?_
        split; exact (ih.sts _ _).map; exact (ih.sts _ _).map
      · refine (ih.ev _ _).bind fun _ => ?_
        split; exact (ih.sts _ _).map; exact (ih.sts _ _).map; exact .refl _
      · exact (ih.ev _ _).bind fun _ => (Le.refl _).bind fun _ => (ih.sts _ _).map
      · exact (ih.lp _ _).map
      · exact .refl _
    · intro σ b
      rw [loop.eq_def, loop.eq_def (n + 1 + 1)]; dsimp only
      intro r e
      cases h : stmts n M σ b with
      | none => rw [h] at e; cases e
      | some a =>
        rw [h] at e; rw [ih.sts _ _ _ h]
        cases a with
        | ret => exact e
        | next => exact ih.lp _ _ _ e
        | cont => exact ih.lp _ _ _ e
    · intro f vs
      rw [call.eq_def, call.eq_def (n + 1 + 1)]; dsimp only
      split
      · exact .refl _
      · split
        · exact .refl _
        · rename_i g _ _
          intro r e
          cases h : stmts n M ((g.params.map (·.1)).zip vs).reverse g.body with
          | none => rw [h] at e; cases e
          | some a => rw [h] at e; rw [ih.sts _ _ _ h]; exact e

theorem more_fuel {α} {f : Nat → Option α} (h : ∀ n, Le (f n) (f (n + 1))) {n m} (hn : n ≤ m) : Le (f n) (f m) := by
  induction hn with
  | refl => exact .refl _
  | step _ ih => exact fun v e => h _ v (ih v e)
/-- Once is enough. -/
theorem once_gives {α} {f : Nat → Option α} (h : ∀ n, Le (f n) (f (n + 1))) {n r} (e : f n = some r) : Tree.Gives f r :=
  ⟨n, fun _ hm => more_fuel h hm r e⟩

end Leanto.Backend.Go.Model
