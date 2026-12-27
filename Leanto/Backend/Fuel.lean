/-!
# With enough fuel

The models of the languages run with fuel. What they give with some they give with more (`Le`), and what code gives is what it gives with
enough (`Gives`). These are the facts about the two that no language has a say in.
-/
namespace Leanto.Backend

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
theorem more_fuel {α} {f : Nat → Option α} (h : ∀ n, Le (f n) (f (n + 1))) {n m} (hn : n ≤ m) : Le (f n) (f m) := by
  induction hn with
  | refl => exact .refl _
  | step _ ih => exact fun v e => h _ v (ih v e)

/-- `f` gives `r`, with enough fuel. -/
def Gives {α} (f : Nat → Option α) (r : α) : Prop := ∃ n, ∀ m, n ≤ m → f m = some r
theorem Gives.succ {α} {f g : Nat → Option α} {r} (h : Gives f r) (e : ∀ n, g (n + 1) = f n) : Gives g r := by
  obtain ⟨n, h⟩ := h
  refine ⟨n + 1, fun m hm => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [e]; exact h m (by omega)
theorem Gives.const {α} {a : Option α} {r} (h : a = some r) : Gives (fun _ => a) r := ⟨0, fun _ _ => h⟩
theorem Gives.bind {α β} {f : Nat → Option α} {k : Nat → α → Option β} {v r} (h : Gives f v) (hk : Gives (k · v) r) :
    Gives (fun n => (f n).bind (k n)) r := by
  obtain ⟨n, h⟩ := h; obtain ⟨m, hk⟩ := hk
  exact ⟨max n m, fun i hi => by have h := h i (by omega); dsimp only; rw [h]; exact hk i (by omega)⟩
theorem Gives.map {α β} {f : Nat → Option α} {k : α → β} {v} (h : Gives f v) : Gives (fun n => (f n).map k) (k v) :=
  h.imp fun _ h m hm => by have h := h m hm; dsimp only; rw [h]; rfl
/-- What is done with how code ends. -/
theorem Gives.then {α β} {f : Nat → Option α} {k : Nat → Option α → Option β} {v r} (h : Gives f v) (hk : Gives (k · (some v)) r) :
    Gives (fun n => k n (f n)) r := by
  obtain ⟨n, h⟩ := h; obtain ⟨m, hk⟩ := hk
  exact ⟨max n m, fun i hi => by have h := h i (by omega); dsimp only; rw [h]; exact hk i (by omega)⟩
/-- Once is enough. -/
theorem once_gives {α} {f : Nat → Option α} (h : ∀ n, Le (f n) (f (n + 1))) {n r} (e : f n = some r) : Gives f r :=
  ⟨n, fun _ hm => more_fuel h hm r e⟩

end Leanto.Backend
