import Leanto.Backend.Check.Same
import Leanto.Backend.Branch
/-!
# The cases of a `switch`

Cases that do the same are written together, for every language. What a case does is a `β`, for a language can say more of it than its
statements; `same`: whether two do the same.
-/
namespace Leanto.Backend.Flow
open Leanto.Verification Leanto.Backend.Tree

section
variable {β : Type} (same : β → β → Bool)
/-- What is done for `n`; `d`: where no case is for it. -/
def chosen (n : String) (d : β) : List (List String × β) → β
  | [] => d
  | (ns, b) :: as => if ns.contains n then b else chosen n d as
/-- One step of `merge`. -/
def mergeOne (gs : List (List String × β)) (a : List String × β) : List (List String × β) :=
  if gs.any (fun g => same g.2 a.2) then gs.map fun g => if same g.2 a.2 then (g.1 ++ a.1, g.2) else g else gs ++ [a]
/-- Cases that do the same are written together. -/
def merge (as : List (List String × β)) : List (List String × β) := as.foldl (mergeOne same) []
/-- The same, but for what is written alike. -/
def Alike (a b : β) : Prop := a = b ∨ same a b = true
end

variable {β : Type} {same : β → β → Bool} {n : String} {d : β} {a : List String × β} {as gs bs : List (List String × β)}

theorem chosen_cons : chosen n d (a :: as) = if a.1.contains n then a.2 else chosen n d as := rfl
theorem chosen_app (h : as.any (·.1.contains n) = true) : chosen n d (as ++ bs) = chosen n d as := by
  induction as with
  | nil => cases h
  | cons a as ih =>
    rw [List.cons_append, chosen_cons, chosen_cons]; split; rfl
    rename_i hn; rw [List.any_cons, Bool.or_eq_true] at h; exact ih (h.resolve_left hn)
theorem chosen_skip (h : as.any (·.1.contains n) = false) : chosen n d (as ++ bs) = chosen n d bs := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    rw [List.cons_append, chosen_cons, h.1, ih h.2]; rfl
theorem chosen_out (h : as.any (·.1.contains n) = false) : chosen n d as = d := by rw [← List.append_nil as, chosen_skip h]; rfl
theorem chosen_in : chosen n d as = d ∨ ∃ a ∈ as, chosen n d as = a.2 := by
  induction as with
  | nil => exact .inl rfl
  | cons a as ih =>
    rw [chosen_cons]; split
    · exact .inr ⟨a, .head _, rfl⟩
    · exact ih.imp id fun ⟨b, h, e⟩ => ⟨b, .tail _ h, e⟩

/-- Each case is of one name, and no two of one. -/
def Single (as : List (List String × β)) : Prop := (as.map (·.1)).Nodup ∧ ∀ a ∈ as, ∃ k, a.1 = [k]
theorem Single.tail (h : Single (a :: as)) : Single as := ⟨(List.nodup_cons.1 h.1).2, fun a h' => h.2 a (.tail _ h')⟩
theorem Single.rest (h : Single (a :: as)) (hs : a.1.contains n = true) : as.any (·.1.contains n) = false := by
  rw [List.any_eq_false]; intro b hb hc
  obtain ⟨k, e⟩ := h.2 a (.head _); obtain ⟨k', e'⟩ := h.2 b (.tail _ hb)
  rw [e] at hs; rw [e'] at hc; simp at hs hc; subst hs hc
  exact (List.nodup_cons.1 h.1).1 (List.mem_map.2 ⟨b, hb, e'.trans e.symm⟩)
theorem Single.filter (h : Single as) (p) : Single (as.filter p) := ⟨h.1.sublist (List.filter_sublist.map _), fun a ha => h.2 a (List.mem_filter.1 ha).1⟩
theorem Single.of {γ} {cs : List (String × γ)} (hn : (cs.map (·.1)).Nodup) (h : as.map (·.1) = cs.map (fun p => [p.1])) : Single as := by
  refine ⟨?_, fun a ha => ?_⟩
  · rw [h, show (fun p : String × γ => [p.1]) = (fun n => [n]) ∘ (·.1) from rfl, ← List.map_map]
    exact List.Pairwise.map _ (fun _ _ h h' => h (by simpa using h')) hn
  · have := List.mem_map_of_mem (f := (·.1)) ha; rw [h] at this
    obtain ⟨p, _, e⟩ := List.mem_map.1 this; exact ⟨p.1, e.symm⟩

/-- Leaving out the cases that do what the default does. -/
theorem chosen_filter : ∀ {as : List (List String × β)}, Single as → Alike same (chosen n d as) (chosen n d (as.filter fun a => !same a.2 d))
  | [], _ => .inl rfl
  | a :: as, h => by
    have ih := chosen_filter h.tail
    rw [chosen_cons, List.filter_cons]; split
    · rename_i hc; split
      · rw [chosen_cons, ite_eq_left hc]; exact .inl rfl
      · rename_i hg
        rw [chosen_out (by
          have := h.rest hc; rw [List.any_eq_false] at this ⊢
          exact fun b hb => this b (List.mem_filter.1 hb).1)]
        exact .inr (by simpa using hg)
    · rename_i hc; split
      · rw [chosen_cons, ite_eq_right hc]; exact ih
      · exact ih
/-- A case for something else changes nothing. -/
theorem merge_other (h : a.1.contains n = false) : chosen n d (mergeOne same gs a) = chosen n d gs ∧ (mergeOne same gs a).any (·.1.contains n) = gs.any (·.1.contains n) := by
  have e : ∀ {ns : List String}, (ns ++ a.1).contains n = ns.contains n := fun {ns} => by
    rw [List.contains_eq_any_beq, List.any_append, ← List.contains_eq_any_beq, ← List.contains_eq_any_beq, h, Bool.or_false]
  unfold mergeOne; split
  · rename_i hs; clear hs
    induction gs with
    | nil => exact ⟨rfl, rfl⟩
    | cons g gs ih =>
      rw [List.map_cons, List.any_cons, List.any_cons, chosen_cons, chosen_cons, ih.1, ih.2]
      split <;> simp only [e, and_self]
  · refine ⟨?_, by rw [List.any_append, List.any_cons, h]; simp⟩
    cases hg : gs.any (·.1.contains n) with
    | true => exact chosen_app hg
    | false => rw [chosen_skip hg, chosen_out hg, chosen_cons, h]; rfl
theorem merge_done : ∀ {as gs : List (List String × β)}, as.any (·.1.contains n) = false → chosen n d (as.foldl (mergeOne same) gs) = chosen n d gs
  | [], _, _ => rfl
  | a :: as, gs, h => by
    rw [List.any_cons, Bool.or_eq_false_iff] at h
    rw [List.foldl_cons, merge_done h.2, (merge_other h.1).1]
theorem merge_this (h : a.1.contains n = true) : ∀ {gs : List (List String × β)}, gs.any (·.1.contains n) = false → Alike same (chosen n d (mergeOne same gs a)) a.2 := by
  intro gs hn
  unfold mergeOne; split
  · rename_i hg
    induction gs with
    | nil => cases hg
    | cons g gs ih =>
      simp only [List.any_cons, Bool.or_eq_false_iff] at hn
      rw [List.map_cons, chosen_cons]
      cases hs : same g.2 a.2 with
      | true =>
        have : (g.1 ++ a.1).contains n = true := by rw [List.contains_eq_any_beq, List.any_append, ← List.contains_eq_any_beq, ← List.contains_eq_any_beq, h, Bool.or_true]
        simp only [ite_true, this]; exact .inr hs
      | false =>
        simp only [Bool.false_eq_true, ite_false, hn.1]
        exact ih hn.2 (by simpa [hs] using hg)
  · rw [chosen_skip hn, chosen_cons, h]; exact .inl rfl
theorem merge_from : ∀ {as gs : List (List String × β)}, Single as → gs.any (·.1.contains n) = false → Alike same (chosen n d (as.foldl (mergeOne same) gs)) (chosen n d as)
  | [], gs, _, hg => .inl (chosen_out hg)
  | a :: as, gs, h, hg => by
    rw [List.foldl_cons, chosen_cons]
    cases hc : a.1.contains n with
    | false => exact merge_from h.tail ((merge_other (d := d) hc).2.trans hg)
    | true => rw [merge_done (h.rest hc)]; exact merge_this hc hg
theorem chosen_merge (h : Single as) : Alike same (chosen n d (merge same as)) (chosen n d as) := merge_from h rfl
theorem merge_mem : ∀ {as gs : List (List String × β)}, ∀ g ∈ as.foldl (mergeOne same) gs, ∀ n ∈ g.1, (∃ g ∈ gs, n ∈ g.1) ∨ ∃ a ∈ as, n ∈ a.1 := by
  intro as
  induction as with
  | nil => exact fun g hg n hn => .inl ⟨g, hg, hn⟩
  | cons a as ih =>
    intro gs g hg n hn
    rcases ih g hg n hn with ⟨g', h1, h2⟩ | ⟨b, h1, h2⟩
    · unfold mergeOne at h1; split at h1
      · obtain ⟨g0, h3, rfl⟩ := List.mem_map.1 h1
        split at h2
        · rcases List.mem_append.1 h2 with h2 | h2; exact .inl ⟨g0, h3, h2⟩; exact .inr ⟨a, .head _, h2⟩
        · exact .inl ⟨g0, h3, h2⟩
      · rcases List.mem_append.1 h1 with h1 | h1
        · exact .inl ⟨g', h1, h2⟩
        · simp at h1; subst h1; exact .inr ⟨g', .head _, h2⟩
    · exact .inr ⟨b, .tail _ h1, h2⟩

/-- The arms, each made from its case. -/
theorem arms_ok {γ} {F : String × γ → Option (List String × β)} (hF : ∀ p a, F p = some a → a.1 = [p.1]) : ∀ {cs : List (String × γ)} {as}, cs.mapM F = some as →
    as.map (·.1) = cs.map (fun p => [p.1]) ∧ (∀ b, cs.lookup n = some b → ∃ a, F (n, b) = some a ∧ chosen n d as = a.2) ∧ (cs.lookup n = none → chosen n d as = d)
  | [], as, h => by cases h; exact ⟨rfl, nofun, fun _ => rfl⟩
  | (k, b) :: cs, as, h => by
    rw [List.mapM_cons] at h
    obtain ⟨a, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨as, h2, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    obtain ⟨i1, i2, i3⟩ := arms_ok hF h2
    have ha := hF _ _ h1
    refine ⟨by rw [List.map_cons, List.map_cons, i1, ha], ?_, ?_⟩
    · intro b' hb
      rw [chosen_cons, ha]
      by_cases e : n = k
      · subst e; rw [look_cons_eq] at hb; cases hb
        exact ⟨a, h1, by simp⟩
      · rw [look_cons_ne e] at hb
        obtain ⟨a', x1, x2⟩ := i2 b' hb
        exact ⟨a', x1, by simpa [e] using x2⟩
    · intro hb
      by_cases e : n = k
      · subst e; rw [look_cons_eq] at hb; cases hb
      · rw [look_cons_ne e] at hb
        rw [chosen_cons, ha]; simpa [e] using i3 hb

end Leanto.Backend.Flow
