import Specs.ORSet

/-!
# Proofs: the OR-Set is a CRDT with add-wins semantics

Everything reduces to membership: `merge` is a union of hash sets, `remove`
a union with a filter, and `contains` an `any`, and Std's hash set lemmas
describe each by membership (the element type has a lawful `BEq`).
-/

namespace Examples.ORSet
open Std Spec

/-! ## Membership -/

theorem mem_filter_iff {m : HashSet (String × Tag)} {f : String × Tag → Bool} {x} :
    x ∈ m.filter f ↔ x ∈ m ∧ f x = true := by
  rw [HashSet.mem_filter]
  constructor
  · rintro ⟨h, hf⟩; rw [HashSet.get_eq h] at hf; exact ⟨h, hf⟩
  · rintro ⟨h, hf⟩; exact ⟨h, by rw [HashSet.get_eq h]; exact hf⟩

@[simp] theorem mem_merge_adds {a b : State} {x} : x ∈ (a.merge b).adds ↔ x ∈ a.adds ∨ x ∈ b.adds :=
  HashSet.mem_union_iff

@[simp] theorem mem_merge_removed {a b : State} {x} :
    x ∈ (a.merge b).removed ↔ x ∈ a.removed ∨ x ∈ b.removed :=
  HashSet.mem_union_iff

@[simp] theorem mem_remove_adds {s : State} {e x} : x ∈ (s.remove e).adds ↔ x ∈ s.adds := Iff.rfl

@[simp] theorem mem_remove_removed {s : State} {e x} :
    x ∈ (s.remove e).removed ↔ x ∈ s.removed ∨ (x ∈ s.adds ∧ x.1 = e) := by
  unfold State.remove
  exact HashSet.mem_union_iff.trans (or_congr Iff.rfl (mem_filter_iff.trans (by simp)))

/-- `contains e`: an add of `e` that was not removed. -/
theorem contains_iff {s : State} {e : String} :
    s.contains e = true ↔ ∃ c, (e, c) ∈ s.adds ∧ (e, c) ∉ s.removed := by
  unfold State.contains
  rw [HashSet.any_eq_true_iff_exists_mem]
  constructor
  · rintro ⟨⟨x, c⟩, hx, h⟩
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', HashSet.contains_eq_false_iff_not_mem] at h
    obtain ⟨rfl, hr⟩ := h
    exact ⟨c, hx, hr⟩
  · rintro ⟨c, hx, hr⟩
    exact ⟨(e, c), hx, by simp [HashSet.contains_eq_false_iff_not_mem.mpr hr]⟩

/-! ## A join semilattice -/

theorem mergeComm : Spec.mergeComm := by
  intro a b; constructor <;> intro x <;> simp [or_comm]

theorem mergeAssoc : Spec.mergeAssoc := by
  intro a b c; constructor <;> intro x <;> simp [or_assoc]

theorem mergeIdem : Spec.mergeIdem := by
  intro a; constructor <;> intro x <;> simp

theorem mergeRespects : Spec.mergeRespects := by
  intro a a' b b' ha hb
  constructor <;> intro x <;> simp [ha.1 x, ha.2 x, hb.1 x, hb.2 x]

theorem containsRespects : Spec.containsRespects := by
  intro a b h e
  apply Bool.eq_iff_iff.mpr
  simp only [contains_iff, h.1, h.2]

theorem elementsIff : Spec.elementsIff := by
  intro s e
  rw [State.elements, HashSet.mem_ofList, List.contains_iff_mem, List.mem_map, contains_iff]
  constructor
  · rintro ⟨⟨x, c⟩, hx, rfl⟩
    rw [HashSet.mem_toList, HashSet.mem_diff_iff] at hx
    exact ⟨c, hx⟩
  · rintro ⟨c, hx⟩
    exact ⟨(e, c), by rw [HashSet.mem_toList, HashSet.mem_diff_iff]; exact hx, rfl⟩

/-! ## Add wins, observed remove -/

@[simp] theorem mem_add_adds {r : Replica} {e x} :
    x ∈ (r.add e).state.adds ↔ x = (e, ⟨r.id, r.clock⟩) ∨ x ∈ r.state.adds := by
  simp only [Replica.add, HashSet.mem_insert, beq_iff_eq]
  exact or_congr_left eq_comm

@[simp] theorem mem_add_removed {r : Replica} {e x} : x ∈ (r.add e).state.removed ↔ x ∈ r.state.removed :=
  Iff.rfl

theorem addWins : Spec.addWins := by
  intro r s e t hr hs hsr
  -- the new add is live in the merge, either way round
  have live : ∀ m : State, (∀ x, x ∈ m.adds ↔ x ∈ (r.add e).state.adds ∨ x ∈ (s.remove e).adds) →
      (∀ x, x ∈ m.removed ↔ x ∈ (r.add e).state.removed ∨ x ∈ (s.remove e).removed) →
      m.contains e = true := by
    intro m hadds hrem
    refine contains_iff.mpr ⟨⟨r.id, r.clock⟩, (hadds _).mpr (Or.inl (by simp)), fun h => ?_⟩
    rcases (hrem _).mp h with h | h
    · exact hr _ (by simpa using h) rfl
    · rcases mem_remove_removed.mp h with h | ⟨h, _⟩
      · exact hsr _ h rfl
      · exact hs _ h rfl
  exact ⟨live _ (fun _ => mem_merge_adds) (fun _ => mem_merge_removed),
    live _ (fun _ => by simp [or_comm]) (fun _ => by simp only [mem_merge_removed]; exact or_comm)⟩

theorem observedRemove : Spec.observedRemove := by
  intro s t e ht
  have gone : ∀ m : State, (∀ x, x ∈ m.adds → x.1 = e → x ∈ s.adds) →
      (∀ x, x ∈ s.adds → x.1 = e → x ∈ m.removed) → m.contains e = false := by
    intro m ha hr
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨c, hx, hn⟩ := contains_iff.mp h
    exact hn (hr _ (ha _ hx rfl) rfl)
  refine ⟨gone _ (fun x hx _ => hx) (fun x hx he => by simp [hx, he]), gone _ ?_ ?_⟩
  · intro x hx he
    rcases mem_merge_adds.mp hx with hx | hx
    · exact hx
    · exact ht x hx he
  · intro x hx he
    simp [hx, he]

/-! ## Executions -/

/-- Replica `i` has id `i`, and every tag held anywhere names an existing
replica and is below that replica's clock. -/
def Fresh (rs : Array Replica) : Prop :=
  (∀ i (h : i < rs.size), rs[i].id = i) ∧
  ∀ j (hj : j < rs.size) x, (x ∈ rs[j].state.adds ∨ x ∈ rs[j].state.removed) →
    ∃ h : x.2.replica < rs.size, x.2.counter < rs[x.2.replica].clock

theorem fresh_init (n : Nat) : Fresh ((List.range n).toArray.map Replica.init) := by
  refine ⟨fun i h => ?_, fun j hj x hx => ?_⟩
  · simp [Replica.init]
  · simp only [Array.getElem_map, Replica.init] at hx
    simp at hx

/-- A step that keeps sizes and ids, does not lower clocks, and only adds
tags that were somewhere already or are the next tag of a replica (whose
clock then moves past it) keeps `Fresh`. -/
theorem fresh_of_grows {rs rs' : Array Replica} (h : Fresh rs) (hs : rs'.size = rs.size)
    (hid : ∀ i (h : i < rs'.size), rs'[i].id = rs[i].id)
    (hclock : ∀ i (h : i < rs'.size), rs[i].clock ≤ rs'[i].clock)
    (hnew : ∀ j (hj : j < rs'.size) x, (x ∈ rs'[j].state.adds ∨ x ∈ rs'[j].state.removed) →
      (∃ j', ∃ hj' : j' < rs.size, x ∈ rs[j'].state.adds ∨ x ∈ rs[j'].state.removed) ∨
      (∃ hj' : j < rs.size, x.2 = ⟨rs[j].id, rs[j].clock⟩ ∧ rs[j].clock < rs'[j].clock)) :
    Fresh rs' := by
  obtain ⟨hid0, htag⟩ := h
  refine ⟨fun i hi => by rw [hid i hi, hid0 i (hs ▸ hi)], fun j hj x hx => ?_⟩
  rcases hnew j hj x hx with ⟨j', hj', hx'⟩ | ⟨hj', hx', hlt⟩
  · obtain ⟨hr, hc⟩ := htag j' hj' x hx'
    exact ⟨hs ▸ hr, Nat.lt_of_lt_of_le hc (hclock _ (hs ▸ hr))⟩
  · have hr : x.2.replica = j := by rw [hx', hid0 j hj']
    refine ⟨hs ▸ hr ▸ hj', ?_⟩
    simp only [hx', hid0 j hj']
    exact hlt

theorem fresh_step {rs : Array Replica} (op : Op) (h : Fresh rs) : Fresh (step rs op) := by
  cases op with
  | add i e =>
    show Fresh (rs.modify i (·.add e))
    refine fresh_of_grows h Array.size_modify (fun k hk => ?_) (fun k hk => ?_) (fun j hj x hx => ?_)
    · rw [Array.getElem_modify]; split <;> rfl
    · rw [Array.getElem_modify]; split <;> simp [Replica.add]
    · have hj' : j < rs.size := by simpa using hj
      simp only [Array.getElem_modify] at hx ⊢
      split at hx
      · rcases hx with hx | hx
        · rcases mem_add_adds.mp hx with rfl | hx
          · right; exact ⟨hj', rfl, by simp [*, Replica.add]⟩
          · left; exact ⟨j, hj', Or.inl hx⟩
        · left; exact ⟨j, hj', Or.inr (mem_add_removed.mp hx)⟩
      · left; exact ⟨j, hj', hx⟩
  | remove i e =>
    show Fresh (rs.modify i (·.remove e))
    refine fresh_of_grows h Array.size_modify (fun k hk => ?_) (fun k hk => ?_) (fun j hj x hx => ?_)
    · rw [Array.getElem_modify]; split <;> rfl
    · rw [Array.getElem_modify]; split <;> simp [Replica.remove]
    · have hj' : j < rs.size := by simpa using hj
      left
      simp only [Array.getElem_modify] at hx
      split at hx
      · simp only [Replica.remove, mem_remove_adds, mem_remove_removed] at hx
        exact ⟨j, hj', by rcases hx with hx | hx | ⟨hx, _⟩ <;> simp [hx]⟩
      · exact ⟨j, hj', hx⟩
  | merge i src =>
    simp only [step]
    split
    · rename_i r hr
      have hsrc : ∃ hs : src < rs.size, rs[src] = r := by
        rw [Array.getElem?_eq_some_iff] at hr; exact hr
      obtain ⟨hs, rfl⟩ := hsrc
      refine fresh_of_grows h Array.size_modify (fun k hk => ?_) (fun k hk => ?_) (fun j hj x hx => ?_)
      · rw [Array.getElem_modify]; split <;> rfl
      · rw [Array.getElem_modify]; split <;> simp [Replica.merge]
      · have hj' : j < rs.size := by simpa using hj
        left
        simp only [Array.getElem_modify] at hx
        split at hx
        · simp only [Replica.merge, mem_merge_adds, mem_merge_removed] at hx
          rcases hx with (hx | hx) | (hx | hx)
          · exact ⟨j, hj', Or.inl hx⟩
          · exact ⟨src, hs, Or.inl hx⟩
          · exact ⟨j, hj', Or.inr hx⟩
          · exact ⟨src, hs, Or.inr hx⟩
        · exact ⟨j, hj', hx⟩
    · exact h

theorem fresh_foldl (ops : List Op) {rs : Array Replica} (h : Fresh rs) : Fresh (ops.foldl step rs) := by
  induction ops generalizing rs with
  | nil => exact h
  | cons op ops ih => exact ih (fresh_step op h)

theorem fresh_run (n : Nat) (ops : List Op) : Fresh (run n ops) :=
  fresh_foldl ops (fresh_init n)

/-- In a `Fresh` cluster, no replica holds the next tag of replica `i`. -/
theorem next_tag_unseen {rs : Array Replica} (h : Fresh rs) {i j} (hi : i < rs.size) (hj : j < rs.size) {x}
    (hx : x ∈ rs[j].state.adds ∨ x ∈ rs[j].state.removed) : x.2 ≠ ⟨rs[i].id, rs[i].clock⟩ := by
  intro heq
  obtain ⟨hr, hc⟩ := h.2 j hj x hx
  simp only [heq, h.1 i hi] at hc
  exact Nat.lt_irrefl _ hc

theorem tagsFresh : Spec.tagsFresh := by
  intro n ops i hi j hj x hx
  exact next_tag_unseen (fresh_run n ops) hi hj hx

theorem addWinsInRuns : Spec.addWinsInRuns := by
  intro n ops i j hi hj e
  have h := fresh_run n ops
  exact addWins _ _ e (fun x hx => next_tag_unseen h hi hi (Or.inr hx))
    (fun x hx => next_tag_unseen h hi hj (Or.inl hx)) (fun x hx => next_tag_unseen h hi hj (Or.inr hx))

end Examples.ORSet
