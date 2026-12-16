/-- One step of a loop that `G` continues: `done` ends it, `yield` goes on at `i + 1`. -/
def loopNext {β : Type u} (G : Nat → β → β) (i : Nat) : ForInStep β → β
  | .done c => c
  | .yield c => G (i + 1) c

@[simp] theorem loopNext_done {β : Type u} (G : Nat → β → β) (i : Nat) (c : β) :
    loopNext G i (.done c) = c := rfl
@[simp] theorem loopNext_yield {β : Type u} (G : Nat → β → β) (i : Nat) (c : β) :
    loopNext G i (.yield c) = G (i + 1) c := rfl

theorem forIn'_range {β : Type u} (start stop : Nat) (b : β)
    (F : (i : Nat) → i ∈ [start:stop] → β → Id (ForInStep β)) (G : Nat → β → β)
    (hstop : ∀ i b, stop ≤ i → G i b = b)
    (hstep : ∀ i b (h : i ∈ [start:stop]),
      G i b = loopNext G i (F i h b).run) :
    forIn' [start:stop] b F = G start b := by
  have mem : ∀ a, start ≤ a → a < stop → a ∈ [start:stop] := fun a h1 h2 =>
    ⟨h1, h2, Nat.mod_one _⟩
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
  simp only [Std.Legacy.Range.size]
  suffices ∀ n i b, (hi : start ≤ i) → (he : i + n = stop) →
      ∀ (F' : (a : Nat) → a ∈ List.range' i n 1 → β → Id (ForInStep β)),
      (∀ a h b, F' a h b = F a (mem a (by simp [List.mem_range'_1] at h; omega)
        (by simp [List.mem_range'_1] at h; omega)) b) →
      forIn' (List.range' i n 1) b F' = G i b by
    by_cases hs : start ≤ stop
    · exact this _ _ _ (Nat.le_refl _) (by omega) _ (fun _ _ _ => rfl)
    · have : stop - start = 0 := by omega
      simp only [Nat.add_sub_cancel, Nat.div_one, this, List.range'_zero, List.forIn'_nil]
      exact (hstop _ _ (by omega)).symm
  intro n
  induction n with
  | zero =>
    intro i b _ h _ _
    simp only [List.range'_zero, List.forIn'_nil]
    exact (hstop _ _ (by omega)).symm
  | succ n ih =>
    intro i b hi h F' hF
    rw [hstep i b (mem i hi (by omega))]
    simp only [List.range'_succ, List.forIn'_cons, hF]
    simp only [Id.run, loopNext]
    split <;> rename_i heq
    · simp only [heq]; rfl
    · simp only [heq]
      exact ih (i + 1) _ (by omega) (by omega) _ (fun a h b => rfl)
