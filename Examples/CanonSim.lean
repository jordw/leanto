import Leanto

/-!
# A canonical machine simulates an explorer model

The generic part of "the canonical machine behaves like the explorer's own":
given an explorer model (initial state, `events`, `step`) and a machine `M`
with an abstraction `f` from explorer states to machine states, if at every
explorer-reachable state the machine enables exactly the explorer's events
and steps to `f` of the explorer's step, then the machine's reachable states
are exactly `f` of the explorer's reachable states, and an invariant of the
machine holds of every reachable state iff its explorer-side reading holds
of every explorer-reachable state.

The three hypotheses are what `Examples.RaftMachineFaithful` and
`Examples.PaxosMachineFaithful` reduce to simpler statements, and what
`tests/machine/canon.sh` checks exhaustively on every reachable state.
-/

namespace Examples.CanonSim
open Leanto

/-- The explorer's reachable states: from `init`, by an event the explorer
lists as enabled. -/
inductive ExplReach {E Ev : Type} (init : E) (events : E → List Ev) (step : E → Ev → E) : E → Prop where
  | init : ExplReach init events step init
  | step {s : E} {e : Ev} : ExplReach init events step s → e ∈ events s → ExplReach init events step (step s e)

variable {E S Ev : Type} (init : E) (events : E → List Ev) (step : E → Ev → E)
  (M : Machine S Ev) (f : E → S)

/-- The machine's reachable states are exactly the abstraction of the
explorer's, given the three one-step hypotheses at explorer-reachable
states. -/
theorem reachable_iff (hinit : M.init = f init)
    (hin : ∀ s, ExplReach init events step s → ∀ e ∈ events s, e ∈ M.inputs)
    (hfwd : ∀ s, ExplReach init events step s → ∀ e ∈ events s, M.step (f s) e = some (f (step s e)))
    (hback : ∀ s, ExplReach init events step s → ∀ e ∈ M.inputs, (M.step (f s) e).isSome = true → e ∈ events s)
    (m : S) : M.Reachable m ↔ ∃ s, ExplReach init events step s ∧ f s = m := by
  constructor
  · intro h
    induction h with
    | init => exact ⟨init, .init, hinit.symm⟩
    | @step m m' i _ hi hs ih =>
      obtain ⟨s, hs', rfl⟩ := ih
      have hmem := hback s hs' i hi (by simp [hs])
      have := hfwd s hs' i hmem
      rw [hs] at this
      exact ⟨step s i, .step hs' hmem, (Option.some.inj this).symm⟩
  · rintro ⟨s, hs, rfl⟩
    induction hs with
    | init => rw [← hinit]; exact .init
    | @step s e hs he ih => exact .step ih (hin s hs e he) (hfwd s hs e he)

/-- An invariant of the machine holds on every reachable state iff its
reading on explorer states (`P`, with `inv (f s) = P s`) holds on every
explorer-reachable state. -/
theorem invariant_iff (hreach : ∀ m, M.Reachable m ↔ ∃ s, ExplReach init events step s ∧ f s = m)
    (inv : S → Bool) (P : E → Bool) (hP : ∀ s, ExplReach init events step s → inv (f s) = P s) :
    (∀ m, M.Reachable m → inv m = true) ↔ ∀ s, ExplReach init events step s → P s = true := by
  constructor
  · intro h s hs
    rw [← hP s hs]; exact h _ ((hreach _).2 ⟨s, hs, rfl⟩)
  · intro h m hm
    obtain ⟨s, hs, rfl⟩ := (hreach m).1 hm
    rw [hP s hs]; exact h s hs


/-! ## Sums of hashes do not depend on the order -/

theorem foldl_add_shift {β : Type} (f : β → UInt64) (a : UInt64) (l : List β) :
    l.foldl (fun h p => h + f p) a = a + l.foldl (fun h p => h + f p) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih (a + f x), ih (0 + f x)]
    simp [UInt64.add_assoc]

theorem foldl_add_perm {β : Type} (f : β → UInt64) {l₁ l₂ : List β} (h : l₁.Perm l₂) :
    l₁.foldl (fun h p => h + f p) 0 = l₂.foldl (fun h p => h + f p) 0 := by
  induction h with
  | nil => rfl
  | cons x _ ih =>
    simp only [List.foldl_cons, foldl_add_shift f (0 + f x), ih]
  | swap x y l =>
    simp only [List.foldl_cons, foldl_add_shift f (0 + f x + f y), foldl_add_shift f (0 + f y + f x)]
    simp only [UInt64.zero_add]
    rw [UInt64.add_comm (f x) (f y)]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-! ## Sorted, deduplicated lists depend only on their members -/

section Canon
variable {α : Type} [BEq α] [LawfulBEq α]

/-- `dedupList` of the machines: keep first occurrences. -/
def dedup : List α → List α
  | [] => []
  | x :: xs => x :: (dedup xs).filter (fun y => !(x == y))

theorem dedup_sublist (l : List α) : (dedup l).Sublist l := by
  induction l with
  | nil => simp [dedup]
  | cons x xs ih => exact .cons₂ _ (((List.filter_sublist).trans ih))

theorem mem_dedup {l : List α} {x : α} : x ∈ dedup l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedup]
  | cons y ys ih =>
    simp only [dedup, List.mem_cons, List.mem_filter, ih, Bool.not_eq_true', beq_eq_false_iff_ne]
    by_cases hxy : x = y <;> grind

theorem nodup_dedup (l : List α) : (dedup l).Nodup := by
  induction l with
  | nil => simp [dedup]
  | cons x xs ih =>
    simp only [dedup, List.nodup_cons]
    refine ⟨?_, ih.filter _⟩
    simp [List.mem_filter]

/-- Sort by a key, then deduplicate: the machines' `canonPackets`. -/
def canonBy (key : α → List Nat) (ps : List α) : List α :=
  dedup (((ps.map fun p => (key p, p)).mergeSort (fun a b => decide (a.1 ≤ b.1))).map Prod.snd)

theorem mem_canonBy (key : α → List Nat) {ps : List α} {x : α} : x ∈ canonBy key ps ↔ x ∈ ps := by
  unfold canonBy
  rw [mem_dedup]
  have := (List.mergeSort_perm (ps.map fun p => (key p, p)) (fun a b => decide (a.1 ≤ b.1))).map Prod.snd
  rw [this.mem_iff]; simp

theorem nodup_canonBy (key : α → List Nat) (ps : List α) : (canonBy key ps).Nodup := nodup_dedup _

/-- With an injective key, two lists with the same members have the same
canonical form. -/
theorem canonBy_eq_of_mem_iff (key : α → List Nat) (hinj : ∀ a b, key a = key b → a = b)
    {ps qs : List α} (h : ∀ x, x ∈ ps ↔ x ∈ qs) : canonBy key ps = canonBy key qs := by
  have sorted : ∀ l : List α, (canonBy key l).Pairwise (fun a b => key a ≤ key b) := by
    intro l
    have hp := List.pairwise_mergeSort (le := fun (a b : List Nat × α) => decide (a.1 ≤ b.1))
      (by intro a b c h1 h2; simp only [decide_eq_true_eq] at *; exact List.le_trans h1 h2)
      (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact List.le_total _ _)
      (l.map fun p => (key p, p))
    have hperm := List.mergeSort_perm (l.map fun p => (key p, p)) (fun a b => decide (a.1 ≤ b.1))
    have hq := hp.imp_of_mem (S := fun a b => key a.2 ≤ key b.2) (by
      intro a b ha hb h
      have ha' := hperm.mem_iff.1 ha
      have hb' := hperm.mem_iff.1 hb
      simp only [List.mem_map] at ha' hb'
      obtain ⟨p, _, rfl⟩ := ha'
      obtain ⟨q, _, rfl⟩ := hb'
      simpa using h)
    have hm : (List.map Prod.snd ((l.map fun p => (key p, p)).mergeSort
        (fun a b => decide (a.1 ≤ b.1)))).Pairwise (fun a b => key a ≤ key b) := by
      rw [List.pairwise_map]; exact hq
    exact hm.sublist (dedup_sublist _)
  refine List.Perm.eq_of_pairwise ?_ (sorted ps) (sorted qs) ?_
  · intro a b ha hb h1 h2
    exact hinj a b (List.le_antisymm h1 h2)
  · rw [List.perm_ext_iff_of_nodup (nodup_canonBy key ps) (nodup_canonBy key qs)]
    intro x; rw [mem_canonBy, mem_canonBy]; exact h x

/-- Sort by a total preorder that is antisymmetric on equality, then
deduplicate: the machines' `canonElections`. -/
def canonOn (le : α → α → Bool) (ps : List α) : List α := dedup (ps.mergeSort le)

theorem mem_canonOn (le : α → α → Bool) {ps : List α} {x : α} : x ∈ canonOn le ps ↔ x ∈ ps := by
  unfold canonOn
  rw [mem_dedup, (List.mergeSort_perm ps le).mem_iff]

theorem canonOn_eq_of_mem_iff (le : α → α → Bool)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (htotal : ∀ a b, (le a b || le b a) = true)
    (hanti : ∀ a b, le a b = true → le b a = true → a = b)
    {ps qs : List α} (h : ∀ x, x ∈ ps ↔ x ∈ qs) : canonOn le ps = canonOn le qs := by
  have sorted : ∀ l : List α, (canonOn le l).Pairwise (fun a b => le a b = true) :=
    fun l => (List.pairwise_mergeSort htrans htotal l).sublist (dedup_sublist _)
  refine List.Perm.eq_of_pairwise ?_ (sorted ps) (sorted qs) ?_
  · intro a b _ _ h1 h2; exact hanti a b h1 h2
  · have n1 : (canonOn le ps).Nodup := nodup_dedup _
    have n2 : (canonOn le qs).Nodup := nodup_dedup _
    rw [List.perm_ext_iff_of_nodup n1 n2]
    intro x; rw [mem_canonOn, mem_canonOn]; exact h x

end Canon

end Examples.CanonSim
