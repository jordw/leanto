import Leanto

/-! Symmetry reduction in `leanto check` (Leanto/Machine.lean, `canon`).

Five interchangeable workers, each idle (0), in the critical section (1) or
done (2). A worker may enter only while nobody is critical, and leaves
into done. The workers are symmetric: any permutation of them commutes with
the step, so `canon` (sort the cells) is a symmetry and `symAudit` lists all
120 permutations.

* `symGood`: reduced, holds `atMostOneCritical`.
* `symBuggy`: `enter` forgets to check, so the invariant fails; the
  counterexample is lifted from the reduced search to a real run. It is
  a `@[leanto_mutant]` of `symGood`, failing `atMostOneCritical`.
* `symWrong`: worker 0 is special (it may enter at any time) but `canon`
  still sorts: not a symmetry, caught by the audit.
* `symLive`: a machine with `canon` and a liveness property: refused.

`symGoodPlain` and `symBuggyPlain` are the same machines without `canon`
(not tagged); `tests/machine/symmetry.sh` compares verdicts and state counts
with Lean's own answers (`tests/machine/SymAnswers.lean`). -/

namespace Fixtures.MachineSym

open Leanto

structure St where
  cells : List Nat
  deriving Repr, BEq, Hashable, EncodeJson, DecodeJson

/-- Structural equality on states is lawful (the derived `BEq` compares the
cell lists), and decidable equality is structural. -/
instance : LawfulBEq St where
  eq_of_beq h := by
    rename_i a b
    cases a; cases b
    rename_i x y
    have hxy : x = y := LawfulBEq.eq_of_beq h
    simp [hxy]
  rfl := by
    intro a
    cases a
    rename_i x
    show (x == x) = true
    exact beq_iff_eq.mpr rfl

inductive In where
  | enter (i : Nat)
  | leave (i : Nat)
  deriving Repr, DecidableEq, EncodeJson, DecodeJson

def workers : Nat := 5

def cell (s : St) (i : Nat) : Nat := s.cells.getD i 0

def put (s : St) (i v : Nat) : St := ⟨s.cells.set i v⟩

def critical (s : St) : Nat := (s.cells.filter (· == 1)).length

/-- `enter` only while nobody is critical. -/
def step (s : St) : In → Option St
  | .enter i => if cell s i == 0 && critical s == 0 then some (put s i 1) else none
  | .leave i => if cell s i == 1 then some (put s i 2) else none

/-- The bug: `enter` does not look at who is critical. -/
def stepBuggy (s : St) : In → Option St
  | .enter i => if cell s i == 0 then some (put s i 1) else none
  | .leave i => if cell s i == 1 then some (put s i 2) else none

/-- Worker 0 is special: it may enter whenever it is idle. -/
def stepWrong (s : St) : In → Option St
  | .enter i => if cell s i == 0 && (critical s == 0 || i == 0) then some (put s i 1) else none
  | .leave i => if cell s i == 1 then some (put s i 2) else none

def start : St := ⟨List.replicate workers 0⟩

def inputs : List In :=
  (List.range workers).map .enter ++ (List.range workers).map .leave

/-- The canonical representative: the cells sorted. -/
def canon (s : St) : St := ⟨s.cells.mergeSort⟩

/-- The permutation `p` (worker `k` becomes worker `p[k]`), on states and inputs. -/
def permute (p : List Nat) : SymAction St In where
  state s := ⟨(List.range workers).map fun j => cell s (p.idxOf j)⟩
  input
    | .enter i => .enter (p.getD i i)
    | .leave i => .leave (p.getD i i)

/-- Every ordering of a list. -/
def perms : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => (perms xs).flatMap fun p => (List.range (p.length + 1)).map fun k => p.take k ++ x :: p.drop k

def audit : List (SymAction St In) :=
  (perms (List.range workers)).map permute

def atMostOne : MachineInvariant St := ⟨"atMostOneCritical", fun s => critical s ≤ 1⟩

@[leanto_machine] def symGood : Machine St In where
  init := start
  step := step
  inputs := inputs
  invariants := [atMostOne]
  canon := some canon
  symAudit := audit

def symGoodPlain : Machine St In := { symGood with canon := none, symAudit := [] }

@[leanto_mutant (of := symGood) (fails := "atMostOneCritical")] def symBuggy : Machine St In where
  init := start
  step := stepBuggy
  inputs := inputs
  invariants := [atMostOne]
  canon := some canon
  symAudit := audit

def symBuggyPlain : Machine St In := { symBuggy with canon := none, symAudit := [] }

/-- Worker 0 can add one more: at most two critical, which does hold. -/
@[leanto_machine] def symWrong : Machine St In where
  init := start
  step := stepWrong
  inputs := inputs
  invariants := [⟨"atMostTwoCritical", fun s => critical s ≤ 2⟩]
  canon := some canon
  symAudit := audit

@[leanto_machine] def symLive : Machine St In where
  init := start
  step := step
  inputs := inputs
  invariants := [atMostOne]
  canon := some canon
  live := [⟨"someoneEnters", fun s => critical s == 1, none⟩]

/-! ## The symmetry, proved (`symGood`)

`canon` (sorting the cells) is a symmetry of `symGood` on well-formed states
(those with one cell per worker): permutation-related states have the same
`critical` count, a step from one is matched from the other at an index
carrying the same cell value (the input stays within the five workers
because well-formed states have five cells, so the matching index is among
them), and sorting is constant on permutation classes. That is
`Machine.IsSymmetryOn` below, proved for every well-formed state, followed
by the end-to-end invariant theorem from the quotient certificate
(`native_decide`, compiler-trusted like every machine certificate here).

The unrestricted `Machine.IsSymmetry canon` is false, and
`symGood_not_isSymmetry` proves it: on the ill-formed six-cell state
`[1,0,0,0,0,0]` its canonical form `[0,0,0,0,0,1]` has no enabled input at
all, so the simulation obligation cannot hold for the pair `canon` itself
relates. Restricting to well-formed states is what makes the statement
true; no machine or output changes. -/

instance : DecidableEq St := fun a b =>
  decidable_of_iff (a.cells = b.cells)
    ⟨fun h => by cases a; cases b; simp_all,
     fun h => congrArg St.cells h⟩

/-- Two lists with the same count of every element are permutations. -/
theorem perm_of_count_eq {l₁ l₂ : List Nat}
    (h : ∀ a, List.count a l₁ = List.count a l₂) : l₁.Perm l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => exact List.Perm.refl []
    | cons b t =>
      have hb := h b
      simp at hb
  | cons a xs ih =>
    have ha : a ∈ l₂ := by
      rw [← List.count_pos_iff]
      have := h a
      rw [List.count_cons_self] at this
      omega
    obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
    have h' : ∀ b, List.count b xs = List.count b (s ++ t) := by
      intro b
      have hb := h b
      simp only [List.count_cons, List.count_append] at hb
      by_cases hba : a == b <;> simp [hba] at hb ⊢ <;> omega
    exact ((List.Perm.cons a (ih h')).trans List.perm_middle.symm)

/-- A pairwise-ordered list is the only one with its elements: the head of
one is ≤ the other's head (each head occurs in the other list) and vice
versa, so the heads agree, and the tails are permutations. -/
theorem eq_of_pairwise_perm {r : Nat → Nat → Prop}
    (anti : ∀ {a b}, r a b → r b a → a = b)
    {l₁ l₂ : List Nat} (h₁ : l₁.Pairwise r) (h₂ : l₂.Pairwise r) (hp : l₁.Perm l₂) :
    l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b t => simp at hp
  | cons a xs ih =>
    cases l₂ with
    | nil => simp at hp
    | cons b ys =>
      rw [List.pairwise_cons] at h₁ h₂
      have hbmem : b ∈ a :: xs := hp.mem_iff.mpr (List.mem_cons_self : b ∈ b :: ys)
      have hamem : a ∈ b :: ys := hp.mem_iff.mp (List.mem_cons_self : a ∈ a :: xs)
      have hab : a = b := by
        cases List.mem_cons.mp hbmem with
        | inl h => exact h.symm
        | inr hbx =>
          cases List.mem_cons.mp hamem with
          | inl h => exact h
          | inr hay => exact anti (h₁.1 b hbx) (h₂.1 a hay)
      subst hab
      rw [ih h₁.2 h₂.2 hp.cons_inv]

/-- `mergeSort` of a `Nat` list is pairwise `≤`. -/
theorem pairwise_mergeSort_nat (l : List Nat) : l.mergeSort.Pairwise (· ≤ ·) := by
  have h := List.pairwise_mergeSort (le := fun a b : Nat => a ≤ b)
    (by
      intro a b c h1 h2
      exact decide_eq_true (Nat.le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
    (by
      intro a b
      cases Nat.le_total a b with
      | inl h => simp [h]
      | inr h => simp [h])
    l
  exact h.imp (fun {a b} hab => of_decide_eq_true hab)

/-- Sorting is constant on permutation classes. -/
theorem mergeSort_eq_of_perm {l₁ l₂ : List Nat} (hp : l₁.Perm l₂) :
    l₁.mergeSort = l₂.mergeSort :=
  eq_of_pairwise_perm (fun h1 h2 => Nat.le_antisymm h1 h2)
    (pairwise_mergeSort_nat l₁) (pairwise_mergeSort_nat l₂)
    ((List.mergeSort_perm l₁ _).trans (hp.trans (List.mergeSort_perm l₂ _).symm))

/-- Setting the same value at an index carrying the same value in two
permutation-related lists keeps them permutation-related (same counts). -/
theorem perm_set_of_perm {l₁ l₂ : List Nat} (hp : l₁.Perm l₂) {i j : Nat}
    (hi : i < l₁.length) (hj : j < l₂.length) (hij : l₁[i]'(hi) = l₂[j]'(hj))
    (v : Nat) : (l₁.set i v).Perm (l₂.set j v) := by
  apply perm_of_count_eq
  intro a
  rw [List.count_set hi, List.count_set hj, hij, hp.count_eq a]

/-- The number of critical workers is permutation-invariant. -/
theorem critical_eq_of_perm {s t : St} (hp : s.cells.Perm t.cells) :
    critical s = critical t :=
  (hp.filter (· == 1)).length_eq

/-- A value occurring in a well-formed state occurs at a worker index. -/
theorem exists_cell_eq {s : St} (hlen : s.cells.length = workers) {v : Nat}
    (h : v ∈ s.cells) : ∃ j < workers, cell s j = v := by
  obtain ⟨j, hj, hjv⟩ := List.mem_iff_getElem.mp h
  refine ⟨j, hlen ▸ hj, ?_⟩
  simp [cell, List.getElem?_eq_getElem hj, hjv]

/-- Well-formedness for the symmetry: one cell per worker. -/
def wellFormed (s : St) : Prop := s.cells.length = workers

/-- Related states: both well-formed (the second follows from the first and
the permutation) and permutation-related. -/
def symRel (s t : St) : Prop := s.cells.length = workers ∧ s.cells.Perm t.cells

/-- `canon` is a symmetry of `symGood` on well-formed states. -/
def symGood_symmetry : symGood.IsSymmetryOn wellFormed canon where
  rel := symRel
  good_rel := fun h => ⟨h.1, by
    show _ = workers
    rw [← h.2.length_eq]; exact h.1⟩
  rel_symm := fun h => ⟨by rw [← h.2.length_eq]; exact h.1, h.2.symm⟩
  canon_rel := fun h => ⟨h, (List.mergeSort_perm _ _).symm⟩
  canon_eq := fun {s t} h => by
    simp only [canon]
    rw [mergeSort_eq_of_perm h.2]
  inv_iff := by
    rintro s t ⟨-, hp⟩
    have hc := critical_eq_of_perm hp
    simp [symGood, Machine.AllInvariants, atMostOne, hc]
  settled_eq := fun _ => rfl
  good_init := by
    show start.cells.length = workers
    simp [start]
  good_step := by
    intro s s' i hgood _ hstep
    change step s i = some s' at hstep
    have hlen : s'.cells.length = s.cells.length := by
      cases i with
      | enter k =>
        simp only [step] at hstep
        split at hstep
        · injection hstep with h; subst h; simp [put]
        · simp at hstep
      | leave k =>
        simp only [step] at hstep
        split at hstep
        · injection hstep with h; subst h; simp [put]
        · simp at hstep
    exact hlen.trans hgood
  sim := by
    rintro s t s' i ⟨hlen, hp⟩ hi hstep
    have hlen_t : t.cells.length = workers := by rw [← hp.length_eq]; exact hlen
    have hcrit : critical s = critical t := critical_eq_of_perm hp
    change i ∈ inputs at hi
    change step s i = some s' at hstep
    simp only [inputs, List.mem_append, List.mem_map, List.mem_range] at hi
    obtain ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ := hi
    · -- `enter k`: match at an index of `t` holding 0.
      have hklen : k < s.cells.length := hlen.symm ▸ hk
      simp only [step] at hstep
      by_cases h1 : cell s k == 0 <;> by_cases h2 : critical s == 0
      · -- enabled at `s`; the matching index exists at `t`
        have hcell0 : cell s k = 0 := by simpa using h1
        have hcrit0 : critical s = 0 := by simpa using h2
        simp [h1, h2] at hstep
        have hs' : s' = put s k 1 := hstep.symm
        have h0mem_t : (0 : Nat) ∈ t.cells := by
          have h0mem_s : (0 : Nat) ∈ s.cells := by
            have hsk : s.cells[k]'hklen = 0 := by
              simpa [cell, List.getElem?_eq_getElem hklen] using hcell0
            rw [← hsk]; exact List.getElem_mem hklen
          have hc0s : 0 < List.count 0 s.cells := List.count_pos_iff.mpr h0mem_s
          have hc0 := hp.count_eq 0
          have : 0 < List.count 0 t.cells := by omega
          exact List.count_pos_iff.mp this
        obtain ⟨j, hj, hjcell⟩ := exists_cell_eq hlen_t h0mem_t
        have hjlen : j < t.cells.length := hlen_t.symm ▸ hj
        have hsk : s.cells[k]'hklen = 0 := by
          simpa [cell, List.getElem?_eq_getElem hklen] using hcell0
        have htj : t.cells[j]'hjlen = 0 := by
          simpa [cell, List.getElem?_eq_getElem hjlen] using hjcell
        refine ⟨.enter j, ?_, put t j 1, ?_, ?_⟩
        · show In.enter j ∈ inputs
          simp only [inputs, List.mem_append, List.mem_map, List.mem_range]
          exact Or.inl ⟨j, hj, rfl⟩
        · show step t (.enter j) = some (put t j 1)
          have hc0t : (critical t == 0) = true := by simp [← hcrit, hcrit0]
          have hcjt : (cell t j == 0) = true := by simp [hjcell]
          simp [step, hcjt, hc0t]
        · constructor
          · simp [hs', put, hlen]
          · simp only [hs', put]
            exact perm_set_of_perm hp hklen hjlen (by rw [hsk, htj]) 1
      · simp [h1, h2] at hstep
      · simp [h1, h2] at hstep
      · simp [h1, h2] at hstep
    · -- `leave k`: match at an index of `t` holding 1.
      have hklen : k < s.cells.length := hlen.symm ▸ hk
      simp only [step] at hstep
      by_cases h1 : cell s k == 1
      · have hcell1 : cell s k = 1 := by simpa using h1
        simp [h1] at hstep
        have hs' : s' = put s k 2 := hstep.symm
        have h1mem_t : (1 : Nat) ∈ t.cells := by
          have h1mem_s : (1 : Nat) ∈ s.cells := by
            have hsk : s.cells[k]'hklen = 1 := by
              simpa [cell, List.getElem?_eq_getElem hklen] using hcell1
            rw [← hsk]; exact List.getElem_mem hklen
          have hc1s : 0 < List.count 1 s.cells := List.count_pos_iff.mpr h1mem_s
          have hc1 := hp.count_eq 1
          have : 0 < List.count 1 t.cells := by omega
          exact List.count_pos_iff.mp this
        obtain ⟨j, hj, hjcell⟩ := exists_cell_eq hlen_t h1mem_t
        have hjlen : j < t.cells.length := hlen_t.symm ▸ hj
        have hsk : s.cells[k]'hklen = 1 := by
          simpa [cell, List.getElem?_eq_getElem hklen] using hcell1
        have htj : t.cells[j]'hjlen = 1 := by
          simpa [cell, List.getElem?_eq_getElem hjlen] using hjcell
        refine ⟨.leave j, ?_, put t j 2, ?_, ?_⟩
        · show In.leave j ∈ inputs
          simp only [inputs, List.mem_append, List.mem_map, List.mem_range]
          exact Or.inr ⟨j, hj, rfl⟩
        · show step t (.leave j) = some (put t j 2)
          have hcjt : (cell t j == 1) = true := by simp [hjcell]
          simp [step, hcjt]
        · constructor
          · simp [hs', put, hlen]
          · simp only [hs', put]
            exact perm_set_of_perm hp hklen hjlen (by rw [hsk, htj]) 2
      · simp [h1] at hstep

/-- The unrestricted statement is false: `canon` relates `[1,0,0,0,0,0]` to
`[0,0,0,0,0,1]`, which has no enabled input, so `leave 0` there cannot be
simulated. This is the lemma that blocks `Machine.IsSymmetry` itself. -/
theorem symGood_not_isSymmetry : symGood.IsSymmetry canon → False := by
  intro S
  have hstep : step ⟨[1, 0, 0, 0, 0, 0]⟩ (.leave 0) = some ⟨[2, 0, 0, 0, 0, 0]⟩ := rfl
  have hcanon : canon ⟨[1, 0, 0, 0, 0, 0]⟩ = ⟨[0, 0, 0, 0, 0, 1]⟩ := by
    apply congrArg St.mk
    show List.mergeSort [1, 0, 0, 0, 0, 0] = [0, 0, 0, 0, 0, 1]
    apply eq_of_pairwise_perm (fun h1 h2 => Nat.le_antisymm h1 h2)
    · exact pairwise_mergeSort_nat _
    · decide
    · exact (List.mergeSort_perm _ _).trans (by decide)
  have hmem : In.leave 0 ∈ symGood.inputs := by
    simp only [symGood, inputs, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inr ⟨0, by decide, rfl⟩
  obtain ⟨j, hj, t', ht', -⟩ :=
    S.sim (i := In.leave 0) (s' := ⟨[2, 0, 0, 0, 0, 0]⟩)
      (S.canon_rel ⟨[1, 0, 0, 0, 0, 0]⟩) hmem hstep
  rw [hcanon] at ht'
  have ht'' : step ⟨[0, 0, 0, 0, 0, 1]⟩ j = some t' := ht'
  have hj' : j ∈ inputs := hj
  have hnone : step ⟨[0, 0, 0, 0, 0, 1]⟩ j = none := by
    simp only [inputs, List.mem_append, List.mem_map, List.mem_range] at hj'
    obtain ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ := hj'
    · have hk5 : k < 5 := hk
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with
        rfl | rfl | rfl | rfl | rfl <;> rfl
    · have hk5 : k < 5 := hk
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with
        rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [hnone] at ht''
  simp at ht''

/-- The quotient machine's certificate, discharged by `native_decide`
(compiler-trusted, like every machine certificate in this repository). -/
theorem symGood_certifiedBy : symGood.certifiedBy canon = true := by native_decide

/-- Every invariant holds on every reachable state of the bounded model
(`symGood`'s inputs only): the quotient certificate plus the proved
symmetry, with no runtime audit. -/
theorem symGood_invariants {s : St} (hr : symGood.Reachable s) :
    symGood.AllInvariants s :=
  symGood.invariant_of_certifiedBy_on symGood_symmetry symGood_certifiedBy hr

end Fixtures.MachineSym
