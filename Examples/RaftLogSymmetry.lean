import Leanto
import Examples.RaftLogMachine
import Examples.RaftMachineFaithful

/-!
# Raft log symmetry on well-formed states

Proved symmetry for `raftLog` (`Examples.RaftLogMachine`): with
`raftLogGood` below, `canonLog (groupLog cfgLog)` is a
`Machine.IsSymmetryOn` for `raftLog`, unconditionally: the tie-break
key `keyLog` is a structural, self-delimiting encoding of the state
(as in `Examples.PaxosSymmetric`), proved injective on every state
below (`keyLog_inj`), replacing the former pretty-printed `Repr` key
whose injectivity was an unprovable named hypothesis.
`raftLog_allInvariants` then states the end-to-end consequence from
the reduced search's certificate, with no assumption at all.

The proof is analytic, for every well-formed state: renaming node ids by a
permutation commutes with `Examples.Raft.step` on well-formed nodes
(using `Examples.RaftMachineFaithful`'s `NodeRel`/`NodeWF` and Map lemmas),
`stepLog` commutes with `mapStLog`, well-formedness is preserved, and every
invariant is unchanged by renaming.
-/

namespace Examples.RaftLogSymmetry
open Leanto
open Examples.Raft
open Examples.Explore.Raft
open Examples.RaftMachine
open Examples.RaftLogMachine

/-! ## Lexicographic order on lists of naturals -/

theorem lex_cons_iff {a b : Nat} {xs ys : List Nat} :
    List.Lex (fun x y : Nat => x < y) (a :: xs) (b :: ys) ↔
      a < b ∨ (a = b ∧ List.Lex (fun x y : Nat => x < y) xs ys) := by
  constructor
  · intro h
    cases h with
    | rel h => exact Or.inl h
    | cons h => exact Or.inr ⟨rfl, h⟩
  · rintro (h | ⟨rfl, h⟩)
    · exact List.Lex.rel h
    · exact List.Lex.cons h

theorem lex_nil_left {a : Nat} {xs : List Nat} :
    ¬ List.Lex (fun x y : Nat => x < y) [] (a :: xs) → False := by
  intro h; exact h List.Lex.nil

theorem not_lex_cons_nil {a : Nat} {xs : List Nat} :
    ¬ List.Lex (fun x y : Nat => x < y) (a :: xs) [] := by
  intro h; cases h

theorem not_lex_nil_nil :
    ¬ List.Lex (fun x y : Nat => x < y) ([] : List Nat) [] := by
  intro h; cases h

/-- `natListLeLog` is lexicographic `≤` on lists of naturals. -/
theorem natListLeLog_eq_true_iff : ∀ {xs ys : List Nat},
    natListLeLog xs ys = true ↔ xs ≤ ys := by
  intro xs
  induction xs with
  | nil =>
    intro ys
    constructor
    · intro _
      cases ys with
      | nil => exact fun h => not_lex_nil_nil h
      | cons a ys => exact fun h => not_lex_cons_nil h
    · intro _
      rfl
  | cons x xs ih =>
    intro ys
    cases ys with
    | nil =>
      constructor
      · intro h; simp [natListLeLog] at h
      · intro h
        exfalso
        exact h List.Lex.nil
    | cons y ys =>
      have hlex : ((y :: ys) < (x :: xs)) ↔
          y < x ∨ (y = x ∧ (ys < xs)) := lex_cons_iff
      constructor
      · intro h
        simp only [natListLeLog, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
          Bool.and_eq_true] at h
        intro hlt
        rw [hlex] at hlt
        rcases h with h | ⟨hxy, hrest⟩
        · rcases hlt with h1 | ⟨h1, -⟩ <;> omega
        · rcases hlt with h1 | ⟨h1, h2⟩
          · omega
          · rw [ih] at hrest
            exact hrest h2
      · intro h
        have h' : ¬ ((y :: ys) < (x :: xs)) := h
        rw [hlex] at h'
        have h2 : ∀ (hyx : y = x), ¬ (ys < xs) := fun hyx hh => h' (Or.inr ⟨hyx, hh⟩)
        simp only [natListLeLog, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
          Bool.and_eq_true]
        by_cases hxy : x < y
        · exact Or.inl hxy
        · have hyx : y = x := by omega
          refine Or.inr ⟨hyx.symm, ?_⟩
          rw [ih]
          exact h2 hyx

theorem not_lex_refl : ∀ (xs : List Nat),
    ¬ List.Lex (fun x y : Nat => x < y) xs xs := by
  intro xs
  induction xs with
  | nil => exact not_lex_nil_nil
  | cons x xs ih =>
    intro h
    rw [lex_cons_iff] at h
    rcases h with h | ⟨-, h⟩
    · omega
    · exact ih h

theorem natListLeLog_refl : ∀ (xs : List Nat), natListLeLog xs xs = true := by
  intro xs
  rw [natListLeLog_eq_true_iff]
  exact fun h => not_lex_refl xs h

/-- Lexicographic append for equal-length prefixes, strict form. -/
theorem natListLeLog_append_eq_len : ∀ {xs ys : List Nat} {r1 r2 : List Nat},
    xs.length = ys.length →
    (natListLeLog (xs ++ r1) (ys ++ r2) = true ↔
      (natListLeLog xs ys = true ∧ xs ≠ ys) ∨ (xs = ys ∧ natListLeLog r1 r2 = true)) := by
  intro xs
  induction xs with
  | nil =>
    intro ys r1 r2 hlen
    have : ys = [] := List.length_eq_zero_iff.mp (by simpa using hlen.symm)
    subst this
    simp [natListLeLog]
  | cons x xs ih =>
    intro ys r1 r2 hlen
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hlen' : xs.length = ys.length := by simpa using hlen
      have ih' := ih (ys := ys) (r1 := r1) (r2 := r2) hlen'
      simp only [List.cons_append, natListLeLog, Bool.or_eq_true, decide_eq_true_eq,
        beq_iff_eq, Bool.and_eq_true, List.cons.injEq]
      by_cases hxy : x < y
      · simp [hxy, show x ≠ y by omega, ih']
      · by_cases hyx : y < x
        · have hne : x ≠ y := by omega
          simp [hxy, hyx, hne]
        · have hxy' : x = y := by omega
          subst hxy'
          constructor
          · intro h
            have happ : natListLeLog (xs ++ r1) (ys ++ r2) = true := by
              rcases h with h | ⟨-, h⟩
              · omega
              · exact h
            rcases ih'.mp happ with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨Or.inr ⟨rfl, h1⟩, fun hh => h2 (by simpa using hh)⟩
            · exact Or.inr ⟨⟨rfl, h1⟩, h2⟩
          · intro h
            rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have hxy2 : natListLeLog xs ys = true := by
                rcases h1 with hlt | ⟨-, h1⟩
                · omega
                · exact h1
              have hne : xs ≠ ys := fun hh => h2 (by rw [hh])
              exact Or.inr ⟨rfl, ih'.mpr (Or.inl ⟨hxy2, hne⟩)⟩
            · have hxy2 : xs = ys := h1.2
              exact Or.inr ⟨rfl, ih'.mpr (Or.inr ⟨hxy2, h2⟩)⟩

/-- The flattened entry stream comparison is `entryStreamLeLog`. -/
theorem entryStreamLeLog_iff : ∀ (es1 es2 : List Entry) (c1 c2 : Nat),
    entryStreamLeLog es1 es2 c1 c2 = true ↔
      natListLeLog (es1.flatMap entryKey ++ [c1]) (es2.flatMap entryKey ++ [c2]) = true := by
  intro es1
  induction es1 with
  | nil =>
    intro es2 c1 c2
    cases es2 with
    | nil =>
      simp [entryStreamLeLog, natListLeLog]
      constructor <;> intro h <;> omega
    | cons b bs =>
      simp [entryStreamLeLog, entryKey, strKey, natListLeLog, List.flatMap_cons]
      constructor <;> intro h <;> omega
  | cons a as ih =>
    intro es2 c1 c2
    cases es2 with
    | nil =>
      simp [entryStreamLeLog, entryKey, strKey, natListLeLog, List.flatMap_cons]
    | cons b bs =>
      have hcmdlen : a.cmd.length = a.cmd.toList.length ∧ b.cmd.length = b.cmd.toList.length :=
        ⟨rfl, rfl⟩
      have hflat : ((a :: as).flatMap entryKey ++ [c1]) =
          (a.term :: a.cmd.toList.length :: (a.cmd.toList.map Char.toNat)) ++
            (as.flatMap entryKey ++ [c1]) := by
        simp [List.flatMap_cons, entryKey, strKey, List.append_assoc]
      have hflat2 : ((b :: bs).flatMap entryKey ++ [c2]) =
          (b.term :: b.cmd.toList.length :: (b.cmd.toList.map Char.toNat)) ++
            (bs.flatMap entryKey ++ [c2]) := by
        simp [List.flatMap_cons, entryKey, strKey, List.append_assoc]
      rw [hflat, hflat2]
      -- Unfold two cons steps on both sides via the append lemma at the
      -- entry-key level, splitting on term / length / chars.
      by_cases hterm : a.term ≠ b.term
      · have h1 : entryStreamLeLog (a :: as) (b :: bs) c1 c2 = (a.term < b.term) := by
          simp [entryStreamLeLog, hterm]
        rw [h1]
        simp [natListLeLog, hterm]
      · have hterm' : a.term = b.term := Classical.byContradiction (fun hcon => hterm hcon)
        rw [hterm']
        by_cases hlen : a.cmd.length ≠ b.cmd.length
        · have h1 : entryStreamLeLog (a :: as) (b :: bs) c1 c2 =
              (a.cmd.length < b.cmd.length) := by
            simp [entryStreamLeLog, hterm', hlen]
          have hlenLne : a.cmd.toList.length ≠ b.cmd.toList.length := by
            rw [← hcmdlen.1, ← hcmdlen.2]; exact hlen
          rw [h1, ← hcmdlen.1, ← hcmdlen.2]
          simp only [List.cons_append, natListLeLog, Bool.or_eq_true, decide_eq_true_eq,
            beq_iff_eq, Bool.and_eq_true]
          constructor <;> intro h
          · exact Or.inr ⟨trivial, Or.inl h⟩
          · rcases h with h | ⟨-, h | ⟨h, -⟩⟩
            · omega
            · exact h
            · omega
        · have hlen' : a.cmd.length = b.cmd.length :=
            Classical.byContradiction (fun hcon => hlen hcon)
          have hlenL : a.cmd.toList.length = b.cmd.toList.length := by
            rw [← hcmdlen.1, ← hcmdlen.2]; exact hlen'
          have hchars_len : (a.cmd.toList.map Char.toNat).length =
              (b.cmd.toList.map Char.toNat).length := by
            rw [List.length_map, List.length_map, hlenL]
          -- First two elements equal; reduce to the chars append comparison.
          have h2 : natListLeLog
              ((b.term :: a.cmd.toList.length :: (a.cmd.toList.map Char.toNat)) ++
                (as.flatMap entryKey ++ [c1]))
              ((b.term :: b.cmd.toList.length :: (b.cmd.toList.map Char.toNat)) ++
                (bs.flatMap entryKey ++ [c2])) = true ↔
              natListLeLog ((a.cmd.toList.map Char.toNat) ++ (as.flatMap entryKey ++ [c1]))
                ((b.cmd.toList.map Char.toNat) ++ (bs.flatMap entryKey ++ [c2])) = true := by
            rw [hlenL]
            simp [List.cons_append, natListLeLog]
          rw [h2, natListLeLog_append_eq_len hchars_len]
          by_cases hcmd : a.cmd ≠ b.cmd
          · have hchars_ne : (a.cmd.toList.map Char.toNat) ≠
                (b.cmd.toList.map Char.toNat) := by
              intro hh
              apply hcmd
              have htoList : a.cmd.toList = b.cmd.toList :=
                map_toNat_inj _ _ hh
              exact String.toList_inj.1 htoList
            have hstream : entryStreamLeLog (a :: as) (b :: bs) c1 c2 =
                natListLeLog (a.cmd.toList.map Char.toNat)
                  (b.cmd.toList.map Char.toNat) := by
              simp [entryStreamLeLog, hterm', hcmd, hlen']
            rw [hstream]
            constructor
            · intro h
              exact Or.inl ⟨h, hchars_ne⟩
            · intro h
              rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact h1
              · exact absurd h1 hchars_ne
          · have hcmd' : a.cmd = b.cmd :=
              Classical.byContradiction (fun hcon => hcmd hcon)
            have hstream : entryStreamLeLog (a :: as) (b :: bs) c1 c2 =
                entryStreamLeLog as bs c1 c2 := by
              simp [entryStreamLeLog, hterm', hcmd', hlen']
            rw [hstream, ih, hcmd']
            simp [natListLeLog_refl]

/-- `packetLeLog` is the `packetKey` lexicographic order. -/
theorem packetLeLog_iff (p q : Packet) :
    packetLeLog p q = true ↔ packetKey p ≤ packetKey q := by
  rw [← natListLeLog_eq_true_iff]
  obtain ⟨ps, pd, pm⟩ := p
  obtain ⟨qs, qd, qm⟩ := q
  by_cases hsrc : ps ≠ qs
  · by_cases hlt : ps < qs
    · simp [packetLeLog, packetKey, hsrc, hlt, natListLeLog]
    · simp [packetLeLog, packetKey, hsrc, hlt, natListLeLog]
  · have hsrc'' : ps = qs := Classical.byContradiction (fun hcon => hsrc hcon)
    subst hsrc''
    by_cases hdst : pd ≠ qd
    · by_cases hlt : pd < qd
      · simp [packetLeLog, packetKey, hdst, hlt, natListLeLog]
      · simp [packetLeLog, packetKey, hdst, hlt, natListLeLog]
    · have hdst'' : pd = qd := Classical.byContradiction (fun hcon => hdst hcon)
      subst hdst''
      have hbne : ∀ a : Nat, (a != a) = false := fun a => by simp
      simp only [packetLeLog, hbne, Bool.false_eq_true, ↓reduceIte]
      have hmsg : natListLeLog (packetKey ⟨ps, pd, pm⟩) (packetKey ⟨ps, pd, qm⟩) = true ↔
          natListLeLog (msgKey pm) (msgKey qm) = true := by
        simp [packetKey, natListLeLog]
      rw [hmsg]
      cases pm with
      | requestVote t li lt =>
        cases qm with
        | requestVote t' li' lt' => simp [packetLeLog, msgKey, natListLeLog]
        | vote t' g' => simp [packetLeLog, msgKey, natListLeLog]
        | appendEntries t' pi' pt' es' c' => simp [packetLeLog, msgKey, natListLeLog]
        | appendReply t' s' i' => simp [packetLeLog, msgKey, natListLeLog]
      | vote t g =>
        cases qm with
        | requestVote t' li' lt' => simp [packetLeLog, msgKey, natListLeLog]
        | vote t' g' => simp [packetLeLog, msgKey, natListLeLog]
        | appendEntries t' pi' pt' es' c' => simp [packetLeLog, msgKey, natListLeLog]
        | appendReply t' s' i' => simp [packetLeLog, msgKey, natListLeLog]
      | appendEntries t pi pt es c =>
        cases qm with
        | requestVote t' li' lt' => simp [packetLeLog, msgKey, natListLeLog]
        | vote t' g' => simp [packetLeLog, msgKey, natListLeLog]
        | appendEntries t' pi' pt' es' c' =>
          simp only [packetLeLog, msgKey, List.append_assoc]
          by_cases hhead : ([t, pi, pt, es.size] : List Nat) = [t', pi', pt', es'.size]
          · have hlen4 : ([2, t, pi, pt, es.size] : List Nat).length =
                ([2, t', pi', pt', es'.size] : List Nat).length := by simp
            have h2eq : ([2, t, pi, pt, es.size] : List Nat) =
                [2, t', pi', pt', es'.size] := by rw [hhead]
            rw [natListLeLog_append_eq_len hlen4]
            simp [hhead, h2eq, entryStreamLeLog_iff]
          · have hlen4 : ([2, t, pi, pt, es.size] : List Nat).length =
                ([2, t', pi', pt', es'.size] : List Nat).length := by simp
            rw [natListLeLog_append_eq_len hlen4]
            simp [hhead, natListLeLog]
        | appendReply t' s' i' => simp [packetLeLog, msgKey, natListLeLog]
      | appendReply t s i =>
        cases qm with
        | requestVote t' li' lt' => simp [packetLeLog, msgKey, natListLeLog]
        | vote t' g' => simp [packetLeLog, msgKey, natListLeLog]
        | appendEntries t' pi' pt' es' c' => simp [packetLeLog, msgKey, natListLeLog]
        | appendReply t' s' i' => simp [packetLeLog, msgKey, natListLeLog]

theorem packetLeLog_trans {a b c : Packet} (h1 : packetLeLog a b = true)
    (h2 : packetLeLog b c = true) : packetLeLog a c = true :=
  (packetLeLog_iff a c).2 (List.le_trans ((packetLeLog_iff a b).1 h1)
    ((packetLeLog_iff b c).1 h2))

theorem packetLeLog_total (a b : Packet) :
    packetLeLog a b = true ∨ packetLeLog b a = true := by
  rcases List.le_total (packetKey a) (packetKey b) with h | h
  · exact Or.inl ((packetLeLog_iff a b).2 h)
  · exact Or.inr ((packetLeLog_iff b a).2 h)

theorem packetLeLog_antisymm {a b : Packet} (h1 : packetLeLog a b = true)
    (h2 : packetLeLog b a = true) : a = b :=
  packetKey_inj (List.le_antisymm ((packetLeLog_iff a b).1 h1)
    ((packetLeLog_iff b a).1 h2))

/-! ## Canonical packet lists: `sortPacketsLog` and `insertPacketsLog` -/
theorem mem_sortDedup : ∀ (l : List Packet) (x : Packet),
    x ∈ sortPacketsLog.dedup l ↔ x ∈ l := by
  intro l
  induction l with
  | nil => intro x; simp [sortPacketsLog.dedup]
  | cons p qs ih =>
    cases qs with
    | nil => intro x; simp [sortPacketsLog.dedup]
    | cons q rest =>
      intro x
      by_cases hpq : p = q
      · subst hpq
        simp only [sortPacketsLog.dedup, beq_self_eq_true, ↓reduceIte]
        rw [ih x]
        simp
      · have hbeq : (p == q) = false := by simp [hpq]
        simp only [sortPacketsLog.dedup, hbeq, Bool.false_eq_true, ↓reduceIte,
          List.mem_cons]
        rw [ih x]
        simp

theorem pairwise_sortDedup_of_pairwise : ∀ (l : List Packet),
    l.Pairwise (fun a b => packetLeLog a b = true) →
    (sortPacketsLog.dedup l).Pairwise (fun a b => packetLeLog a b = true) := by
  intro l
  induction l with
  | nil => intro _; simp [sortPacketsLog.dedup]
  | cons p qs ih =>
    cases qs with
    | nil => intro _; simp [sortPacketsLog.dedup]
    | cons q rest =>
      intro hpw
      rw [List.pairwise_cons] at hpw
      obtain ⟨hpq_rest, hqr_pw⟩ := hpw
      by_cases hpq : p = q
      · subst hpq
        simp only [sortPacketsLog.dedup, beq_self_eq_true, ↓reduceIte]
        exact ih hqr_pw
      · have hbeq : (p == q) = false := by simp [hpq]
        simp only [sortPacketsLog.dedup, hbeq, Bool.false_eq_true, ↓reduceIte]
        rw [List.pairwise_cons]
        refine ⟨fun y hy => hpq_rest y ?_, ih hqr_pw⟩
        rw [mem_sortDedup] at hy
        exact hy

theorem nodup_sortDedup_of_pairwise : ∀ (l : List Packet),
    l.Pairwise (fun a b => packetLeLog a b = true) →
    (sortPacketsLog.dedup l).Nodup := by
  intro l
  induction l with
  | nil => intro _; simp [sortPacketsLog.dedup]
  | cons p qs ih =>
    cases qs with
    | nil => intro _; simp [sortPacketsLog.dedup]
    | cons q rest =>
      intro hpw
      rw [List.pairwise_cons] at hpw
      obtain ⟨hpq_rest, hqr_pw⟩ := hpw
      have hqr_pw' := hqr_pw
      rw [List.pairwise_cons] at hqr_pw'
      obtain ⟨hq_rest, hrest_pw⟩ := hqr_pw'
      by_cases hpq : p = q
      · subst hpq
        simp only [sortPacketsLog.dedup, beq_self_eq_true, ↓reduceIte]
        exact ih hqr_pw
      · have hbeq : (p == q) = false := by simp [hpq]
        simp only [sortPacketsLog.dedup, hbeq, Bool.false_eq_true, ↓reduceIte]
        rw [List.nodup_cons]
        refine ⟨?_, ih hqr_pw⟩
        intro hp_mem
        rw [mem_sortDedup] at hp_mem
        rcases List.mem_cons.mp hp_mem with h | h
        · exact hpq h
        · have h1 : packetLeLog p q = true := hpq_rest q (List.mem_cons_self)
          have h2 : packetLeLog q p = true := hq_rest p h
          exact hpq (packetLeLog_antisymm h1 h2)

theorem sortPacketsLog_eq_dedup (ps : List Packet) :
    sortPacketsLog ps = sortPacketsLog.dedup (ps.mergeSort packetLeLog) := rfl

theorem pairwise_mergeSort_packetLeLog (ps : List Packet) :
    (ps.mergeSort packetLeLog).Pairwise (fun a b => packetLeLog a b = true) := by
  apply List.pairwise_mergeSort (le := packetLeLog)
  · intro a b c h1 h2
    exact packetLeLog_trans h1 h2
  · intro a b
    rcases packetLeLog_total a b with h | h <;> simp [h]

theorem mem_sortPacketsLog {x : Packet} {ps : List Packet} :
    x ∈ sortPacketsLog ps ↔ x ∈ ps := by
  rw [sortPacketsLog_eq_dedup, mem_sortDedup]
  exact (List.mergeSort_perm ps packetLeLog).mem_iff

theorem pairwise_sortPacketsLog (ps : List Packet) :
    (sortPacketsLog ps).Pairwise (fun a b => packetLeLog a b = true) := by
  rw [sortPacketsLog_eq_dedup]
  exact pairwise_sortDedup_of_pairwise _ (pairwise_mergeSort_packetLeLog ps)

theorem nodup_sortPacketsLog (ps : List Packet) :
    (sortPacketsLog ps).Nodup := by
  rw [sortPacketsLog_eq_dedup]
  exact nodup_sortDedup_of_pairwise _ (pairwise_mergeSort_packetLeLog ps)

/-- Two duplicate-free packet lists, both sorted by `packetLeLog`, with the
same members are equal. -/
theorem eq_of_nodup_pairwise_mem {l1 l2 : List Packet} (h1n : l1.Nodup) (h2n : l2.Nodup)
    (h1p : l1.Pairwise (fun a b => packetLeLog a b = true))
    (h2p : l2.Pairwise (fun a b => packetLeLog a b = true))
    (hmem : ∀ x, x ∈ l1 ↔ x ∈ l2) : l1 = l2 :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => packetLeLog_antisymm h1 h2) h1p h2p
    ((List.perm_ext_iff_of_nodup h1n h2n).2 hmem)

theorem sortPacketsLog_eq_of_mem_iff {ps qs : List Packet}
    (h : ∀ x, x ∈ ps ↔ x ∈ qs) : sortPacketsLog ps = sortPacketsLog qs :=
  eq_of_nodup_pairwise_mem (nodup_sortPacketsLog ps) (nodup_sortPacketsLog qs)
    (pairwise_sortPacketsLog ps) (pairwise_sortPacketsLog qs)
    (fun x => by rw [mem_sortPacketsLog, mem_sortPacketsLog]; exact h x)

/-- A duplicate-free sorted packet list is its own sort. -/
theorem sortPacketsLog_of_nodup_pairwise {l : List Packet} (hn : l.Nodup)
    (hp : l.Pairwise (fun a b => packetLeLog a b = true)) :
    sortPacketsLog l = l :=
  eq_of_nodup_pairwise_mem (nodup_sortPacketsLog l) hn
    (pairwise_sortPacketsLog l) hp
    (fun x => mem_sortPacketsLog)

theorem packetLeLog_eq_false_of_not {p q : Packet}
    (h : ¬ packetLeLog p q = true) : packetLeLog p q = false := by
  cases hb : packetLeLog p q with
  | false => rfl
  | true => exact (h hb).elim

theorem mem_insertGo {p : Packet} : ∀ (ps : List Packet) (x : Packet),
    x ∈ insertPacketsLog.go p ps ↔ x = p ∨ x ∈ ps := by
  intro ps
  induction ps with
  | nil => intro x; simp [insertPacketsLog.go]
  | cons q qs ih =>
    intro x
    by_cases hpq : p = q
    · subst hpq
      simp [insertPacketsLog.go]
    · have hbeq : (p == q) = false := by simp [hpq]
      by_cases hle : packetLeLog p q = true
      · simp [insertPacketsLog.go, hbeq, hle, List.mem_cons]
      · have hle2 : packetLeLog p q = false := packetLeLog_eq_false_of_not hle
        simp only [insertPacketsLog.go, hbeq, hle2, Bool.false_eq_true, ↓reduceIte,
          List.mem_cons]
        rw [ih x]
        constructor <;> intro h <;> rcases h with h | h | h <;> simp_all [List.mem_cons]

theorem pairwise_insertGo {p : Packet} : ∀ (ps : List Packet),
    ps.Pairwise (fun a b => packetLeLog a b = true) →
    (insertPacketsLog.go p ps).Pairwise (fun a b => packetLeLog a b = true) := by
  intro ps
  induction ps with
  | nil => intro _; simp [insertPacketsLog.go]
  | cons q qs ih =>
    intro hpw
    rw [List.pairwise_cons] at hpw
    obtain ⟨hq_rest, hqs_pw⟩ := hpw
    by_cases hpq : p = q
    · subst hpq
      simp only [insertPacketsLog.go, beq_self_eq_true, ↓reduceIte]
      exact List.pairwise_cons.mpr ⟨hq_rest, hqs_pw⟩
    · have hbeq : (p == q) = false := by simp [hpq]
      by_cases hle : packetLeLog p q = true
      · simp only [insertPacketsLog.go, hbeq, hle, Bool.false_eq_true, ↓reduceIte]
        rw [List.pairwise_cons]
        refine ⟨fun y hy => ?_, List.pairwise_cons.mpr ⟨hq_rest, hqs_pw⟩⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hle
        · exact packetLeLog_trans hle (hq_rest y hy)
      · have hle2 : packetLeLog p q = false := packetLeLog_eq_false_of_not hle
        have hqp : packetLeLog q p = true := by
          rcases packetLeLog_total q p with h | h
          · exact h
          · rw [hle2] at h; simp at h
        simp only [insertPacketsLog.go, hbeq, hle2, Bool.false_eq_true, ↓reduceIte]
        rw [List.pairwise_cons]
        refine ⟨fun y hy => ?_, ih hqs_pw⟩
        rw [mem_insertGo] at hy
        rcases hy with rfl | hy
        · exact hqp
        · exact hq_rest y hy

theorem nodup_insertGo {p : Packet} : ∀ (ps : List Packet),
    ps.Nodup → ps.Pairwise (fun a b => packetLeLog a b = true) →
    (insertPacketsLog.go p ps).Nodup := by
  intro ps
  induction ps with
  | nil => intro _ _; simp [insertPacketsLog.go]
  | cons q qs ih =>
    intro hn hpw
    rw [List.nodup_cons] at hn
    obtain ⟨hq_notin, hqs_n⟩ := hn
    rw [List.pairwise_cons] at hpw
    obtain ⟨hq_rest, hqs_pw⟩ := hpw
    by_cases hpq : p = q
    · subst hpq
      simp only [insertPacketsLog.go, beq_self_eq_true, ↓reduceIte]
      exact List.nodup_cons.mpr ⟨hq_notin, hqs_n⟩
    · have hbeq : (p == q) = false := by simp [hpq]
      by_cases hle : packetLeLog p q = true
      · simp only [insertPacketsLog.go, hbeq, hle, Bool.false_eq_true, ↓reduceIte]
        rw [List.nodup_cons]
        refine ⟨fun hp_mem => ?_, List.nodup_cons.mpr ⟨hq_notin, hqs_n⟩⟩
        rcases List.mem_cons.mp hp_mem with h | h
        · exact hpq h
        · have h1 : packetLeLog q p = true := hq_rest p h
          exact hpq (packetLeLog_antisymm hle h1)
      · have hle2 : packetLeLog p q = false := packetLeLog_eq_false_of_not hle
        simp only [insertPacketsLog.go, hbeq, hle2, Bool.false_eq_true, ↓reduceIte]
        rw [List.nodup_cons]
        refine ⟨fun hq_mem => ?_, ih hqs_n hqs_pw⟩
        rw [mem_insertGo] at hq_mem
        rcases hq_mem with h | h
        · exact hpq h.symm
        · exact hq_notin h

theorem insertPacketsLog_cons (ps : List Packet) (p : Packet) (rest : List Packet) :
    insertPacketsLog ps (p :: rest) =
      insertPacketsLog (insertPacketsLog.go p ps) rest := rfl

theorem mem_insertPacketsLog {x : Packet} (ps out : List Packet) :
    x ∈ insertPacketsLog ps out ↔ x ∈ ps ∨ x ∈ out := by
  induction out generalizing ps with
  | nil => simp [insertPacketsLog]
  | cons p rest ih =>
    rw [insertPacketsLog_cons, ih, mem_insertGo]
    simp [List.mem_cons, or_assoc, or_left_comm]

/-- Inserting packets into a sorted duplicate-free list gives the sort of
the union list. -/
theorem insertPacketsLog_eq_sort : ∀ (out ps : List Packet), ps.Nodup →
    ps.Pairwise (fun a b => packetLeLog a b = true) →
    insertPacketsLog ps out = sortPacketsLog (ps ++ out) := by
  intro out
  induction out with
  | nil =>
    intro ps hn hp
    simp [insertPacketsLog, sortPacketsLog_of_nodup_pairwise hn hp]
  | cons p rest ih =>
    intro ps hn hp
    rw [insertPacketsLog_cons]
    have hgo_n : (insertPacketsLog.go p ps).Nodup := nodup_insertGo ps hn hp
    have hgo_p : (insertPacketsLog.go p ps).Pairwise
        (fun a b => packetLeLog a b = true) := pairwise_insertGo ps hp
    rw [ih _ hgo_n hgo_p]
    apply sortPacketsLog_eq_of_mem_iff
    intro x
    rw [List.mem_append, List.mem_append, mem_insertGo]
    simp [List.mem_cons, or_assoc, or_left_comm]


/-! ## The node permutations of `cfgLog` -/

theorem groupLog_cfgLog_eq : groupLog cfgLog =
    [[0, 1, 2], [1, 0, 2], [1, 2, 0], [0, 2, 1], [2, 0, 1], [2, 1, 0]] := by
  decide

theorem group_cases {π : List Nat} (hπ : π ∈ groupLog cfgLog) :
    π = [0, 1, 2] ∨ π = [1, 0, 2] ∨ π = [1, 2, 0] ∨
      π = [0, 2, 1] ∨ π = [2, 0, 1] ∨ π = [2, 1, 0] := by
  rw [groupLog_cfgLog_eq] at hπ
  simpa using hπ

theorem group_length {π : List Nat} (hπ : π ∈ groupLog cfgLog) : π.length = 3 := by
  rcases group_cases hπ with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem group_nodup {π : List Nat} (hπ : π ∈ groupLog cfgLog) : π.Nodup := by
  rcases group_cases hπ with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem group_mem_lt3 {π : List Nat} (hπ : π ∈ groupLog cfgLog) :
    ∀ x ∈ π, x < 3 := by
  rcases group_cases hπ with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem group_mem_range3 {π : List Nat} (hπ : π ∈ groupLog cfgLog) :
    ∀ a < 3, a ∈ π := by
  rcases group_cases hπ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    intro a ha <;> (rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl) <;> decide

theorem imgLog_of_ge {π : List Nat} {a : Nat} (hπ : π.length ≤ a) :
    imgLog π a = a := by
  unfold imgLog List.getD
  rw [List.getElem?_eq_none_iff.mpr hπ]
  rfl

theorem imgLog_injective {π : List Nat} (hπ : π ∈ groupLog cfgLog) :
    Function.Injective (imgLog π) := by
  intro a b hab
  by_cases ha : a < 3
  · by_cases hb : b < 3
    · rcases group_cases hπ with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl) <;>
        (rcases (show b = 0 ∨ b = 1 ∨ b = 2 by omega) with rfl | rfl | rfl) <;>
        simp [imgLog] at hab ⊢ <;> omega
    · have hlen : π.length = 3 := group_length hπ
      rw [imgLog_of_ge (a := b) (by omega)] at hab
      have himg : imgLog π a < 3 := by
        rcases group_cases hπ with rfl | rfl | rfl | rfl | rfl | rfl <;>
          (rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl) <;> decide
      omega
  · by_cases hb : b < 3
    · have hlen : π.length = 3 := group_length hπ
      rw [imgLog_of_ge (a := a) (by omega)] at hab
      have himg : imgLog π b < 3 := by
        rcases group_cases hπ with rfl | rfl | rfl | rfl | rfl | rfl <;>
          (rcases (show b = 0 ∨ b = 1 ∨ b = 2 by omega) with rfl | rfl | rfl) <;> decide
      omega
    · have hlen : π.length = 3 := group_length hπ
      rw [imgLog_of_ge (a := a) (by omega), imgLog_of_ge (a := b) (by omega)] at hab
      exact hab

theorem imgLog_lt3 {π : List Nat} (hπ : π ∈ groupLog cfgLog) {a : Nat} (ha : a < 3) :
    imgLog π a < 3 := by
  rcases group_cases hπ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl) <;> decide

theorem preLog_lt3 {π : List Nat} (hπ : π ∈ groupLog cfgLog) {a : Nat} (ha : a < 3) :
    preLog π a < 3 := by
  rcases group_cases hπ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl) <;> decide

theorem preLog_imgLog {π : List Nat} (hπ : π ∈ groupLog cfgLog) {a : Nat} (ha : a < 3) :
    preLog π (imgLog π a) = a := by
  rcases group_cases hπ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl) <;> decide

theorem imgLog_preLog {π : List Nat} (hπ : π ∈ groupLog cfgLog) {a : Nat} (ha : a < 3) :
    imgLog π (preLog π a) = a := by
  rcases group_cases hπ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl) <;> decide

theorem preLog_ne_of_ge {π : List Nat} (hπ : π ∈ groupLog cfgLog)
    {q k : Nat} (hq : 3 ≤ q) (hk : k < 3) : preLog π q ≠ k := by
  have hq0 : q ≠ 0 := by omega
  have hq1 : q ≠ 1 := by omega
  have hq2 : q ≠ 2 := by omega
  rcases group_cases hπ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl) <;>
    simp [preLog, List.idxOf, List.findIdx, List.findIdx.go, hq0, hq1, hq2,
      show ¬((0 : Nat) = q) from fun h => hq0 h.symm,
      show ¬((1 : Nat) = q) from fun h => hq1 h.symm,
      show ¬((2 : Nat) = q) from fun h => hq2 h.symm]

/-- Composition of two group permutations, as a list over `range 3`. -/
def permComp (π σ : List Nat) : List Nat :=
  (List.range 3).map fun i => imgLog σ (imgLog π i)

theorem permComp_mem_group {π σ : List Nat} (hπ : π ∈ groupLog cfgLog)
    (hσ : σ ∈ groupLog cfgLog) : permComp π σ ∈ groupLog cfgLog := by
  rw [groupLog_cfgLog_eq]
  rcases group_cases hπ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases group_cases hσ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

theorem imgLog_permComp {π σ : List Nat} (hπ : π ∈ groupLog cfgLog)
    (hσ : σ ∈ groupLog cfgLog) (i : Nat) :
    imgLog (permComp π σ) i = imgLog σ (imgLog π i) := by
  by_cases hi : i < 3
  · rcases group_cases hπ with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases group_cases hσ with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl) <;> decide
  · have h1 : imgLog π i = i :=
      imgLog_of_ge (a := i) (by rw [group_length hπ]; omega)
    rw [h1]
    have h2 : (permComp π σ).length ≤ i := by
      rw [group_length (permComp_mem_group hπ hσ)]; omega
    rw [imgLog_of_ge h2, imgLog_of_ge (a := i) (by rw [group_length hσ]; omega)]

theorem preLog_permComp {π σ : List Nat} (hπ : π ∈ groupLog cfgLog)
    (hσ : σ ∈ groupLog cfgLog) {j : Nat} (hj : j < 3) :
    preLog (permComp π σ) j = preLog π (preLog σ j) := by
  have hcomp := permComp_mem_group hπ hσ
  apply imgLog_injective hcomp
  rw [imgLog_preLog hcomp hj, imgLog_permComp hπ hσ,
    imgLog_preLog hπ (preLog_lt3 hσ hj), imgLog_preLog hσ hj]

theorem permComp_id_left {π : List Nat} (hπ : π ∈ groupLog cfgLog) :
    permComp [0, 1, 2] π = π := by
  rcases group_cases hπ with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem permComp_id_right {π : List Nat} (hπ : π ∈ groupLog cfgLog) :
    permComp π [0, 1, 2] = π := by
  rcases group_cases hπ with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The identity permutation renamed back: for `i < 3`, `imgLog [0,1,2] i = i`
and `preLog [0,1,2] i = i` (both by the concrete-case lemmas above). -/
theorem imgLog_id_of_lt3 {i : Nat} (hi : i < 3) : imgLog [0, 1, 2] i = i := by
  (rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl) <;> decide

theorem preLog_id_of_lt3 {i : Nat} (hi : i < 3) : preLog [0, 1, 2] i = i := by
  (rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl) <;> decide

/-! ## `peerVal` is the map lookup -/

theorem exists_zip_eq_of_mem {peers : List Nat} {vals : List (Option Nat)} {k : Nat}
    (hlen : vals.length = peers.length) (hk : k ∈ peers) :
    ∃ v, (k, v) ∈ peers.zip vals := by
  induction peers generalizing vals with
  | nil => simp at hk
  | cons p ps ih =>
    cases vals with
    | nil => simp at hlen
    | cons v vs =>
      rcases List.mem_cons.mp hk with rfl | hk
      · exact ⟨v, List.mem_cons_self⟩
      · obtain ⟨w, hw⟩ := ih (by simpa using hlen) hk
        exact ⟨w, List.mem_cons_of_mem _ hw⟩

theorem peerVal_eq_get?_mapOfPeers : ∀ {peers : List Nat} {vals : List (Option Nat)}
    {k : Nat}, peers.Nodup → vals.length = peers.length →
    peerVal peers vals k = (mapOfPeers peers vals).get? k := by
  intro peers
  induction peers with
  | nil =>
    intro vals k _ hlen
    have : vals = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
    subst this
    rfl
  | cons p ps ih =>
    intro vals k hnd hlen
    cases vals with
    | nil => simp at hlen
    | cons v vs =>
      have hnd_ps : ps.Nodup := (List.nodup_cons.mp hnd).2
      have hlen_ps : vs.length = ps.length := by simpa using hlen
      by_cases hpk : p = k
      · subst hpk
        have h1 : peerVal (p :: ps) (v :: vs) p = v := by
          simp [peerVal]
        rw [h1]
        exact (get?_mapOfPeers_of_mem hnd (by simpa using hlen)
          (List.mem_cons_self)).symm
      · have hpeer : peerVal (p :: ps) (v :: vs) k = peerVal ps vs k := by
          simp [peerVal, hpk]
        rw [hpeer, ih hnd_ps hlen_ps]
        by_cases hk : k ∈ ps
        · obtain ⟨w, hw⟩ := exists_zip_eq_of_mem hlen_ps hk
          rw [get?_mapOfPeers_of_mem hnd_ps hlen_ps hw,
            get?_mapOfPeers_of_mem hnd (by simpa using hlen)
              (List.mem_cons_of_mem _ hw)]
        · have hk2 : k ∉ p :: ps := by
            intro hmem
            rcases List.mem_cons.mp hmem with h | h
            · exact hpk h.symm
            · exact hk h
          rw [get?_mapOfPeers_of_not_mem hk2, get?_mapOfPeers_of_not_mem hk]

theorem keys_mapOfPeers_subset (peers : List Nat) (vals : List (Option Nat)) :
    ∀ k ∈ (mapOfPeers peers vals).keys, k ∈ peers := by
  intro k hk
  refine Classical.byContradiction (fun hknot => ?_)
  have hsorted : (mapOfPeers peers vals).Sorted :=
    foldl_insertStep_sorted _ _ sorted_empty
  have hnone : (mapOfPeers peers vals).get? k = none :=
    get?_mapOfPeers_of_not_mem hknot
  exact (Leanto.Map.get?_eq_none_iff hsorted).mp hnone hk

theorem sorted_mapOfPeers (peers : List Nat) (vals : List (Option Nat)) :
    (mapOfPeers peers vals).Sorted :=
  foldl_insertStep_sorted _ _ sorted_empty


/-! ## Renaming explorer nodes and per-peer maps -/

theorem mem_mergeSort_map_img_pre {π : List Nat} (hπ : π ∈ groupLog cfgLog)
    {peers : List Nat} (hpeers : ∀ x ∈ peers, x < 3) (q : Nat) :
    q ∈ (peers.map (imgLog π)).mergeSort (· ≤ ·) ↔ preLog π q ∈ peers := by
  rw [(List.mergeSort_perm _ _).mem_iff, List.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [preLog_imgLog hπ (hpeers p hp)]
    exact hp
  · intro hpre
    refine ⟨preLog π q, hpre, ?_⟩
    by_cases hq : q < 3
    · exact imgLog_preLog hπ hq
    · have hpre3 : preLog π q < 3 := hpeers _ hpre
      have : preLog π q ≠ preLog π q := by
        have hmem : q ∈ π := by
          have hlen : π.length = 3 := group_length hπ
          have hlt : π.idxOf q < π.length := by rw [hlen]; exact hpre3
          have hget : π[π.idxOf q]'hlt = q := List.getElem_idxOf hlt
          rw [← hget]
          exact List.getElem_mem hlt
        have := group_mem_lt3 hπ q hmem
        omega
      exact absurd rfl this

/-- The per-peer map of a renamed node: values at renamed peers, via
`preLog` lookups in the original map. -/
def renMap (π : List Nat) (peers : List Nat) (m : Leanto.Map Nat Nat) :
    Leanto.Map Nat Nat :=
  mapOfPeers ((peers.map (imgLog π)).mergeSort (· ≤ ·))
    (((peers.map (imgLog π)).mergeSort (· ≤ ·)).map fun q => m.get? (preLog π q))

theorem nodup_map_img {π : List Nat} (hπ : π ∈ groupLog cfgLog) :
    ∀ {peers : List Nat}, peers.Nodup → (peers.map (imgLog π)).Nodup := by
  intro peers
  induction peers with
  | nil => intro _; simp
  | cons a ps ih =>
    intro hnd
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, ih (List.nodup_cons.mp hnd).2⟩
    obtain ⟨b, hb, hba⟩ := List.mem_map.mp hmem
    have hba' : b = a := imgLog_injective hπ hba
    subst hba'
    exact (List.nodup_cons.mp hnd).1 hb

theorem nodup_mergeSort_map_img {π : List Nat} (hπ : π ∈ groupLog cfgLog)
    {peers : List Nat} (hnd : peers.Nodup) :
    ((peers.map (imgLog π)).mergeSort (· ≤ ·)).Nodup := by
  rw [(List.mergeSort_perm _ _).nodup_iff]
  exact nodup_map_img hπ hnd

theorem renMap_get?_eq {π : List Nat} (hπ : π ∈ groupLog cfgLog)
    {peers : List Nat} (hnd : peers.Nodup) (hpeers : ∀ x ∈ peers, x < 3)
    {m : Leanto.Map Nat Nat} (hsorted : m.Sorted)
    (hkeys : ∀ k ∈ m.keys, k ∈ peers) (q : Nat) :
    (renMap π peers m).get? q = m.get? (preLog π q) := by
  have hpeers' : ((peers.map (imgLog π)).mergeSort (· ≤ ·)).Nodup :=
    nodup_mergeSort_map_img hπ hnd
  by_cases hq : q ∈ (peers.map (imgLog π)).mergeSort (· ≤ ·)
  · unfold renMap
    exact get?_mapOfPeers_of_mem hpeers' (by simp)
      (mem_zip_map_get _ _ _ hq)
  · have hpre : preLog π q ∉ peers := by
      intro hh
      exact hq ((mem_mergeSort_map_img_pre hπ hpeers q).mpr hh)
    unfold renMap
    rw [get?_mapOfPeers_of_not_mem hq]
    exact ((Leanto.Map.get?_eq_none_iff hsorted).2
      (fun hkm => hpre (hkeys _ hkm))).symm

theorem renMap_getD {π : List Nat} (hπ : π ∈ groupLog cfgLog)
    {peers : List Nat} (hnd : peers.Nodup) (hpeers : ∀ x ∈ peers, x < 3)
    {m : Leanto.Map Nat Nat} (hsorted : m.Sorted)
    (hkeys : ∀ k ∈ m.keys, k ∈ peers) (q d : Nat) :
    (renMap π peers m).getD q d = m.getD (preLog π q) d := by
  simp [Leanto.Map.getD, renMap_get?_eq hπ hnd hpeers hsorted hkeys q]

/-- An explorer node renamed by `π`: ids mapped by `imgLog`, peers the
renamed peers re-sorted, per-peer maps via `renMap`. -/
def renNode (π : List Nat) (n : Node) : Node :=
  { n with
    id := imgLog π n.id,
    peers := (n.peers.map (imgLog π)).mergeSort (· ≤ ·),
    votedFor := n.votedFor.map (imgLog π),
    leader := n.leader.map (imgLog π),
    votes := n.votes.map (imgLog π),
    nextIndex := renMap π n.peers n.nextIndex,
    matchIndex := renMap π n.peers n.matchIndex }

/-- A protocol event renamed by `π` (host events at renamed nodes, packet
deliveries of renamed packets). -/
def renEvNode (π : List Nat) : Event → Event
  | .electionTimeout => .electionTimeout
  | .heartbeat => .heartbeat
  | .clientRequest cmd => .clientRequest cmd
  | .recv p => .recv (mapPacketLog π p)

theorem renNode_NodeWF {π : List Nat} {n : Node} (h : NodeWF n) :
    NodeWF (renNode π n) := by
  refine ⟨sorted_mapOfPeers _ _, sorted_mapOfPeers _ _, ?_, ?_⟩
  · intro k hk
    exact keys_mapOfPeers_subset _ _ k hk
  · intro k hk
    exact keys_mapOfPeers_subset _ _ k hk

theorem renNode_peers_of_good {π : List Nat} (hπ : π ∈ groupLog cfgLog)
    {n : Node} (hid : n.id < 3)
    (hpeers : n.peers = (List.range 3).filter (· != n.id)) :
    (renNode π n).peers =
      (List.range 3).filter (· != imgLog π n.id) := by
  generalize hgen : n.id = i
  rw [hgen] at hid hpeers
  have hidcases : i = 0 ∨ i = 1 ∨ i = 2 := by
    have hle : i ≤ 2 := Nat.le_of_lt_succ hid
    cases i with
    | zero => exact Or.inl rfl
    | succ i =>
      cases i with
      | zero => exact Or.inr (Or.inl rfl)
      | succ i =>
        cases i with
        | zero => exact Or.inr (Or.inr rfl)
        | succ i => simp at hle
  rcases group_cases hπ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hidcases with rfl | rfl | rfl <;>
    simp [renNode, hpeers, imgLog, show List.range 3 = [0, 1, 2] from rfl]

theorem nodeOfC_mapNodeLog_rel_renNode {π : List Nat} (hπ : π ∈ groupLog cfgLog)
    {nC : CNode} (hnd : nC.peers.Nodup) (hpeers : ∀ x ∈ nC.peers, x < 3)
    (hlen_next : nC.nextIndex.length = nC.peers.length)
    (hlen_match : nC.matchIndex.length = nC.peers.length) :
    NodeRel (nodeOfC (mapNodeLog π nC)) (renNode π (nodeOfC nC)) := by
  have hsorted_next : (mapOfPeers nC.peers nC.nextIndex).Sorted :=
    sorted_mapOfPeers _ _
  have hkeys_next : ∀ k ∈ (mapOfPeers nC.peers nC.nextIndex).keys, k ∈ nC.peers :=
    keys_mapOfPeers_subset _ _
  have hsorted_match : (mapOfPeers nC.peers nC.matchIndex).Sorted :=
    sorted_mapOfPeers _ _
  have hkeys_match : ∀ k ∈ (mapOfPeers nC.peers nC.matchIndex).keys, k ∈ nC.peers :=
    keys_mapOfPeers_subset _ _
  have hpeers'_nd : ((nC.peers.map (imgLog π)).mergeSort (· ≤ ·)).Nodup :=
    nodup_mergeSort_map_img hπ hnd
  refine ⟨by simp [nodeOfC, mapNodeLog, renNode], by simp [nodeOfC, mapNodeLog, renNode],
    by simp [nodeOfC, mapNodeLog, renNode], by simp [nodeOfC, mapNodeLog, renNode],
    by simp [nodeOfC, mapNodeLog, renNode], by simp [nodeOfC, mapNodeLog, renNode],
    by simp [nodeOfC, mapNodeLog, renNode], by simp [nodeOfC, mapNodeLog, renNode],
    by simp [nodeOfC, mapNodeLog, renNode], by simp [nodeOfC, mapNodeLog, renNode],
    ?_, ?_⟩
  · intro q
    by_cases hq : q ∈ (nC.peers.map (imgLog π)).mergeSort (· ≤ ·)
    · have h1 : (nodeOfC (mapNodeLog π nC)).nextIndex.get? q =
          peerVal nC.peers nC.nextIndex (preLog π q) := by
        show (mapOfPeers _ _).get? q = _
        have hmem : (q, peerVal nC.peers nC.nextIndex (preLog π q)) ∈
            ((nC.peers.map (imgLog π)).mergeSort (· ≤ ·)).zip
              (((nC.peers.map (imgLog π)).mergeSort (· ≤ ·)).map
                fun q => peerVal nC.peers nC.nextIndex (preLog π q)) :=
          mem_zip_map_get _ _ _ hq
        exact get?_mapOfPeers_of_mem hpeers'_nd (by simp [mapNodeLog, (List.mergeSort_perm _ _).length_eq, List.length_map]) hmem
      have h2 : (renNode π (nodeOfC nC)).nextIndex.get? q =
          (mapOfPeers nC.peers nC.nextIndex).get? (preLog π q) :=
        renMap_get?_eq hπ hnd hpeers hsorted_next hkeys_next q
      rw [h1, h2, peerVal_eq_get?_mapOfPeers hnd hlen_next]
    · have hpre : preLog π q ∉ nC.peers := by
        intro hh
        exact hq ((mem_mergeSort_map_img_pre hπ hpeers q).mpr hh)
      have h1 : (nodeOfC (mapNodeLog π nC)).nextIndex.get? q = none := by
        show (mapOfPeers _ _).get? q = none
        exact get?_mapOfPeers_of_not_mem hq
      have h2 : (renNode π (nodeOfC nC)).nextIndex.get? q =
          (mapOfPeers nC.peers nC.nextIndex).get? (preLog π q) :=
        renMap_get?_eq hπ hnd hpeers hsorted_next hkeys_next q
      rw [h1, h2, get?_mapOfPeers_of_not_mem hpre]
  · intro q
    by_cases hq : q ∈ (nC.peers.map (imgLog π)).mergeSort (· ≤ ·)
    · have h1 : (nodeOfC (mapNodeLog π nC)).matchIndex.get? q =
          peerVal nC.peers nC.matchIndex (preLog π q) := by
        show (mapOfPeers _ _).get? q = _
        have hmem : (q, peerVal nC.peers nC.matchIndex (preLog π q)) ∈
            ((nC.peers.map (imgLog π)).mergeSort (· ≤ ·)).zip
              (((nC.peers.map (imgLog π)).mergeSort (· ≤ ·)).map
                fun q => peerVal nC.peers nC.matchIndex (preLog π q)) :=
          mem_zip_map_get _ _ _ hq
        exact get?_mapOfPeers_of_mem hpeers'_nd (by simp [mapNodeLog, (List.mergeSort_perm _ _).length_eq, List.length_map]) hmem
      have h2 : (renNode π (nodeOfC nC)).matchIndex.get? q =
          (mapOfPeers nC.peers nC.matchIndex).get? (preLog π q) :=
        renMap_get?_eq hπ hnd hpeers hsorted_match hkeys_match q
      rw [h1, h2, peerVal_eq_get?_mapOfPeers hnd hlen_match]
    · have hpre : preLog π q ∉ nC.peers := by
        intro hh
        exact hq ((mem_mergeSort_map_img_pre hπ hpeers q).mpr hh)
      have h1 : (nodeOfC (mapNodeLog π nC)).matchIndex.get? q = none := by
        show (mapOfPeers _ _).get? q = none
        exact get?_mapOfPeers_of_not_mem hq
      have h2 : (renNode π (nodeOfC nC)).matchIndex.get? q =
          (mapOfPeers nC.peers nC.matchIndex).get? (preLog π q) :=
        renMap_get?_eq hπ hnd hpeers hsorted_match hkeys_match q
      rw [h1, h2, get?_mapOfPeers_of_not_mem hpre]

theorem mapNodeLog_peers_length (π : List Nat) (n : CNode) :
    (mapNodeLog π n).peers.length = n.peers.length := by
  simp [mapNodeLog, (List.mergeSort_perm _ _).length_eq]

theorem mapNodeLog_peers_of_good {π : List Nat} (hπ : π ∈ groupLog cfgLog)
    {n : CNode} (hid : n.id < 3)
    (hpeers : n.peers = (List.range 3).filter (· != n.id)) :
    (mapNodeLog π n).peers =
      (List.range 3).filter (· != imgLog π n.id) := by
  generalize hgen : n.id = i
  rw [hgen] at hid hpeers
  have hidcases : i = 0 ∨ i = 1 ∨ i = 2 := by
    have hle : i ≤ 2 := Nat.le_of_lt_succ hid
    cases i with
    | zero => exact Or.inl rfl
    | succ i =>
      cases i with
      | zero => exact Or.inr (Or.inl rfl)
      | succ i =>
        cases i with
        | zero => exact Or.inr (Or.inr rfl)
        | succ i => simp at hle
  rcases group_cases hπ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hidcases with rfl | rfl | rfl <;>
    simp [mapNodeLog, hpeers, imgLog, show List.range 3 = [0, 1, 2] from rfl]


/-! ## Renaming commutes with the protocol step -/

theorem nodeRel_refl (n : Node) : NodeRel n n :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩

theorem nodeRel_trans {a b c : Node} (h1 : NodeRel a b) (h2 : NodeRel b c) :
    NodeRel a c :=
  ⟨h1.id.trans h2.id, h1.peers.trans h2.peers, h1.currentTerm.trans h2.currentTerm,
    h1.votedFor.trans h2.votedFor, h1.log.trans h2.log, h1.role.trans h2.role,
    h1.commitIndex.trans h2.commitIndex, h1.leader.trans h2.leader,
    h1.heard.trans h2.heard, h1.votes.trans h2.votes,
    fun k => (h1.nextEq k).trans (h2.nextEq k),
    fun k => (h1.matchEq k).trans (h2.matchEq k)⟩

theorem eq_of_pairwise_perm_gen {α : Type} {r : α → α → Prop}
    (anti : ∀ {a b}, r a b → r b a → a = b)
    {l₁ l₂ : List α} (h₁ : l₁.Pairwise r) (h₂ : l₂.Pairwise r) (hp : l₁.Perm l₂) :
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

theorem pairwise_mergeSort_ge (l : List Nat) :
    (l.mergeSort (· ≥ ·)).Pairwise (· ≥ ·) := by
  have h := List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≥ b))
    (by intro a b c h1 h2
        simp only [decide_eq_true_eq] at h1 h2 ⊢
        omega)
    (by intro a b
        simp only [decide_eq_true_eq, Bool.or_eq_true]
        omega)
    l
  exact h.imp (fun h => of_decide_eq_true h)

theorem mergeSort_ge_eq_of_perm {l₁ l₂ : List Nat} (hp : l₁.Perm l₂) :
    l₁.mergeSort (· ≥ ·) = l₂.mergeSort (· ≥ ·) :=
  eq_of_pairwise_perm_gen (fun h1 h2 => by omega)
    (pairwise_mergeSort_ge l₁) (pairwise_mergeSort_ge l₂)
    ((List.mergeSort_perm l₁ _).trans (hp.trans (List.mergeSort_perm l₂ _).symm))

theorem get?_foldl_insert_const : ∀ (l : List Nat) (m : Leanto.Map Nat Nat)
    (v q : Nat), m.Sorted →
    (l.foldl (fun m p => m.insert p v) m).get? q =
      if q ∈ l then some v else m.get? q := by
  intro l
  induction l with
  | nil => intro m v q _; simp
  | cons a l ih =>
    intro m v q hsorted
    simp only [List.foldl_cons, ih _ _ _ (Leanto.Map.sorted_insert hsorted a v)]
    by_cases hqa : q = a
    · subst hqa
      simp [Leanto.Map.get?_insert_self hsorted]
    · by_cases hql : q ∈ l
      · simp [hql, hqa, Leanto.Map.get?_insert_other hsorted hqa]
      · simp [hql, hqa, Leanto.Map.get?_insert_other hsorted hqa]

theorem renMap_sorted (π : List Nat) (peers : List Nat) (m : Leanto.Map Nat Nat) :
    (renMap π peers m).Sorted := by
  unfold renMap
  exact sorted_mapOfPeers _ _

theorem renMap_insert_get {π : List Nat} (hπ : π ∈ groupLog cfgLog)
    {peers : List Nat} (hnd : peers.Nodup) (hpeers3 : ∀ x ∈ peers, x < 3)
    {m : Leanto.Map Nat Nat} (hsorted : m.Sorted)
    (hkeys : ∀ k ∈ m.keys, k ∈ peers) {k : Nat} (hk : k ∈ peers) (v q : Nat) :
    (renMap π peers (m.insert k v)).get? q =
      ((renMap π peers m).insert (imgLog π k) v).get? q := by
  have hk3 : k < 3 := hpeers3 k hk
  have hsorted_ins : (m.insert k v).Sorted := Leanto.Map.sorted_insert hsorted k v
  have hkeys_ins : ∀ x ∈ (m.insert k v).keys, x ∈ peers := by
    intro x hx
    rw [Leanto.Map.mem_insert] at hx
    rcases hx with rfl | hx
    · exact hk
    · exact hkeys x hx
  rw [renMap_get?_eq hπ hnd hpeers3 hsorted_ins hkeys_ins q]
  by_cases hq : q = imgLog π k
  · subst hq
    rw [preLog_imgLog hπ hk3, Leanto.Map.get?_insert_self hsorted,
      Leanto.Map.get?_insert_self (renMap_sorted π peers m)]
  · have hpre_ne : preLog π q ≠ k := by
      intro hpre
      apply hq
      by_cases hq3 : q < 3
      · rw [← imgLog_preLog hπ hq3, hpre]
      · exact absurd hpre (preLog_ne_of_ge hπ (by omega) hk3)
    rw [Leanto.Map.get?_insert_other hsorted hpre_ne,
      Leanto.Map.get?_insert_other (renMap_sorted π peers m) hq,
      renMap_get?_eq hπ hnd hpeers3 hsorted hkeys q]

theorem renMap_foldl_insert_get {π : List Nat} (hπ : π ∈ groupLog cfgLog)
    {peers l : List Nat} (hnd : peers.Nodup) (hpeers3 : ∀ x ∈ peers, x < 3)
    (hlpeers : ∀ x ∈ l, x ∈ peers) (hl3 : ∀ x ∈ l, x < 3)
    {m : Leanto.Map Nat Nat} (hsorted : m.Sorted)
    (hkeys : ∀ k ∈ m.keys, k ∈ peers) (v q : Nat) :
    (renMap π peers (l.foldl (fun m p => m.insert p v) m)).get? q =
      (((l.map (imgLog π)).mergeSort (· ≤ ·)).foldl
        (fun m p => m.insert p v) (renMap π peers m)).get? q := by
  have hsorted_fold : (l.foldl (fun m p => m.insert p v) m).Sorted :=
    sorted_foldl_insert_peers l m v hsorted
  have hkeys_fold : ∀ k ∈ (l.foldl (fun m p => m.insert p v) m).keys, k ∈ peers :=
    keys_subset_foldl_insert l m v peers hkeys hlpeers
  rw [renMap_get?_eq hπ hnd hpeers3 hsorted_fold hkeys_fold q,
    get?_foldl_insert_const l m v (preLog π q) hsorted,
    get?_foldl_insert_const _ (renMap π peers m) v q (renMap_sorted π peers m),
    renMap_get?_eq hπ hnd hpeers3 hsorted hkeys q]
  by_cases hpre : preLog π q ∈ l
  · have hq : q ∈ (l.map (imgLog π)).mergeSort (· ≤ ·) :=
      (mem_mergeSort_map_img_pre hπ hl3 q).mpr hpre
    simp [hpre, hq]
  · have hq : q ∉ (l.map (imgLog π)).mergeSort (· ≤ ·) := by
      intro hh
      exact hpre ((mem_mergeSort_map_img_pre hπ hl3 q).mp hh)
    simp [hpre, hq]

theorem appendFor_renNode {π : List Nat} (hπ : π ∈ groupLog cfgLog)
    {X Y : Node} (hrel : NodeRel (renNode π X) Y) (hWF : NodeWF X)
    (hnd : X.peers.Nodup) (hpeers3 : ∀ x ∈ X.peers, x < 3)
    {q : Nat} (hq : q ∈ Y.peers) :
    appendFor Y q = mapPacketLog π (appendFor X (preLog π q)) := by
  have hYpeers : Y.peers = (X.peers.map (imgLog π)).mergeSort (· ≤ ·) := by
    rw [← hrel.peers]
    rfl
  have hpre_mem : preLog π q ∈ X.peers := by
    have := (mem_mergeSort_map_img_pre hπ hpeers3 q).mp (hYpeers ▸ hq)
    exact this
  have hmem3 : q < 3 := by
    have h1 : q ∈ (X.peers.map (imgLog π)).mergeSort (· ≤ ·) := hYpeers ▸ hq
    rw [(List.mergeSort_perm _ _).mem_iff, List.mem_map] at h1
    obtain ⟨p, hp, rfl⟩ := h1
    exact imgLog_lt3 hπ (hpeers3 p hp)
  have hlog : Y.log = X.log := hrel.log.symm
  have hprev : Y.nextIndex.getD q (Y.lastIndex + 1) =
      X.nextIndex.getD (preLog π q) (X.lastIndex + 1) := by
    have h1 := NodeRel.getD_next hrel q (Y.lastIndex + 1)
    have h2 : (renNode π X).nextIndex.getD q (Y.lastIndex + 1) =
        X.nextIndex.getD (preLog π q) (Y.lastIndex + 1) :=
      renMap_getD hπ hnd hpeers3 hWF.sortedNext hWF.keysNext q _
    have hlast : Y.lastIndex = X.lastIndex := by
      simp [Node.lastIndex, hlog]
    rw [← h1, h2, hlast]
  have hid : Y.id = imgLog π X.id := hrel.id.symm
  have hterm : Y.currentTerm = X.currentTerm := hrel.currentTerm.symm
  have hcommit : Y.commitIndex = X.commitIndex := hrel.commitIndex.symm
  have hprev2 : Y.nextIndex.getD q (Y.lastIndex + 1) - 1 =
      X.nextIndex.getD (preLog π q) (X.lastIndex + 1) - 1 := by
    rw [hprev]
  have hprev3 : Y.nextIndex.getD q (X.log.size + 1) - 1 =
      X.nextIndex.getD (preLog π q) (X.log.size + 1) - 1 := by
    simpa [Node.lastIndex, hlog] using hprev2
  simp [appendFor, send, mapPacketLog, hprev3, hid, hterm, hlog, hcommit,
    imgLog_preLog hπ hmem3, Node.lastIndex]

theorem replicate_renNode_mem {π : List Nat} (hπ : π ∈ groupLog cfgLog)
    {X Y : Node} (hrel : NodeRel (renNode π X) Y) (hWF : NodeWF X)
    (hnd : X.peers.Nodup) (hpeers3 : ∀ x ∈ X.peers, x < 3) :
    ∀ q, q ∈ replicate Y ↔ ∃ p ∈ replicate X, q = mapPacketLog π p := by
  have hYpeers : Y.peers = (X.peers.map (imgLog π)).mergeSort (· ≤ ·) := by
    rw [← hrel.peers]
    rfl
  intro q
  simp only [replicate, List.mem_map]
  constructor
  · rintro ⟨q', hq', rfl⟩
    refine ⟨appendFor X (preLog π q'), ⟨preLog π q', ?_, rfl⟩, ?_⟩
    · have h1 : q' ∈ (X.peers.map (imgLog π)).mergeSort (· ≤ ·) := hYpeers ▸ hq'
      exact (mem_mergeSort_map_img_pre hπ hpeers3 q').mp h1
    · exact appendFor_renNode hπ hrel hWF hnd hpeers3 hq'
  · rintro ⟨p', ⟨p'', hp'', rfl⟩, rfl⟩
    refine ⟨imgLog π p'', ?_, ?_⟩
    · rw [hYpeers, (List.mergeSort_perm _ _).mem_iff]
      exact List.mem_map.mpr ⟨p'', hp'', rfl⟩
    · have himg : imgLog π p'' ∈ Y.peers := by
        rw [hYpeers, (List.mergeSort_perm _ _).mem_iff]
        exact List.mem_map.mpr ⟨p'', hp'', rfl⟩
      have hpre : preLog π (imgLog π p'') = p'' :=
        preLog_imgLog hπ (hpeers3 p'' hp'')
      have happ := appendFor_renNode hπ hrel hWF hnd hpeers3 himg
      rw [hpre] at happ
      exact happ


theorem bool_eq_false_of_not {b : Bool} (h : ¬ b = true) : b = false := by
  cases hb : b with
  | false => rfl
  | true => exact (h hb).elim

theorem renNode_advanceCommit {π : List Nat} (hπ : π ∈ groupLog cfgLog)
    {n : Node} (hWF : NodeWF n) (hnd : n.peers.Nodup)
    (hpeers3 : ∀ x ∈ n.peers, x < 3) :
    NodeRel (renNode π (advanceCommit n)) (advanceCommit (renNode π n)) := by
  have hlast : (renNode π n).lastIndex = n.lastIndex := by
    simp [Node.lastIndex, renNode]
  have hperm1 : ((renNode π n).peers.map ((renNode π n).matchIndex.getD · 0)).Perm
      (n.peers.map (n.matchIndex.getD · 0)) := by
    have h1 : (renNode π n).peers = (n.peers.map (imgLog π)).mergeSort (· ≤ ·) := rfl
    rw [h1]
    apply List.Perm.trans ((List.mergeSort_perm _ _).map _)
    rw [List.map_map]
    apply List.Perm.of_eq
    apply List.map_congr_left
    intro p hp
    simp only [Function.comp_apply, renNode]
    rw [renMap_getD hπ hnd hpeers3 hWF.sortedMatch hWF.keysMatch,
      preLog_imgLog hπ (hpeers3 p hp)]
  have hstored_eq : ((renNode π n).lastIndex ::
        (renNode π n).peers.map ((renNode π n).matchIndex.getD · 0)).mergeSort (· ≥ ·) =
      (n.lastIndex :: n.peers.map (n.matchIndex.getD · 0)).mergeSort (· ≥ ·) := by
    apply mergeSort_ge_eq_of_perm
    rw [hlast]
    exact List.Perm.cons _ hperm1
  have hquorum : quorum (renNode π n) = quorum n := by
    simp [quorum, renNode, (List.mergeSort_perm _ _).length_eq]
  generalize hstored_def : (n.lastIndex ::
      n.peers.map (n.matchIndex.getD · 0)).mergeSort (· ≥ ·) = stored
  generalize hidx_def : stored.getD (quorum n - 1) 0 = idx
  generalize hstoredR_def : ((renNode π n).lastIndex ::
      (renNode π n).peers.map ((renNode π n).matchIndex.getD · 0)).mergeSort (· ≥ ·) =
        storedR
  generalize hidxR_def : storedR.getD (quorum (renNode π n) - 1) 0 = idxR
  have hidx_eq : idxR = idx := by
    rw [← hidxR_def, ← hidx_def, ← hstoredR_def, ← hstored_def, hstored_eq, hquorum]
  by_cases hc : (idx > n.commitIndex && termAt n.log idx == n.currentTerm) = true
  · have hcR : (idxR > (renNode π n).commitIndex &&
        termAt (renNode π n).log idxR == (renNode π n).currentTerm) = true := by
      simp [renNode, hidx_eq, hc]
    have e1 : advanceCommit n = { n with commitIndex := idx } := by
      simp only [advanceCommit, hstored_def, hidx_def, hc, ↓reduceIte]
    have e2 : advanceCommit (renNode π n) =
        { renNode π n with commitIndex := idx } := by
      have htmp : advanceCommit (renNode π n) =
          { renNode π n with commitIndex := idxR } := by
        simp only [advanceCommit, hstoredR_def, hidxR_def, hcR, ↓reduceIte]
      rwa [hidx_eq] at htmp
    rw [e1, e2]
    refine ⟨by simp [renNode], by simp [renNode], by simp [renNode],
      by simp [renNode], by simp [renNode], by simp [renNode], by simp [renNode],
      by simp [renNode], by simp [renNode], by simp [renNode],
      fun k => by simp [renNode], fun k => by simp [renNode]⟩
  · have hc2 : (idx > n.commitIndex && termAt n.log idx == n.currentTerm) = false :=
      bool_eq_false_of_not hc
    have hcR2 : (idxR > (renNode π n).commitIndex &&
        termAt (renNode π n).log idxR == (renNode π n).currentTerm) = false := by
      simp [renNode, hidx_eq, hc2]
    have e1 : advanceCommit n = n := by
      simp only [advanceCommit, hstored_def, hidx_def, hc2, Bool.false_eq_true, ↓reduceIte]
    have e2 : advanceCommit (renNode π n) = renNode π n := by
      simp only [advanceCommit, hstoredR_def, hidxR_def, hcR2, Bool.false_eq_true, ↓reduceIte]
    rw [e1, e2]
    exact nodeRel_refl _

theorem map_get?_empty (x : Nat) : ({} : Leanto.Map Nat Nat).get? x = none := rfl

theorem renNode_becomeLeader {π : List Nat} (hπ : π ∈ groupLog cfgLog)
    {n : Node} (hWF : NodeWF n) (hnd : n.peers.Nodup)
    (hpeers3 : ∀ x ∈ n.peers, x < 3) :
    NodeRel (renNode π (becomeLeader n).1) (becomeLeader (renNode π n)).1 ∧
    ∀ q, q ∈ (becomeLeader (renNode π n)).2 ↔
      ∃ p ∈ (becomeLeader n).2, q = mapPacketLog π p := by
  have hWF_n1 : NodeWF { n with role := Role.leader, leader := some n.id, nextIndex := n.peers.foldl (fun m p => m.insert p (n.lastIndex + 1)) {}, matchIndex := n.peers.foldl (fun m p => m.insert p 0) {} } :=
    ⟨sorted_foldl_insert_peers _ _ _ sorted_empty,
     sorted_foldl_insert_peers _ _ _ sorted_empty,
     keys_subset_foldl_insert _ _ _ _ (fun k hk => (List.not_mem_nil hk).elim)
       (fun p hp => hp),
     keys_subset_foldl_insert _ _ _ _ (fun k hk => (List.not_mem_nil hk).elim)
       (fun p hp => hp)⟩
  have hrel1 : NodeRel (renNode π { n with role := Role.leader, leader := some n.id, nextIndex := n.peers.foldl (fun m p => m.insert p (n.lastIndex + 1)) {}, matchIndex := n.peers.foldl (fun m p => m.insert p 0) {} }) { renNode π n with role := Role.leader, leader := some (imgLog π n.id), nextIndex := (renNode π n).peers.foldl (fun m p => m.insert p ((renNode π n).lastIndex + 1)) {}, matchIndex := (renNode π n).peers.foldl (fun m p => m.insert p 0) {} } := by
    have hlast : (renNode π n).lastIndex = n.lastIndex := by
      simp [Node.lastIndex, renNode]
    refine ⟨by simp [renNode], by simp [renNode],
      by simp [renNode], by simp [renNode], by simp [renNode],
      by simp [renNode], by simp [renNode],
      by simp [renNode], by simp [renNode],
      by simp [renNode], ?_, ?_⟩
    · intro q
      have e1 := renMap_foldl_insert_get hπ hnd hpeers3 (fun x hx => hx) hpeers3
        sorted_empty (fun k hk => absurd hk (by show ¬k ∈ (Leanto.Map.leaf : Leanto.Map Nat Nat).keys; simp [Leanto.Map.keys])) (n.lastIndex + 1) q
      have e2 := get?_foldl_insert_const
        ((n.peers.map (imgLog π)).mergeSort (· ≤ ·)) (renMap π n.peers {})
        (n.lastIndex + 1) q (renMap_sorted π _ _)
      have e3 := get?_foldl_insert_const
        ((n.peers.map (imgLog π)).mergeSort (· ≤ ·)) {} (n.lastIndex + 1) q
        sorted_empty
      show (renMap π n.peers
        (n.peers.foldl (fun (m : Leanto.Map Nat Nat) p => m.insert p (n.lastIndex + 1)) {})).get? q =
        (((n.peers.map (imgLog π)).mergeSort (· ≤ ·)).foldl
          (fun (m : Leanto.Map Nat Nat) p => m.insert p (n.lastIndex + 1)) {}).get? q
      rw [e1, e2, e3]
      by_cases hq : q ∈ (n.peers.map (imgLog π)).mergeSort (· ≤ ·) <;>
        simp [hq, renMap_get?_eq hπ hnd hpeers3 sorted_empty
          (fun k hk => absurd hk (by show ¬k ∈ (Leanto.Map.leaf : Leanto.Map Nat Nat).keys; simp [Leanto.Map.keys])) q, map_get?_empty]
    · intro q
      have e1 := renMap_foldl_insert_get hπ hnd hpeers3 (fun x hx => hx) hpeers3
        sorted_empty (fun k hk => absurd hk (by show ¬k ∈ (Leanto.Map.leaf : Leanto.Map Nat Nat).keys; simp [Leanto.Map.keys])) 0 q
      have e2 := get?_foldl_insert_const
        ((n.peers.map (imgLog π)).mergeSort (· ≤ ·)) (renMap π n.peers {})
        0 q (renMap_sorted π _ _)
      have e3 := get?_foldl_insert_const
        ((n.peers.map (imgLog π)).mergeSort (· ≤ ·)) {} 0 q sorted_empty
      show (renMap π n.peers
        (n.peers.foldl (fun (m : Leanto.Map Nat Nat) p => m.insert p 0) {})).get? q =
        (((n.peers.map (imgLog π)).mergeSort (· ≤ ·)).foldl
          (fun (m : Leanto.Map Nat Nat) p => m.insert p 0) {}).get? q
      rw [e1, e2, e3]
      by_cases hq : q ∈ (n.peers.map (imgLog π)).mergeSort (· ≤ ·) <;>
        simp [hq, renMap_get?_eq hπ hnd hpeers3 sorted_empty
          (fun k hk => absurd hk (by show ¬k ∈ (Leanto.Map.leaf : Leanto.Map Nat Nat).keys; simp [Leanto.Map.keys])) q, map_get?_empty]
  have hrel : NodeRel (renNode π (becomeLeader n).1)
      (becomeLeader (renNode π n)).1 := by
    show NodeRel (renNode π (advanceCommit { n with role := Role.leader, leader := some n.id, nextIndex := n.peers.foldl (fun m p => m.insert p (n.lastIndex + 1)) {}, matchIndex := n.peers.foldl (fun m p => m.insert p 0) {} })) (advanceCommit { renNode π n with role := Role.leader, leader := some (imgLog π n.id), nextIndex := (renNode π n).peers.foldl (fun m p => m.insert p ((renNode π n).lastIndex + 1)) {}, matchIndex := (renNode π n).peers.foldl (fun m p => m.insert p 0) {} })
    exact nodeRel_trans (renNode_advanceCommit hπ hWF_n1 hnd hpeers3)
      (advanceCommit_rel hrel1)
  refine ⟨hrel, ?_⟩
  have hWF_adv : NodeWF (advanceCommit { n with role := Role.leader, leader := some n.id, nextIndex := n.peers.foldl (fun m p => m.insert p (n.lastIndex + 1)) {}, matchIndex := n.peers.foldl (fun m p => m.insert p 0) {} }) := (advanceCommit_preserves hWF_n1).1
  have hpeers_adv : (advanceCommit { n with role := Role.leader, leader := some n.id, nextIndex := n.peers.foldl (fun m p => m.insert p (n.lastIndex + 1)) {}, matchIndex := n.peers.foldl (fun m p => m.insert p 0) {} }).peers = n.peers :=
    (advanceCommit_preserves hWF_n1).2.2
  have hnd_adv : (advanceCommit { n with role := Role.leader, leader := some n.id, nextIndex := n.peers.foldl (fun m p => m.insert p (n.lastIndex + 1)) {}, matchIndex := n.peers.foldl (fun m p => m.insert p 0) {} }).peers.Nodup := by rw [hpeers_adv]; exact hnd
  have hpeers3_adv : ∀ x ∈ (advanceCommit { n with role := Role.leader, leader := some n.id, nextIndex := n.peers.foldl (fun m p => m.insert p (n.lastIndex + 1)) {}, matchIndex := n.peers.foldl (fun m p => m.insert p 0) {} }).peers, x < 3 := by rw [hpeers_adv]; exact hpeers3
  have hpack : ∀ q, q ∈ replicate { renNode π n with role := Role.leader, leader := some (imgLog π n.id), nextIndex := (renNode π n).peers.foldl (fun m p => m.insert p ((renNode π n).lastIndex + 1)) {}, matchIndex := (renNode π n).peers.foldl (fun m p => m.insert p 0) {} } ↔
    ∃ p ∈ replicate { n with role := Role.leader, leader := some n.id, nextIndex := n.peers.foldl (fun m p => m.insert p (n.lastIndex + 1)) {}, matchIndex := n.peers.foldl (fun m p => m.insert p 0) {} }, q = mapPacketLog π p :=
    replicate_renNode_mem hπ hrel1 hWF_n1 hnd hpeers3
  exact hpack


theorem renNode_observeTerm {π : List Nat} {n : Node} (t : Term) :
    NodeRel (renNode π (observeTerm n t)) (observeTerm (renNode π n) t) := by
  by_cases ht : t > n.currentTerm <;>
    refine ⟨by simp [observeTerm, renNode, ht], by simp [observeTerm, renNode, ht],
      by simp [observeTerm, renNode, ht], by simp [observeTerm, renNode, ht],
      by simp [observeTerm, renNode, ht], by simp [observeTerm, renNode, ht],
      by simp [observeTerm, renNode, ht], by simp [observeTerm, renNode, ht],
      by simp [observeTerm, renNode, ht], by simp [observeTerm, renNode, ht],
      fun k => by simp [observeTerm, renNode, ht],
      fun k => by simp [observeTerm, renNode, ht]⟩

theorem renNode_onRequestVote {π : List Nat} (hπ : π ∈ groupLog cfgLog)
    {n : Node} (src : NodeId) (t li lt : Nat) :
    NodeRel (renNode π (onRequestVote n src t li lt).1)
        (onRequestVote (renNode π n) (imgLog π src) t li lt).1 ∧
      (onRequestVote (renNode π n) (imgLog π src) t li lt).2 =
        (onRequestVote n src t li lt).2.map (mapPacketLog π) := by
  have hfree : (match (renNode π n).votedFor with
        | none => true | some v => v == imgLog π src) =
      (match n.votedFor with | none => true | some v => v == src) := by
    cases hv : n.votedFor with
    | none => simp [renNode, hv]
    | some v =>
      by_cases hvs : v = src
      · simp [renNode, hv, hvs]
      · have himg : imgLog π v ≠ imgLog π src :=
          fun hh => hvs ((imgLog_injective hπ) hh)
        simp only [renNode, hv, Option.map_some, beq_eq_false_iff_ne.mpr himg,
          beq_eq_false_iff_ne.mpr hvs]
  have hlastT : (renNode π n).lastTerm = n.lastTerm := by
    simp [Node.lastTerm, renNode]
  have hlastI : (renNode π n).lastIndex = n.lastIndex := by
    simp [Node.lastIndex, renNode]
  have hterm : (renNode π n).currentTerm = n.currentTerm := rfl
  have hcondR : (t == (renNode π n).currentTerm &&
        (match (renNode π n).votedFor with
          | none => true | some v => v == imgLog π src) &&
        (lt > (renNode π n).lastTerm ||
          (lt == (renNode π n).lastTerm && li ≥ (renNode π n).lastIndex))) = true ↔
      (t == n.currentTerm &&
        (match n.votedFor with | none => true | some v => v == src) &&
        (lt > n.lastTerm ||
          (lt == n.lastTerm && li ≥ n.lastIndex))) = true := by
    simp only [hterm, hfree, hlastT, hlastI]
  by_cases hc : (t == n.currentTerm &&
      (match n.votedFor with | none => true | some v => v == src) &&
      (lt > n.lastTerm ||
        (lt == n.lastTerm && li ≥ n.lastIndex))) = true
  · have hcR : (t == (renNode π n).currentTerm &&
        (match (renNode π n).votedFor with
          | none => true | some v => v == imgLog π src) &&
        (lt > (renNode π n).lastTerm ||
          (lt == (renNode π n).lastTerm && li ≥ (renNode π n).lastIndex))) = true :=
      hcondR.mpr hc
    have e1 : (onRequestVote n src t li lt).1 =
        { n with votedFor := some src, heard := true } := by
      simp only [onRequestVote]
      rw [if_pos] <;> try rfl
      exact hc
    have e2 : (onRequestVote (renNode π n) (imgLog π src) t li lt).1 =
        { renNode π n with votedFor := some (imgLog π src), heard := true } := by
      simp only [onRequestVote]
      rw [if_pos] <;> try rfl
      exact hcR
    have e1p : (onRequestVote n src t li lt).2 =
        [send n src (.vote n.currentTerm true)] := by
      simp only [onRequestVote]
      rw [if_pos] <;> try rfl
      exact hc
    have e2p : (onRequestVote (renNode π n) (imgLog π src) t li lt).2 =
        [send (renNode π n) (imgLog π src) (.vote (renNode π n).currentTerm true)] := by
      simp only [onRequestVote]
      rw [if_pos] <;> try rfl
      exact hcR
    constructor
    · rw [e1, e2]
      refine ⟨by simp [renNode], by simp [renNode], by simp [renNode],
        by simp [renNode], by simp [renNode], by simp [renNode],
        by simp [renNode], by simp [renNode], by simp [renNode],
        by simp [renNode], fun k => by simp [renNode],
        fun k => by simp [renNode]⟩
    · rw [e2p, e1p]
      simp [send, mapPacketLog, renNode]
  · have hc2 : (t == n.currentTerm &&
        (match n.votedFor with | none => true | some v => v == src) &&
        (lt > n.lastTerm ||
          (lt == n.lastTerm && li ≥ n.lastIndex))) = false :=
      bool_eq_false_of_not hc
    have hcR2 : (t == (renNode π n).currentTerm &&
        (match (renNode π n).votedFor with
          | none => true | some v => v == imgLog π src) &&
        (lt > (renNode π n).lastTerm ||
          (lt == (renNode π n).lastTerm && li ≥ (renNode π n).lastIndex))) = false := by
      simp only [hterm, hfree, hlastT, hlastI]
      exact hc2
    have e1 : (onRequestVote n src t li lt).1 = n := by
      simp only [onRequestVote]
      rw [if_neg] <;> try rfl
      intro hh
      have hfalse : false = true := by rw [← hc2]; exact hh
      exact Bool.false_ne_true hfalse
    have e2 : (onRequestVote (renNode π n) (imgLog π src) t li lt).1 =
        renNode π n := by
      simp only [onRequestVote]
      rw [if_neg] <;> try rfl
      intro hh
      have hfalse : false = true := by rw [← hcR2]; exact hh
      exact Bool.false_ne_true hfalse
    have e1p : (onRequestVote n src t li lt).2 =
        [send n src (.vote n.currentTerm false)] := by
      simp only [onRequestVote]
      rw [if_neg] <;> try rfl
      intro hh
      have hfalse : false = true := by rw [← hc2]; exact hh
      exact Bool.false_ne_true hfalse
    have e2p : (onRequestVote (renNode π n) (imgLog π src) t li lt).2 =
        [send (renNode π n) (imgLog π src) (.vote (renNode π n).currentTerm false)] := by
      simp only [onRequestVote]
      rw [if_neg] <;> try rfl
      intro hh
      have hfalse : false = true := by rw [← hcR2]; exact hh
      exact Bool.false_ne_true hfalse
    constructor
    · rw [e1, e2]
      exact nodeRel_refl _
    · rw [e2p, e1p]
      simp [send, mapPacketLog, renNode]

theorem renNode_onAppendEntries {π : List Nat} (hπ : π ∈ groupLog cfgLog)
    {n : Node} (src : NodeId) (t pi pt : Nat) (es : Array Entry) (c : Nat) :
    NodeRel (renNode π (onAppendEntries n src t pi pt es c).1)
        (onAppendEntries (renNode π n) (imgLog π src) t pi pt es c).1 ∧
      (onAppendEntries (renNode π n) (imgLog π src) t pi pt es c).2 =
        (onAppendEntries n src t pi pt es c).2.map (mapPacketLog π) := by
  have hlastI : (renNode π n).lastIndex = n.lastIndex := by
    simp [Node.lastIndex, renNode]
  by_cases hc1 : t < n.currentTerm
  · have hc1R : t < (renNode π n).currentTerm := hc1
    have e1 : (onAppendEntries n src t pi pt es c).1 = n := by
      simp [onAppendEntries, hc1]
    have e2 : (onAppendEntries (renNode π n) (imgLog π src) t pi pt es c).1 =
        renNode π n := by
      simp [onAppendEntries, hc1R]
    constructor
    · rw [e1, e2]
      exact nodeRel_refl _
    · simp [onAppendEntries, hc1, hc1R, send, mapPacketLog, renNode]
  · have hc1R : ¬ t < (renNode π n).currentTerm := hc1
    by_cases hc2 : (decide (pi > n.lastIndex) ||
        termAt n.log pi != pt) = true
    · have hc2R : (decide (pi > (renNode π n).lastIndex) ||
          termAt (renNode π n).log pi != pt) = true := hc2
      have e1 : (onAppendEntries n src t pi pt es c).1 =
          { n with role := Role.follower, leader := some src, heard := true } := by
        simp only [onAppendEntries, hc1, ↓reduceIte]
        rw [if_pos] <;> try rfl
        exact hc2
      have e2 : (onAppendEntries (renNode π n) (imgLog π src) t pi pt es c).1 =
          { renNode π n with role := Role.follower, leader := some (imgLog π src), heard := true } := by
        simp only [onAppendEntries, hc1R, ↓reduceIte]
        rw [if_pos] <;> try rfl
        exact hc2R
      have e1p : (onAppendEntries n src t pi pt es c).2 =
          [send n src (.appendReply n.currentTerm false
            (min n.lastIndex (pi - 1)))] := by
        simp only [onAppendEntries, hc1, ↓reduceIte]
        rw [if_pos] <;> try rfl
        exact hc2
      have e2p : (onAppendEntries (renNode π n) (imgLog π src) t pi pt es c).2 =
          [send (renNode π n) (imgLog π src)
            (.appendReply (renNode π n).currentTerm false
              (min (renNode π n).lastIndex (pi - 1)))] := by
        simp only [onAppendEntries, hc1R, ↓reduceIte]
        rw [if_pos] <;> try rfl
        exact hc2R
      constructor
      · rw [e1, e2]
        refine ⟨by simp [renNode], by simp [renNode], by simp [renNode],
          by simp [renNode], by simp [renNode], by simp [renNode],
          by simp [renNode], by simp [renNode], by simp [renNode],
          by simp [renNode], fun k => by simp [renNode],
          fun k => by simp [renNode]⟩
      · rw [e2p, e1p]
        simp [send, mapPacketLog, renNode, hlastI, Node.lastIndex]
    · have hc2f : (decide (pi > n.lastIndex) ||
          termAt n.log pi != pt) = false := bool_eq_false_of_not hc2
      have hc2Rf : (decide (pi > (renNode π n).lastIndex) ||
          termAt (renNode π n).log pi != pt) = false := hc2f
      have e1 : (onAppendEntries n src t pi pt es c).1 =
          { n with role := Role.follower, leader := some src, heard := true, log := mergeEntries n.log pi es, commitIndex := max n.commitIndex (min c (pi + es.size)) } := by
        simp only [onAppendEntries, hc1, ↓reduceIte]
        rw [if_neg] <;> try rfl
        intro hh
        have hcontra : (decide (pi > n.lastIndex) ||
            termAt n.log pi != pt) = true := hh
        rw [hc2f] at hcontra; exact (Bool.false_ne_true hcontra).elim
      have e2 : (onAppendEntries (renNode π n) (imgLog π src) t pi pt es c).1 =
          { renNode π n with role := Role.follower, leader := some (imgLog π src), heard := true, log := mergeEntries (renNode π n).log pi es, commitIndex := max (renNode π n).commitIndex (min c (pi + es.size)) } := by
        simp only [onAppendEntries, hc1R, ↓reduceIte]
        rw [if_neg] <;> try rfl
        intro hh
        have hcontra : (decide (pi > (renNode π n).lastIndex) ||
            termAt (renNode π n).log pi != pt) = true := hh
        rw [hc2Rf] at hcontra; exact (Bool.false_ne_true hcontra).elim
      have e1p : (onAppendEntries n src t pi pt es c).2 =
          [send n src (.appendReply n.currentTerm true (pi + es.size))] := by
        simp only [onAppendEntries, hc1, ↓reduceIte]
        rw [if_neg] <;> try rfl
        intro hh
        have hcontra : (decide (pi > n.lastIndex) ||
            termAt n.log pi != pt) = true := hh
        rw [hc2f] at hcontra; exact (Bool.false_ne_true hcontra).elim
      have e2p : (onAppendEntries (renNode π n) (imgLog π src) t pi pt es c).2 =
          [send (renNode π n) (imgLog π src)
            (.appendReply (renNode π n).currentTerm true (pi + es.size))] := by
        simp only [onAppendEntries, hc1R, ↓reduceIte]
        rw [if_neg] <;> try rfl
        intro hh
        have hcontra : (decide (pi > (renNode π n).lastIndex) ||
            termAt (renNode π n).log pi != pt) = true := hh
        rw [hc2Rf] at hcontra; exact (Bool.false_ne_true hcontra).elim
      constructor
      · rw [e1, e2]
        refine ⟨by simp [renNode], by simp [renNode], by simp [renNode],
          by simp [renNode], by simp [renNode], by simp [renNode],
          by simp [renNode], by simp [renNode], by simp [renNode],
          by simp [renNode], fun k => by simp [renNode],
          fun k => by simp [renNode]⟩
      · rw [e2p, e1p]
        simp [send, mapPacketLog, renNode]


theorem renNode_startElection {π : List Nat} (hπ : π ∈ groupLog cfgLog)
    {n : Node} (hWF : NodeWF n) (hnd : n.peers.Nodup)
    (hpeers3 : ∀ x ∈ n.peers, x < 3) :
    NodeRel (renNode π (startElection n).1) (startElection (renNode π n)).1 ∧
    ∀ q, q ∈ (startElection (renNode π n)).2 ↔
      ∃ p ∈ (startElection n).2, q = mapPacketLog π p := by
  have hquorum : quorum (renNode π n) = quorum n := by
    simp [quorum, renNode, (List.mergeSort_perm _ _).length_eq]
  have hWF_n1 : NodeWF { n with role := Role.candidate, currentTerm := n.currentTerm + 1, votedFor := some n.id, votes := [n.id], leader := none, heard := false } :=
    ⟨hWF.sortedNext, hWF.sortedMatch, hWF.keysNext, hWF.keysMatch⟩
  have hrel_cand : NodeRel (renNode π { n with role := Role.candidate, currentTerm := n.currentTerm + 1, votedFor := some n.id, votes := [n.id], leader := none, heard := false }) { renNode π n with role := Role.candidate, currentTerm := (renNode π n).currentTerm + 1, votedFor := some (renNode π n).id, votes := [(renNode π n).id], leader := none, heard := false } := by
    refine ⟨by simp [renNode], by simp [renNode], by simp [renNode], by simp [renNode], by simp [renNode], by simp [renNode], by simp [renNode], by simp [renNode], by simp [renNode], by simp [renNode], fun k => by simp [renNode], fun k => by simp [renNode]⟩
  by_cases hc : quorum n ≤ 1
  · have hcR : quorum (renNode π n) ≤ 1 := by rw [hquorum]; exact hc
    have e1 : (startElection n).1 = (becomeLeader { n with role := Role.candidate, currentTerm := n.currentTerm + 1, votedFor := some n.id, votes := [n.id], leader := none, heard := false }).1 := by
      simp only [startElection]
      rw [if_pos] <;> try rfl
      simp only [List.length_singleton, decide_eq_true_eq]
      exact hc
    have e2 : (startElection (renNode π n)).1 = (becomeLeader { renNode π n with role := Role.candidate, currentTerm := (renNode π n).currentTerm + 1, votedFor := some (renNode π n).id, votes := [(renNode π n).id], leader := none, heard := false }).1 := by
      simp only [startElection]
      rw [if_pos] <;> try rfl
      simp only [List.length_singleton, decide_eq_true_eq]
      exact hcR
    have e1p : (startElection n).2 = (becomeLeader { n with role := Role.candidate, currentTerm := n.currentTerm + 1, votedFor := some n.id, votes := [n.id], leader := none, heard := false }).2 := by
      simp only [startElection]
      rw [if_pos] <;> try rfl
      simp only [List.length_singleton, decide_eq_true_eq]
      exact hc
    have e2p : (startElection (renNode π n)).2 = (becomeLeader { renNode π n with role := Role.candidate, currentTerm := (renNode π n).currentTerm + 1, votedFor := some (renNode π n).id, votes := [(renNode π n).id], leader := none, heard := false }).2 := by
      simp only [startElection]
      rw [if_pos] <;> try rfl
      simp only [List.length_singleton, decide_eq_true_eq]
      exact hcR
    constructor
    · rw [e1, e2]
      exact nodeRel_trans (renNode_becomeLeader hπ hWF_n1 hnd hpeers3).1 (becomeLeader_rel hrel_cand).1
    · intro q
      rw [e2p, e1p, ← (becomeLeader_rel hrel_cand).2]
      exact (renNode_becomeLeader hπ hWF_n1 hnd hpeers3).2 q
  · have hc1 : ¬ ([n.id].length ≥ quorum n) := by
      simp only [List.length_singleton]
      omega
    have hcR1 : ¬ ([(renNode π n).id].length ≥ quorum (renNode π n)) := by
      simp only [List.length_singleton, hquorum]
      omega
    have e1 : (startElection n).1 = { n with role := Role.candidate, currentTerm := n.currentTerm + 1, votedFor := some n.id, votes := [n.id], leader := none, heard := false } := by
      simp only [startElection]
      rw [if_neg] <;> try rfl
      exact hc1
    have e2 : (startElection (renNode π n)).1 = { renNode π n with role := Role.candidate, currentTerm := (renNode π n).currentTerm + 1, votedFor := some (renNode π n).id, votes := [(renNode π n).id], leader := none, heard := false } := by
      simp only [startElection]
      rw [if_neg] <;> try rfl
      exact hcR1
    have e1p : (startElection n).2 = n.peers.map (send { n with role := Role.candidate, currentTerm := n.currentTerm + 1, votedFor := some n.id, votes := [n.id], leader := none, heard := false } · (.requestVote (n.currentTerm + 1) n.lastIndex n.lastTerm)) := by
      simp only [startElection]
      rw [if_neg] <;> try rfl
      exact hc1
    have e2p : (startElection (renNode π n)).2 = (renNode π n).peers.map (send { renNode π n with role := Role.candidate, currentTerm := (renNode π n).currentTerm + 1, votedFor := some (renNode π n).id, votes := [(renNode π n).id], leader := none, heard := false } · (.requestVote ((renNode π n).currentTerm + 1) (renNode π n).lastIndex (renNode π n).lastTerm)) := by
      simp only [startElection]
      rw [if_neg] <;> try rfl
      exact hcR1
    constructor
    · rw [e1, e2]
      exact hrel_cand
    · intro q
      rw [e2p, e1p]
      simp only [List.mem_map]
      constructor
      · rintro ⟨q', hq', rfl⟩
        have hpre_mem : preLog π q' ∈ n.peers := by
          have h1 : q' ∈ (n.peers.map (imgLog π)).mergeSort (· ≤ ·) := hq'
          exact (mem_mergeSort_map_img_pre hπ hpeers3 q').mp h1
        have hq3 : q' < 3 := by
          have h1 : q' ∈ (n.peers.map (imgLog π)).mergeSort (· ≤ ·) := hq'
          rw [(List.mergeSort_perm _ _).mem_iff, List.mem_map] at h1
          obtain ⟨p, hp, rfl⟩ := h1
          exact imgLog_lt3 hπ (hpeers3 p hp)
        refine ⟨send { n with role := Role.candidate, currentTerm := n.currentTerm + 1, votedFor := some n.id, votes := [n.id], leader := none, heard := false } (preLog π q') (.requestVote (n.currentTerm + 1) n.lastIndex n.lastTerm), ⟨preLog π q', hpre_mem, rfl⟩, ?_⟩
        simp [send, mapPacketLog, renNode, imgLog_preLog hπ hq3, Node.lastIndex, Node.lastTerm]
      · rintro ⟨p', ⟨p'', hp'', rfl⟩, rfl⟩
        refine ⟨imgLog π p'', ?_, ?_⟩
        · show imgLog π p'' ∈ (renNode π n).peers
          rw [show (renNode π n).peers = (n.peers.map (imgLog π)).mergeSort (· ≤ ·) from rfl, (List.mergeSort_perm _ _).mem_iff]
          exact List.mem_map.mpr ⟨p'', hp'', rfl⟩
        · simp [send, mapPacketLog, renNode, Node.lastIndex, Node.lastTerm]

theorem renNode_onVote {π : List Nat} (hπ : π ∈ groupLog cfgLog)
    {n : Node} (hWF : NodeWF n) (hnd : n.peers.Nodup)
    (hpeers3 : ∀ x ∈ n.peers, x < 3) (src : NodeId) (t : Term) (g : Bool) :
    NodeRel (renNode π (onVote n src t g).1) (onVote (renNode π n) (imgLog π src) t g).1 ∧
    ∀ q, q ∈ (onVote (renNode π n) (imgLog π src) t g).2 ↔
      ∃ p ∈ (onVote n src t g).2, q = mapPacketLog π p := by
  have hquorum : quorum (renNode π n) = quorum n := by
    simp [quorum, renNode, (List.mergeSort_perm _ _).length_eq]
  have hcontains : ((renNode π n).votes.contains (imgLog π src)) =
      (n.votes.contains src) := by
    simp [renNode, List.contains_iff_mem, List.mem_map, (imgLog_injective hπ).eq_iff]
  have hcond : ((renNode π n).role == Role.candidate &&
        t == (renNode π n).currentTerm && g &&
        !(renNode π n).votes.contains (imgLog π src)) =
      (n.role == Role.candidate && t == n.currentTerm && g &&
        !n.votes.contains src) := by
    rw [hcontains]
    simp only [renNode]
  have hWF_upd : NodeWF { n with votes := src :: n.votes } :=
    ⟨hWF.sortedNext, hWF.sortedMatch, hWF.keysNext, hWF.keysMatch⟩
  have hrel_upd : NodeRel (renNode π { n with votes := src :: n.votes }) { renNode π n with votes := imgLog π src :: (renNode π n).votes } := by
    refine ⟨by simp [renNode], by simp [renNode], by simp [renNode], by simp [renNode], by simp [renNode], by simp [renNode], by simp [renNode], by simp [renNode], by simp [renNode], by simp [renNode], fun k => by simp [renNode], fun k => by simp [renNode]⟩
  by_cases hc : (n.role == Role.candidate && t == n.currentTerm && g &&
      !n.votes.contains src) = true
  · have hcR : ((renNode π n).role == Role.candidate &&
        t == (renNode π n).currentTerm && g &&
        !(renNode π n).votes.contains (imgLog π src)) = true := by
      rw [hcond]; exact hc
    by_cases hc2 : quorum n ≤ (src :: n.votes).length
    · have hc2R : quorum (renNode π n) ≤ (imgLog π src :: (renNode π n).votes).length := by
        rw [hquorum]
        simp only [renNode, List.length_map, List.length_cons]
        exact hc2
      have e1 : (onVote n src t g).1 = (becomeLeader { n with votes := src :: n.votes }).1 := by
        simp only [onVote, hc, ↓reduceIte]
        rw [if_pos] <;> try rfl
        simp only [quorum, renNode, List.length_map, List.length_cons,
          (List.mergeSort_perm _ _).length_eq]
        exact hc2
      have e2 : (onVote (renNode π n) (imgLog π src) t g).1 = (becomeLeader { renNode π n with votes := imgLog π src :: (renNode π n).votes }).1 := by
        simp only [onVote, hcR, ↓reduceIte]
        rw [if_pos] <;> try rfl
        simp only [quorum, renNode, List.length_map, List.length_cons,
          (List.mergeSort_perm _ _).length_eq]
        exact hc2
      have e1p : (onVote n src t g).2 = (becomeLeader { n with votes := src :: n.votes }).2 := by
        simp only [onVote, hc, ↓reduceIte]
        rw [if_pos] <;> try rfl
        simp only [quorum, renNode, List.length_map, List.length_cons,
          (List.mergeSort_perm _ _).length_eq]
        exact hc2
      have e2p : (onVote (renNode π n) (imgLog π src) t g).2 = (becomeLeader { renNode π n with votes := imgLog π src :: (renNode π n).votes }).2 := by
        simp only [onVote, hcR, ↓reduceIte]
        rw [if_pos] <;> try rfl
        simp only [quorum, renNode, List.length_map, List.length_cons,
          (List.mergeSort_perm _ _).length_eq]
        exact hc2
      constructor
      · rw [e1, e2]
        exact nodeRel_trans (renNode_becomeLeader hπ hWF_upd hnd hpeers3).1 (becomeLeader_rel hrel_upd).1
      · intro q
        rw [e2p, e1p, ← (becomeLeader_rel hrel_upd).2]
        exact (renNode_becomeLeader hπ hWF_upd hnd hpeers3).2 q
    · have hc2f : ¬ ((src :: n.votes).length ≥ quorum n) := hc2
      have hc2Rf : ¬ ((imgLog π src :: (renNode π n).votes).length ≥ quorum (renNode π n)) := by
        rw [hquorum]
        simp only [List.length_cons, renNode, List.length_map]
        exact hc2
      have e1 : (onVote n src t g).1 = { n with votes := src :: n.votes } := by
        simp only [onVote, hc, ↓reduceIte]
        rw [if_neg] <;> try rfl
        exact hc2f
      have e2 : (onVote (renNode π n) (imgLog π src) t g).1 = { renNode π n with votes := imgLog π src :: (renNode π n).votes } := by
        simp only [onVote, hcR, ↓reduceIte]
        rw [if_neg] <;> try rfl
        simp only [quorum, renNode, List.length_map, List.length_cons,
          (List.mergeSort_perm _ _).length_eq]
        exact hc2
      have e1p : (onVote n src t g).2 = [] := by
        simp only [onVote, hc, ↓reduceIte]
        rw [if_neg] <;> try rfl
        exact hc2f
      have e2p : (onVote (renNode π n) (imgLog π src) t g).2 = [] := by
        simp only [onVote, hcR, ↓reduceIte]
        rw [if_neg] <;> try rfl
        simp only [quorum, renNode, List.length_map, List.length_cons,
          (List.mergeSort_perm _ _).length_eq]
        exact hc2
      constructor
      · rw [e1, e2]
        exact hrel_upd
      · intro q
        rw [e2p, e1p]
        simp
  · have hcf : (n.role == Role.candidate && t == n.currentTerm && g &&
        !n.votes.contains src) = false := bool_eq_false_of_not hc
    have hcRf : ((renNode π n).role == Role.candidate &&
        t == (renNode π n).currentTerm && g &&
        !(renNode π n).votes.contains (imgLog π src)) = false := by
      rw [hcond]; exact hcf
    have e1 : (onVote n src t g).1 = n := by
      simp only [onVote, hcf, Bool.false_eq_true, ↓reduceIte]
    have e2 : (onVote (renNode π n) (imgLog π src) t g).1 = renNode π n := by
      simp only [onVote, hcRf, Bool.false_eq_true, ↓reduceIte]
    have e1p : (onVote n src t g).2 = [] := by
      simp only [onVote, hcf, Bool.false_eq_true, ↓reduceIte]
    have e2p : (onVote (renNode π n) (imgLog π src) t g).2 = [] := by
      simp only [onVote, hcRf, Bool.false_eq_true, ↓reduceIte]
    constructor
    · rw [e1, e2]
      exact nodeRel_refl _
    · intro q
      rw [e2p, e1p]
      simp


theorem renNode_onAppendReply {π : List Nat} (hπ : π ∈ groupLog cfgLog)
    {n : Node} (hWF : NodeWF n) (hnd : n.peers.Nodup)
    (hpeers3 : ∀ x ∈ n.peers, x < 3) {src : NodeId} (hsrc_mem : src ∈ n.peers)
    (t : Term) (i : Nat) (s : Bool) :
    NodeRel (renNode π (onAppendReply n src t s i).1)
        (onAppendReply (renNode π n) (imgLog π src) t s i).1 ∧
    ∀ q, q ∈ (onAppendReply (renNode π n) (imgLog π src) t s i).2 ↔
      ∃ p ∈ (onAppendReply n src t s i).2, q = mapPacketLog π p := by
  have hsrc3 : src < 3 := hpeers3 src hsrc_mem
  have hcond1 : ((renNode π n).role != Role.leader ||
        t != (renNode π n).currentTerm) =
      (n.role != Role.leader || t != n.currentTerm) := by
    simp only [renNode]
  have hval_next : (renNode π n).nextIndex.getD (imgLog π src) 1 =
      n.nextIndex.getD src 1 := by
    simp only [renNode]
    rw [renMap_getD hπ hnd hpeers3 hWF.sortedNext hWF.keysNext,
      preLog_imgLog hπ hsrc3]
  have hval_match : (renNode π n).matchIndex.getD (imgLog π src) 0 =
      n.matchIndex.getD src 0 := by
    simp only [renNode]
    rw [renMap_getD hπ hnd hpeers3 hWF.sortedMatch hWF.keysMatch,
      preLog_imgLog hπ hsrc3]
  by_cases hc1 : (n.role != Role.leader || t != n.currentTerm) = true
  · have hc1R : ((renNode π n).role != Role.leader ||
        t != (renNode π n).currentTerm) = true := by
      rw [hcond1]; exact hc1
    have e1 : (onAppendReply n src t s i).1 = n := by
      simp only [onAppendReply, hc1, ↓reduceIte]
    have e2 : (onAppendReply (renNode π n) (imgLog π src) t s i).1 =
        renNode π n := by
      simp only [onAppendReply, hc1R, ↓reduceIte]
    have e1p : (onAppendReply n src t s i).2 = [] := by
      simp only [onAppendReply, hc1, ↓reduceIte]
    have e2p : (onAppendReply (renNode π n) (imgLog π src) t s i).2 = [] := by
      simp only [onAppendReply, hc1R, ↓reduceIte]
    constructor
    · rw [e1, e2]
      exact nodeRel_refl _
    · intro q
      rw [e2p, e1p]
      simp
  · have hc1f : (n.role != Role.leader || t != n.currentTerm) = false :=
      bool_eq_false_of_not hc1
    have hc1Rf : ((renNode π n).role != Role.leader ||
        t != (renNode π n).currentTerm) = false := by
      rw [hcond1]; exact hc1f
    by_cases hs : s = true
    · have hWF_upd : NodeWF { n with matchIndex := n.matchIndex.insert src (max (n.matchIndex.getD src 0) i), nextIndex := n.nextIndex.insert src (max (n.nextIndex.getD src 1) (i + 1)) } :=
        ⟨Leanto.Map.sorted_insert hWF.sortedNext _ _,
         Leanto.Map.sorted_insert hWF.sortedMatch _ _,
         fun k hk => by
           rw [Leanto.Map.mem_insert] at hk
           rcases hk with rfl | hk
           · exact hsrc_mem
           · exact hWF.keysNext k hk,
         fun k hk => by
           rw [Leanto.Map.mem_insert] at hk
           rcases hk with rfl | hk
           · exact hsrc_mem
           · exact hWF.keysMatch k hk⟩
      have hrel_upd : NodeRel (renNode π { n with matchIndex := n.matchIndex.insert src (max (n.matchIndex.getD src 0) i), nextIndex := n.nextIndex.insert src (max (n.nextIndex.getD src 1) (i + 1)) }) { renNode π n with matchIndex := (renNode π n).matchIndex.insert (imgLog π src) (max ((renNode π n).matchIndex.getD (imgLog π src) 0) i), nextIndex := (renNode π n).nextIndex.insert (imgLog π src) (max ((renNode π n).nextIndex.getD (imgLog π src) 1) (i + 1)) } := by
        refine ⟨by simp [renNode], by simp [renNode], by simp [renNode],
          by simp [renNode], by simp [renNode], by simp [renNode],
          by simp [renNode], by simp [renNode], by simp [renNode],
          by simp [renNode], ?_, ?_⟩
        · intro q
          show (renMap π n.peers
            (n.nextIndex.insert src (max (n.nextIndex.getD src 1) (i + 1)))).get? q = _
          rw [hval_next, renMap_insert_get hπ hnd hpeers3 hWF.sortedNext hWF.keysNext
            hsrc_mem]
          rfl
        · intro q
          show (renMap π n.peers
            (n.matchIndex.insert src (max (n.matchIndex.getD src 0) i))).get? q = _
          rw [hval_match, renMap_insert_get hπ hnd hpeers3 hWF.sortedMatch hWF.keysMatch
            hsrc_mem]
          rfl
      have e1 : (onAppendReply n src t s i).1 =
          advanceCommit { n with matchIndex := n.matchIndex.insert src (max (n.matchIndex.getD src 0) i), nextIndex := n.nextIndex.insert src (max (n.nextIndex.getD src 1) (i + 1)) } := by
        simp only [onAppendReply, hc1f, hs, Bool.false_eq_true, ↓reduceIte]
      have e2 : (onAppendReply (renNode π n) (imgLog π src) t s i).1 =
          advanceCommit { renNode π n with matchIndex := (renNode π n).matchIndex.insert (imgLog π src) (max ((renNode π n).matchIndex.getD (imgLog π src) 0) i), nextIndex := (renNode π n).nextIndex.insert (imgLog π src) (max ((renNode π n).nextIndex.getD (imgLog π src) 1) (i + 1)) } := by
        simp only [onAppendReply, hc1Rf, hs, Bool.false_eq_true, ↓reduceIte]
      have e1p : (onAppendReply n src t s i).2 = [] := by
        simp only [onAppendReply, hc1f, hs, Bool.false_eq_true, ↓reduceIte]
      have e2p : (onAppendReply (renNode π n) (imgLog π src) t s i).2 = [] := by
        simp only [onAppendReply, hc1Rf, hs, Bool.false_eq_true, ↓reduceIte]
      constructor
      · rw [e1, e2]
        exact nodeRel_trans (renNode_advanceCommit hπ hWF_upd hnd hpeers3)
          (advanceCommit_rel hrel_upd)
      · intro q
        rw [e2p, e1p]
        simp
    · have hsf : s = false := bool_eq_false_of_not hs
      have hWF_upd : NodeWF { n with nextIndex := n.nextIndex.insert src (max 1 (min (n.nextIndex.getD src 1 - 1) (i + 1))) } :=
        ⟨Leanto.Map.sorted_insert hWF.sortedNext _ _, hWF.sortedMatch,
         fun k hk => by
           rw [Leanto.Map.mem_insert] at hk
           rcases hk with rfl | hk
           · exact hsrc_mem
           · exact hWF.keysNext k hk,
         hWF.keysMatch⟩
      have hrel_upd : NodeRel (renNode π { n with nextIndex := n.nextIndex.insert src (max 1 (min (n.nextIndex.getD src 1 - 1) (i + 1))) }) { renNode π n with nextIndex := (renNode π n).nextIndex.insert (imgLog π src) (max 1 (min ((renNode π n).nextIndex.getD (imgLog π src) 1 - 1) (i + 1))) } := by
        refine ⟨by simp [renNode], by simp [renNode], by simp [renNode],
          by simp [renNode], by simp [renNode], by simp [renNode],
          by simp [renNode], by simp [renNode], by simp [renNode],
          by simp [renNode], ?_, fun k => by simp [renNode]⟩
        intro q
        show (renMap π n.peers
          (n.nextIndex.insert src (max 1 (min (n.nextIndex.getD src 1 - 1) (i + 1))))).get? q = _
        rw [hval_next, renMap_insert_get hπ hnd hpeers3 hWF.sortedNext hWF.keysNext
          hsrc_mem]
        rfl
      have e1 : (onAppendReply n src t s i).1 =
          { n with nextIndex := n.nextIndex.insert src (max 1 (min (n.nextIndex.getD src 1 - 1) (i + 1))) } := by
        simp only [onAppendReply, hc1f, hsf, Bool.false_eq_true, ↓reduceIte]
      have e2 : (onAppendReply (renNode π n) (imgLog π src) t s i).1 =
          { renNode π n with nextIndex := (renNode π n).nextIndex.insert (imgLog π src) (max 1 (min ((renNode π n).nextIndex.getD (imgLog π src) 1 - 1) (i + 1))) } := by
        simp only [onAppendReply, hc1Rf, hsf, Bool.false_eq_true, ↓reduceIte]
      have e1p : (onAppendReply n src t s i).2 =
          [appendFor { n with nextIndex := n.nextIndex.insert src (max 1 (min (n.nextIndex.getD src 1 - 1) (i + 1))) } src] := by
        simp only [onAppendReply, hc1f, hsf, Bool.false_eq_true, ↓reduceIte]
      have e2p : (onAppendReply (renNode π n) (imgLog π src) t s i).2 =
          [appendFor { renNode π n with nextIndex := (renNode π n).nextIndex.insert (imgLog π src) (max 1 (min ((renNode π n).nextIndex.getD (imgLog π src) 1 - 1) (i + 1))) } (imgLog π src)] := by
        simp only [onAppendReply, hc1Rf, hsf, Bool.false_eq_true, ↓reduceIte]
      constructor
      · rw [e1, e2]
        exact hrel_upd
      · intro q
        rw [e2p, e1p]
        have hmem_img : imgLog π src ∈
            { renNode π n with nextIndex := (renNode π n).nextIndex.insert (imgLog π src) (max 1 (min ((renNode π n).nextIndex.getD (imgLog π src) 1 - 1) (i + 1))) }.peers := by
          show imgLog π src ∈ (renNode π n).peers
          rw [show (renNode π n).peers =
            (n.peers.map (imgLog π)).mergeSort (· ≤ ·) from rfl,
            (List.mergeSort_perm _ _).mem_iff]
          exact List.mem_map.mpr ⟨src, hsrc_mem, rfl⟩
        have happ := appendFor_renNode hπ hrel_upd hWF_upd hnd hpeers3 hmem_img
        rw [preLog_imgLog hπ hsrc3] at happ
        simp [happ]


theorem renNode_step {π : List Nat} (hπ : π ∈ groupLog cfgLog)
    {n : Node} (hWF : NodeWF n) (hnd : n.peers.Nodup)
    (hpeers3 : ∀ x ∈ n.peers, x < 3) (e : Event)
    (hev : ∀ p : Packet, e = Event.recv p →
      p.src < 3 ∧ p.src ≠ n.id ∧ p.src ∈ n.peers) :
    NodeRel (renNode π (Examples.Raft.step n e).1)
        (Examples.Raft.step (renNode π n) (renEvNode π e)).1 ∧
    ∀ q, q ∈ (Examples.Raft.step (renNode π n) (renEvNode π e)).2 ↔
      ∃ p ∈ (Examples.Raft.step n e).2, q = mapPacketLog π p := by
  cases e with
  | electionTimeout =>
    simp only [renEvNode]
    by_cases hleader : (n.role == Role.leader) = true
    · have hleaderR : ((renNode π n).role == Role.leader) = true := by
        simp only [renNode]
        exact hleader
      have e1 : (Examples.Raft.step n Event.electionTimeout).1 = n := by
        simp [Examples.Raft.step, hleader]
      have e2 : (Examples.Raft.step (renNode π n) Event.electionTimeout).1 =
          renNode π n := by
        simp [Examples.Raft.step, hleaderR]
      have e1p : (Examples.Raft.step n Event.electionTimeout).2 = [] := by
        simp [Examples.Raft.step, hleader]
      have e2p : (Examples.Raft.step (renNode π n) Event.electionTimeout).2 = [] := by
        simp [Examples.Raft.step, hleaderR]
      constructor
      · rw [e1, e2]
        exact nodeRel_refl _
      · intro q
        rw [e2p, e1p]
        simp
    · have hleaderR : ¬ ((renNode π n).role == Role.leader) = true := by
        simp only [renNode]
        exact hleader
      by_cases hheard : n.heard = true
      · have hheardR : (renNode π n).heard = true := hheard
        have e1 : (Examples.Raft.step n Event.electionTimeout).1 =
            { n with heard := false } := by
          simp [Examples.Raft.step, hleader, hheard]
        have e2 : (Examples.Raft.step (renNode π n) Event.electionTimeout).1 =
            { renNode π n with heard := false } := by
          simp [Examples.Raft.step, hleaderR, hheardR]
        have e1p : (Examples.Raft.step n Event.electionTimeout).2 = [] := by
          simp [Examples.Raft.step, hleader, hheard]
        have e2p : (Examples.Raft.step (renNode π n) Event.electionTimeout).2 = [] := by
          simp [Examples.Raft.step, hleaderR, hheardR]
        constructor
        · rw [e1, e2]
          refine ⟨by simp [renNode], by simp [renNode], by simp [renNode],
            by simp [renNode], by simp [renNode], by simp [renNode],
            by simp [renNode], by simp [renNode], by simp [renNode],
            by simp [renNode], fun k => by simp [renNode],
            fun k => by simp [renNode]⟩
        · intro q
          rw [e2p, e1p]
          simp
      · have hheardR : ¬ (renNode π n).heard = true := hheard
        have e1 : (Examples.Raft.step n Event.electionTimeout).1 =
            (startElection n).1 := by
          simp [Examples.Raft.step, hleader, hheard]
        have e2 : (Examples.Raft.step (renNode π n) Event.electionTimeout).1 =
            (startElection (renNode π n)).1 := by
          simp [Examples.Raft.step, hleaderR, hheardR]
        have e1p : (Examples.Raft.step n Event.electionTimeout).2 =
            (startElection n).2 := by
          simp [Examples.Raft.step, hleader, hheard]
        have e2p : (Examples.Raft.step (renNode π n) Event.electionTimeout).2 =
            (startElection (renNode π n)).2 := by
          simp [Examples.Raft.step, hleaderR, hheardR]
        constructor
        · rw [e1, e2]
          exact (renNode_startElection hπ hWF hnd hpeers3).1
        · intro q
          rw [e2p, e1p]
          exact (renNode_startElection hπ hWF hnd hpeers3).2 q
  | heartbeat =>
    simp only [renEvNode]
    by_cases hleader : (n.role == Role.leader) = true
    · have hleaderR : ((renNode π n).role == Role.leader) = true := by
        simp only [renNode]
        exact hleader
      have e1 : (Examples.Raft.step n Event.heartbeat).1 = n := by
        simp [Examples.Raft.step, hleader]
      have e2 : (Examples.Raft.step (renNode π n) Event.heartbeat).1 =
          renNode π n := by
        simp [Examples.Raft.step, hleaderR]
      have e1p : (Examples.Raft.step n Event.heartbeat).2 = replicate n := by
        simp [Examples.Raft.step, hleader]
      have e2p : (Examples.Raft.step (renNode π n) Event.heartbeat).2 =
          replicate (renNode π n) := by
        simp [Examples.Raft.step, hleaderR]
      constructor
      · rw [e1, e2]
        exact nodeRel_refl _
      · intro q
        rw [e2p, e1p]
        exact (replicate_renNode_mem hπ (nodeRel_refl _) hWF hnd hpeers3) q
    · have hleaderR : ¬ ((renNode π n).role == Role.leader) = true := by
        simp only [renNode]
        exact hleader
      have e1 : (Examples.Raft.step n Event.heartbeat).1 = n := by
        simp [Examples.Raft.step, hleader]
      have e2 : (Examples.Raft.step (renNode π n) Event.heartbeat).1 =
          renNode π n := by
        simp [Examples.Raft.step, hleaderR]
      have e1p : (Examples.Raft.step n Event.heartbeat).2 = [] := by
        simp [Examples.Raft.step, hleader]
      have e2p : (Examples.Raft.step (renNode π n) Event.heartbeat).2 = [] := by
        simp [Examples.Raft.step, hleaderR]
      constructor
      · rw [e1, e2]
        exact nodeRel_refl _
      · intro q
        rw [e2p, e1p]
        simp
  | clientRequest cmd =>
    simp only [renEvNode]
    by_cases hleader : (n.role != Role.leader) = true
    · have hleaderR : ((renNode π n).role != Role.leader) = true := by
        simp only [renNode]
        exact hleader
      have e1 : (Examples.Raft.step n (Event.clientRequest cmd)).1 = n := by
        simp [Examples.Raft.step, hleader]
      have e2 : (Examples.Raft.step (renNode π n) (Event.clientRequest cmd)).1 =
          renNode π n := by
        simp [Examples.Raft.step, hleaderR]
      have e1p : (Examples.Raft.step n (Event.clientRequest cmd)).2 = [] := by
        simp [Examples.Raft.step, hleader]
      have e2p : (Examples.Raft.step (renNode π n) (Event.clientRequest cmd)).2 =
          [] := by
        simp [Examples.Raft.step, hleaderR]
      constructor
      · rw [e1, e2]
        exact nodeRel_refl _
      · intro q
        rw [e2p, e1p]
        simp
    · have hleaderR : ¬ ((renNode π n).role != Role.leader) = true := by
        simp only [renNode]
        exact hleader
      have hWF_upd : NodeWF { n with log := n.log.push { term := n.currentTerm, cmd := cmd } } :=
        ⟨hWF.sortedNext, hWF.sortedMatch, hWF.keysNext, hWF.keysMatch⟩
      have hrel_upd : NodeRel (renNode π { n with log := n.log.push { term := n.currentTerm, cmd := cmd } }) { renNode π n with log := (renNode π n).log.push { term := (renNode π n).currentTerm, cmd := cmd } } := by
        refine ⟨by simp [renNode], by simp [renNode], by simp [renNode],
          by simp [renNode], by simp [renNode], by simp [renNode],
          by simp [renNode], by simp [renNode], by simp [renNode],
          by simp [renNode], fun k => by simp [renNode],
          fun k => by simp [renNode]⟩
      have e1 : (Examples.Raft.step n (Event.clientRequest cmd)).1 =
          advanceCommit { n with log := n.log.push { term := n.currentTerm, cmd := cmd } } := by
        simp [Examples.Raft.step, hleader]
      have e2 : (Examples.Raft.step (renNode π n) (Event.clientRequest cmd)).1 =
          advanceCommit { renNode π n with log := (renNode π n).log.push { term := (renNode π n).currentTerm, cmd := cmd } } := by
        simp [Examples.Raft.step, hleaderR]
      have e1p : (Examples.Raft.step n (Event.clientRequest cmd)).2 =
          replicate (advanceCommit { n with log := n.log.push { term := n.currentTerm, cmd := cmd } }) := by
        simp [Examples.Raft.step, hleader]
      have e2p : (Examples.Raft.step (renNode π n) (Event.clientRequest cmd)).2 =
          replicate (advanceCommit { renNode π n with log := (renNode π n).log.push { term := (renNode π n).currentTerm, cmd := cmd } }) := by
        simp [Examples.Raft.step, hleaderR]
      have hrel_result : NodeRel
          (renNode π (advanceCommit { n with log := n.log.push { term := n.currentTerm, cmd := cmd } }))
          (advanceCommit { renNode π n with log := (renNode π n).log.push { term := (renNode π n).currentTerm, cmd := cmd } }) :=
        nodeRel_trans (renNode_advanceCommit hπ hWF_upd hnd hpeers3)
          (advanceCommit_rel hrel_upd)
      have hpeers_adv : (advanceCommit { n with log := n.log.push { term := n.currentTerm, cmd := cmd } }).peers = n.peers :=
        (advanceCommit_preserves hWF_upd).2.2
      constructor
      · rw [e1, e2]
        exact hrel_result
      · intro q
        rw [e2p, e1p]
        have hpack := replicate_renNode_mem hπ hrel_result
          (advanceCommit_preserves hWF_upd).1
          (by rw [hpeers_adv]; exact hnd)
          (by rw [hpeers_adv]; exact hpeers3)
        -- replicate of the pre-commit nodes, via advanceCommit_rel transfer is
        -- not needed: replicate (advanceCommit upd) vs replicate upd differ only
        -- in commitIndex, which replicate reads; use hrel_result directly below.
        exact hpack q
  | recv p =>
    simp only [renEvNode]
    obtain ⟨hsrc3, hsrc_ne, hsrc_mem⟩ := hev p rfl
    obtain ⟨ps, pd, msg⟩ := p
    cases msg with
    | requestVote t li lt =>
      have hobs : NodeRel (renNode π (observeTerm n t))
          (observeTerm (renNode π n) t) := renNode_observeTerm t
      have hrel := nodeRel_trans (renNode_onRequestVote hπ (n := observeTerm n t) ps t li lt).1
        (onRequestVote_rel hobs (imgLog π ps) t li lt).1
      constructor
      · exact hrel
      · intro q
        show q ∈ (onRequestVote (observeTerm (renNode π n) t) (imgLog π ps) t li lt).2 ↔ _
        rw [← (onRequestVote_rel hobs (imgLog π ps) t li lt).2,
          (renNode_onRequestVote hπ (n := observeTerm n t) ps t li lt).2]
        simp only [Examples.Raft.step, List.mem_map]
        constructor <;> rintro ⟨a, ha, rfl⟩ <;> exact ⟨a, ha, rfl⟩
    | vote t g =>
      have hobs : NodeRel (renNode π (observeTerm n t))
          (observeTerm (renNode π n) t) := renNode_observeTerm t
      have hWF_obs : NodeWF (observeTerm n t) := NodeWF_observeTerm hWF _
      have hpeers_obs : (observeTerm n t).peers = n.peers :=
        (observeTerm_preserves hWF _).2.2
      have hnd_obs : (observeTerm n t).peers.Nodup := by
        rw [hpeers_obs]; exact hnd
      have hpeers3_obs : ∀ x ∈ (observeTerm n t).peers, x < 3 := by
        rw [hpeers_obs]; exact hpeers3
      have hrel := nodeRel_trans (renNode_onVote hπ hWF_obs hnd_obs hpeers3_obs ps t g).1
        (onVote_rel hobs (imgLog π ps) t g).1
      constructor
      · exact hrel
      · intro q
        show q ∈ (onVote (observeTerm (renNode π n) t) (imgLog π ps) t g).2 ↔ _
        rw [← (onVote_rel hobs (imgLog π ps) t g).2]
        exact (renNode_onVote hπ hWF_obs hnd_obs hpeers3_obs ps t g).2 q
    | appendEntries t pi pt es c =>
      have hobs : NodeRel (renNode π (observeTerm n t))
          (observeTerm (renNode π n) t) := renNode_observeTerm t
      have hrel := nodeRel_trans (renNode_onAppendEntries hπ (n := observeTerm n t) ps t pi pt es c).1
        (onAppendEntries_rel hobs (imgLog π ps) t pi pt es c).1
      constructor
      · exact hrel
      · intro q
        show q ∈ (onAppendEntries (observeTerm (renNode π n) t) (imgLog π ps) t pi pt es c).2 ↔ _
        rw [← (onAppendEntries_rel hobs (imgLog π ps) t pi pt es c).2,
          (renNode_onAppendEntries hπ (n := observeTerm n t) ps t pi pt es c).2]
        simp only [Examples.Raft.step, List.mem_map]
        constructor <;> rintro ⟨a, ha, rfl⟩ <;> exact ⟨a, ha, rfl⟩
    | appendReply t s i =>
      have hobs : NodeRel (renNode π (observeTerm n t))
          (observeTerm (renNode π n) t) := renNode_observeTerm t
      have hWF_obs : NodeWF (observeTerm n t) := NodeWF_observeTerm hWF _
      have hpeers_obs : (observeTerm n t).peers = n.peers :=
        (observeTerm_preserves hWF _).2.2
      have hnd_obs : (observeTerm n t).peers.Nodup := by
        rw [hpeers_obs]; exact hnd
      have hpeers3_obs : ∀ x ∈ (observeTerm n t).peers, x < 3 := by
        rw [hpeers_obs]; exact hpeers3
      have hsrc_mem_obs : ps ∈ (observeTerm n t).peers := by
        rw [hpeers_obs]; exact hsrc_mem
      have hWF_ren : NodeWF (renNode π n) := renNode_NodeWF hWF
      have hWF_obsR : NodeWF (observeTerm (renNode π n) t) :=
        NodeWF_observeTerm hWF_ren _
      have hrel := nodeRel_trans (renNode_onAppendReply hπ hWF_obs hnd_obs hpeers3_obs
        hsrc_mem_obs t i s).1
        (onAppendReply_rel hobs (renNode_NodeWF hWF_obs) hWF_obsR (imgLog π ps) t i s).1
      constructor
      · exact hrel
      · intro q
        show q ∈ (onAppendReply (observeTerm (renNode π n) t) (imgLog π ps) t s i).2 ↔ _
        rw [← (onAppendReply_rel hobs (renNode_NodeWF hWF_obs) hWF_obsR (imgLog π ps) t i s).2]
        exact (renNode_onAppendReply hπ hWF_obs hnd_obs hpeers3_obs hsrc_mem_obs
          t i s).2 q


/-! ## Well-formedness for the log machine -/

/-- Well-formed states of `raftLog`: 3 nodes whose ids match their
positions, each with peers the other two nodes and per-peer lists indexed
by those peers; `mkSt` hash sums; `sent` the canonical (sorted,
deduplicated) packet list with in-range endpoints; elections canonical
with in-range leaders; counters within the `cfgLog` budgets; ghost lapses
among the seven names the step can add. -/
def raftLogGood (s : St) : Prop :=
  s.nodes.length = 3 ∧
  (∀ i n, s.nodes[i]? = some n → n.id = i ∧
    n.peers = (List.range 3).filter (· != i) ∧
    n.nextIndex.length = n.peers.length ∧ n.matchIndex.length = n.peers.length) ∧
  s.nodesHash = (s.nodes.zipIdx).foldl (fun h p => h + mixHash (hash p.2) (hash p.1)) 0 ∧
  s.sentHash = s.sent.foldl (fun h p => h + hash p) 0 ∧
  s.sent = sortPacketsLog s.sent ∧
  (∀ p ∈ s.sent, p.src < 3 ∧ p.dst < 3 ∧ p.src ≠ p.dst) ∧
  s.elections = canonElections s.elections ∧
  (∀ e ∈ s.elections, e.2 < 3) ∧
  s.timeouts ≤ 2 ∧ s.heartbeats = 0 ∧ s.requests ≤ 1 ∧ s.restarts = 0 ∧
  (∀ x ∈ s.lapses, x ∈ ["termMonotone", "voteStable", "leaderNeedsQuorum",
    "leaderAppendOnly", "commitMonotone", "leaderCompleteness",
    "grantRequiresUpToDate"])

theorem sortPacketsLog_idem (l : List Packet) :
    sortPacketsLog (sortPacketsLog l) = sortPacketsLog l :=
  sortPacketsLog_eq_of_mem_iff (fun x => by simp only [mem_sortPacketsLog])

theorem canonElections_idem (l : List (Nat × Nat)) :
    canonElections (canonElections l) = canonElections l :=
  canonElections_eq_of_mem_iff (fun x => by simp only [canonElections_mem])

theorem sortPacketsLog_nil : sortPacketsLog ([] : List Packet) = [] := by
  simp only [sortPacketsLog, List.mergeSort]
  rfl

theorem raftLogGood_init : raftLogGood raftLog.init := by
  refine ⟨by simp [raftLog, machineLog, ofExplore, State.init, mkSt, cfgLog, canonPackets, canonElections, sortPacketsLog_nil, dedupList], ?_, by simp [raftLog, machineLog, ofExplore, State.init, mkSt, cfgLog, canonPackets, canonElections, sortPacketsLog, dedupList], by simp [raftLog, machineLog, ofExplore, State.init, mkSt, cfgLog, canonPackets, canonElections, sortPacketsLog, dedupList],
    by simp only [raftLog, machineLog, ofExplore, State.init, mkSt, cfgLog, canonPackets, dedupList, List.map_nil, List.mergeSort, sortPacketsLog_nil], ?_, by simp [raftLog, machineLog, ofExplore, State.init, mkSt, cfgLog, canonPackets, canonElections, sortPacketsLog, dedupList], ?_, by simp [raftLog, machineLog, ofExplore, State.init, mkSt, cfgLog, canonPackets, canonElections, sortPacketsLog, dedupList],
    by simp [raftLog, machineLog, ofExplore, State.init, mkSt, cfgLog, canonPackets, canonElections, sortPacketsLog, dedupList], by simp [raftLog, machineLog, ofExplore, State.init, mkSt, cfgLog, canonPackets, canonElections, sortPacketsLog, dedupList], by simp [raftLog, machineLog, ofExplore, State.init, mkSt, cfgLog, canonPackets, canonElections, sortPacketsLog, dedupList], ?_⟩
  · intro i n hi
    simp [raftLog, machineLog, ofExplore, State.init, mkSt] at hi
    obtain ⟨hi3, hrange, hn⟩ := hi
    have hi3eq : hi3 = i := by
      have h := List.getElem?_eq_some_iff.mp hrange
      obtain ⟨hlt, hge⟩ := h
      rw [List.getElem_range] at hge
      exact hge.symm
    subst hn
    subst hi3eq
    refine ⟨rfl, rfl, by simp [cnodeOf, peerMap], by simp [cnodeOf, peerMap]⟩
  · intro p hp
    have hnil : (raftLog.init).sent = [] := by simp [raftLog, machineLog, ofExplore, State.init, mkSt, cfgLog, canonPackets, canonElections, sortPacketsLog, dedupList]
    rw [hnil] at hp
    exact (List.not_mem_nil hp).elim
  · intro e he
    have hnil : (raftLog.init).elections = [] := by simp [raftLog, machineLog, ofExplore, State.init, mkSt, cfgLog, canonPackets, canonElections, sortPacketsLog, dedupList]
    rw [hnil] at he
    exact (List.not_mem_nil he).elim
  · intro x hx
    simp [raftLog, machineLog, ofExplore, mkSt] at hx

theorem mapStLog_nodes_length (π : List Nat) (s : St) :
    (mapStLog π s).nodes.length = s.nodes.length := by
  simp [mapStLog, mkSt]

theorem mapStLog_nodes_getElem? {π : List Nat} (hπ : π ∈ groupLog cfgLog)
    {s : St} (hlen : s.nodes.length = 3) {j : Nat} (hj : j < 3)
    {nC : CNode} (hn : s.nodes[preLog π j]? = some nC) :
    (mapStLog π s).nodes[j]? = some (mapNodeLog π nC) := by
  have hpre3 : preLog π j < 3 := preLog_lt3 hπ hj
  rw [List.getElem?_eq_some_iff]
  refine ⟨by rw [mapStLog_nodes_length, hlen]; exact hj, ?_⟩
  simp only [mapStLog, mkSt, List.getElem_map, List.getElem_range,
    List.getD_eq_getElem?_getD, hn, Option.getD_some]

theorem mem_mapStLog_nodes {π : List Nat} (hπ : π ∈ groupLog cfgLog)
    {s : St} (hlen : s.nodes.length = 3) {x : CNode} :
    x ∈ (mapStLog π s).nodes ↔ ∃ n ∈ s.nodes, x = mapNodeLog π n := by
  constructor
  · intro hx
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hx
    have hj3 : j < 3 := by
      have hlen' : (mapStLog π s).nodes.length = 3 := by
        rw [mapStLog_nodes_length, hlen]
      exact hlen' ▸ (List.getElem?_eq_some_iff.mp hj).1
    obtain ⟨nC, hnC⟩ : ∃ nC, s.nodes[preLog π j]? = some nC := by
      have hpre3 : preLog π j < 3 := preLog_lt3 hπ hj3
      exact ⟨s.nodes[preLog π j]'(by rw [hlen]; exact hpre3),
        List.getElem?_eq_getElem _⟩
    refine ⟨nC, List.mem_iff_getElem?.mpr ⟨preLog π j, hnC⟩, ?_⟩
    have hget := mapStLog_nodes_getElem? hπ hlen hj3 hnC
    rw [hget] at hj
    injection hj with hj'
    exact hj'.symm
  · rintro ⟨n, hn, rfl⟩
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hn
    have hj3 : j < 3 := hlen ▸ (List.getElem?_eq_some_iff.mp hj).1
    have hget := mapStLog_nodes_getElem? hπ hlen (imgLog_lt3 hπ hj3)
      (by rw [preLog_imgLog hπ hj3]; exact hj)
    exact List.mem_iff_getElem?.mpr ⟨imgLog π j, hget⟩

theorem mem_mapStLog_sent {π : List Nat} {s : St} {x : Packet} :
    x ∈ (mapStLog π s).sent ↔ ∃ p ∈ s.sent, x = mapPacketLog π p := by
  show x ∈ sortPacketsLog (s.sent.map (mapPacketLog π)) ↔ _
  rw [mem_sortPacketsLog, List.mem_map]
  exact ⟨fun ⟨p, hp, h⟩ => ⟨p, hp, h.symm⟩, fun ⟨p, hp, h⟩ => ⟨p, hp, h.symm⟩⟩

theorem mem_mapStLog_elections {π : List Nat} {s : St} {x : Nat × Nat} :
    x ∈ (mapStLog π s).elections ↔
      ∃ e ∈ s.elections, x = (e.1, imgLog π e.2) := by
  show x ∈ canonElections (s.elections.map fun e => (e.1, imgLog π e.2)) ↔ _
  rw [canonElections_mem]
  constructor
  · intro hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact ⟨e, he, rfl⟩
  · rintro ⟨e, he, rfl⟩
    exact List.mem_map.mpr ⟨e, he, rfl⟩

theorem raftLogGood_mapStLog {π : List Nat} (hπ : π ∈ groupLog cfgLog)
    {s : St} (hGood : raftLogGood s) : raftLogGood (mapStLog π s) := by
  obtain ⟨hlen, hnodes, hnhash, hshash, hsent_canon, hsent_bounds,
    helec_canon, helec_bounds, htimeout, hheart, hreq, hrest, hlapses⟩ := hGood
  refine ⟨by rw [mapStLog_nodes_length]; exact hlen, ?_,
    by simp [mapStLog, mkSt],
    by simp [mapStLog, mkSt],
    (sortPacketsLog_idem _).symm,
    ?_, (canonElections_idem _).symm, ?_,
    htimeout, hheart, hreq, hrest, hlapses⟩
  · intro j m hj
    have hjlen : (mapStLog π s).nodes.length = 3 := by
      rw [mapStLog_nodes_length]; exact hlen
    have hj3 : j < 3 := hjlen ▸ (List.getElem?_eq_some_iff.mp hj).1
    have hpre3 : preLog π j < 3 := preLog_lt3 hπ hj3
    obtain ⟨nC, hnC⟩ : ∃ nC, s.nodes[preLog π j]? = some nC :=
      ⟨s.nodes[preLog π j]'(by rw [hlen]; exact hpre3), List.getElem?_eq_getElem _⟩
    have hget := mapStLog_nodes_getElem? hπ hlen hj3 hnC
    rw [hget] at hj
    injection hj with hj'
    subst hj'
    obtain ⟨hid, hpeers, hlen_next, hlen_match⟩ :=
      hnodes (preLog π j) nC hnC
    refine ⟨by simp [mapNodeLog, hid, imgLog_preLog hπ hj3],
      by rw [mapNodeLog_peers_of_good hπ (by rw [hid]; exact hpre3) (by rw [hid]; exact hpeers), hid,
        imgLog_preLog hπ hj3],
      by simp [mapNodeLog, hlen_next, mapNodeLog_peers_length],
      by simp [mapNodeLog, hlen_match, mapNodeLog_peers_length]⟩
  · intro p hp
    rw [mem_mapStLog_sent] at hp
    obtain ⟨p0, hp0, rfl⟩ := hp
    obtain ⟨h1, h2, h3⟩ := hsent_bounds p0 hp0
    refine ⟨imgLog_lt3 hπ h1, imgLog_lt3 hπ h2, fun hh => h3 ?_⟩
    exact imgLog_injective hπ hh
  · intro e he
    rw [mem_mapStLog_elections] at he
    obtain ⟨e0, he0, rfl⟩ := he
    exact imgLog_lt3 hπ (helec_bounds e0 he0)


/-! ## Preservation of well-formedness -/

theorem lapsesOf_subset {n n' : Node} {x : String} (hx : x ∈ lapsesOf n n') :
    x ∈ ["termMonotone", "voteStable", "leaderNeedsQuorum", "leaderAppendOnly",
      "commitMonotone"] := by
  by_cases h1 : n.currentTerm ≤ n'.currentTerm <;>
  by_cases h2 : (n'.currentTerm == n.currentTerm) = true <;>
  by_cases h3 : (n.role != Role.leader && n'.role == Role.leader &&
    n'.votes.length < quorum n') = true <;>
  by_cases h4 : (n.role == Role.leader && n'.role == Role.leader &&
    !(n.log.toList.isPrefixOf n'.log.toList)) = true <;>
  by_cases h5 : n.commitIndex ≤ n'.commitIndex <;>
  cases hv : n.votedFor with
  | none => simp_all [lapsesOf] <;> grind
  | some c =>
    by_cases h6 : (n'.votedFor == some c) = true <;> simp_all [lapsesOf] <;> grind

theorem grantLapseLog_eq {n : Node} {out : List Packet} {ev : Ev} {x : String}
    (hx : x ∈ grantLapseLog n out ev) : x = "grantRequiresUpToDate" := by
  cases ev with
  | timeout i => simp [grantLapseLog] at hx
  | heartbeat i => simp [grantLapseLog] at hx
  | request i cmd => simp [grantLapseLog] at hx
  | restart i => simp [grantLapseLog] at hx
  | deliver p =>
    obtain ⟨ps, pd, msg⟩ := p
    cases msg with
    | requestVote t li lt =>
      simp only [grantLapseLog] at hx
      split at hx
      · simp at hx
        exact hx
      · simp at hx
    | vote t g => simp [grantLapseLog] at hx
    | appendEntries t pi pt es c => simp [grantLapseLog] at hx
    | appendReply t s i => simp [grantLapseLog] at hx

theorem completenessLapseLog_eq {s : St} {n n' : Node} {x : String}
    (hx : x ∈ completenessLapseLog s n n') : x = "leaderCompleteness" := by
  by_cases hcond : (n'.role == Role.leader &&
      (n.role != Role.leader || n.currentTerm != n'.currentTerm) &&
      !(s.nodes.all fun b => isPrefix (committedC b) n'.log)) = true
  · simp only [completenessLapseLog, hcond, ↓reduceIte, List.mem_singleton] at hx
    exact hx
  · have hcondf : (n'.role == Role.leader &&
        (n.role != Role.leader || n.currentTerm != n'.currentTerm) &&
        !(s.nodes.all fun b => isPrefix (committedC b) n'.log)) = false :=
      bool_eq_false_of_not hcond
    simp only [completenessLapseLog, hcondf, Bool.false_eq_true, ↓reduceIte] at hx
    simp at hx

theorem cfgLog_timeouts : cfgLog.timeouts = 2 := rfl
theorem cfgLog_heartbeats : cfgLog.heartbeats = 0 := rfl
theorem cfgLog_requests : cfgLog.requests = 1 := rfl
theorem cfgLog_restarts : cfgLog.restarts = 0 := rfl


theorem raftLogGood_step {s s' : St} {i : Ev} (hGood : raftLogGood s)
    (hi : i ∈ raftLog.inputs) (hstep : raftLog.step s i = some s') :
    raftLogGood s' := by
  obtain ⟨hlen, hnodes, hnhash, hshash, hsent_canon, hsent_bounds,
    helec_canon, helec_bounds, htimeout, hheart, hreq, hrest, hlapses⟩ := hGood
  have hstep' : stepLog cfgLog Examples.Raft.step s i = some s' := hstep
  have hen : enabledLog cfgLog s i = true := by
    refine Classical.byContradiction (fun hcon => ?_)
    have hf : enabledLog cfgLog s i = false := bool_eq_false_of_not hcon
    simp [stepLog, hf] at hstep'
  have hWF_nodeOfC : ∀ {nC : CNode}, NodeWF (nodeOfC nC) := fun {nC} =>
    ⟨sorted_mapOfPeers _ _, sorted_mapOfPeers _ _,
     keys_mapOfPeers_subset _ _, keys_mapOfPeers_subset _ _⟩
  cases hev : targetLog i with
  | none =>
    cases h0 : s.nodes[0]? with
    | none => simp [stepLog, hen, hev, h0] at hstep'
    | some nC0 => simp [stepLog, hen, hev, h0] at hstep'
  | some idx =>
    cases hnode : s.nodes[idx]? with
    | none => simp [stepLog, hen, hev, hnode] at hstep'
    | some nC =>
      obtain ⟨hid, hpeers, hlen_next, hlen_match⟩ := hnodes idx nC hnode
      have hidx3 : idx < 3 := by
        have hlt := (List.getElem?_eq_some_iff.mp hnode).1
        rwa [hlen] at hlt
      have hid3 : (nodeOfC nC).id < 3 := by
        show nC.id < 3
        rw [hid]; exact hidx3
      have hpeers_nodeOfC : (nodeOfC nC).peers =
          (List.range 3).filter (· != (nodeOfC nC).id) := by
        show nC.peers = (List.range 3).filter (· != nC.id)
        rw [hpeers, hid]
      cases i with
      | timeout j =>
        have hidx_eq : idx = j := by
          have h := hev
          simp only [targetLog] at h
          injection h with h'
          exact h'.symm
        rw [hidx_eq] at hnode hpeers hid hidx3
        have henT : s.timeouts < 2 ∧ nC.role != Role.leader := by
          have h := hen
          simp only [enabledLog, hnode, cfgLog_timeouts, Bool.and_eq_true,
            decide_eq_true_eq, beq_iff_eq] at h
          exact ⟨of_decide_eq_true h.1, h.2⟩
        simp only [stepLog, hen, show targetLog (Ev.timeout j) = some j from rfl,
          hnode, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.getD_some] at hstep'
        have hs' : s' = _ := (Option.some.inj hstep').symm
        obtain ⟨hWF', hid', hpeers', hpackets⟩ :=
          step_preserves (n := nodeOfC nC) hWF_nodeOfC hid3 hpeers_nodeOfC
            (e := Event.electionTimeout) (fun p hp => by cases hp)
        subst hs'
        refine ⟨by simp [mkSt, hlen], ?_, rfl, rfl, ?_, ?_, ?_, ?_,
          by simp only [mkSt]; omega, hheart, hreq, hrest, ?_⟩
        · intro k m hk
          by_cases hki : k = j
          · rw [hki] at hk
            have hjm : m = cnodeOf (Examples.Raft.step (nodeOfC nC)
                Event.electionTimeout).1 := by
              have hj2 := hk
              simp only [mkSt, List.getElem?_set, eq_self_iff_true, ↓reduceIte, hlen, hidx3] at hj2
              exact (Option.some.inj hj2).symm
            subst hjm
            refine ⟨hid'.trans (hid.trans hki.symm), hpeers'.trans (hpeers.trans (by rw [hki])),
              by simp [cnodeOf, peerMap], by simp [cnodeOf, peerMap]⟩
          · have hjm : s.nodes[k]? = some m := by
              have hj' := hk
              simp only [mkSt, List.getElem?_set, show ¬(j = k) from fun h => hki h.symm, ↓reduceIte] at hj'
              exact hj'
            exact hnodes k m hjm
        · show insertPacketsLog s.sent
              (Examples.Raft.step (nodeOfC nC) Event.electionTimeout).2 =
            sortPacketsLog (insertPacketsLog s.sent
              (Examples.Raft.step (nodeOfC nC) Event.electionTimeout).2)
          rw [hsent_canon,
            insertPacketsLog_eq_sort _ _ (nodup_sortPacketsLog s.sent)
              (pairwise_sortPacketsLog s.sent), sortPacketsLog_idem]
        · intro p hp
          have hp' : p ∈ insertPacketsLog s.sent
              (Examples.Raft.step (nodeOfC nC) Event.electionTimeout).2 := hp
          rw [mem_insertPacketsLog] at hp'
          rcases hp' with hp' | hp'
          · exact hsent_bounds p hp'
          · exact hpackets p hp'
        · by_cases hle : ((Examples.Raft.step (nodeOfC nC)
              Event.electionTimeout).1.role == Role.leader &&
            ((nodeOfC nC).role != Role.leader ||
              (nodeOfC nC).currentTerm !=
                (Examples.Raft.step (nodeOfC nC) Event.electionTimeout).1.currentTerm)) = true
          · simp only [mkSt, hle, ↓reduceIte]
            exact (canonElections_idem _).symm
          · have hlef : ((Examples.Raft.step (nodeOfC nC)
                Event.electionTimeout).1.role == Role.leader &&
              ((nodeOfC nC).role != Role.leader ||
                (nodeOfC nC).currentTerm !=
                  (Examples.Raft.step (nodeOfC nC) Event.electionTimeout).1.currentTerm)) = false :=
              bool_eq_false_of_not hle
            simp only [mkSt, hlef, Bool.false_eq_true, ↓reduceIte]
            exact helec_canon
        · intro e he
          by_cases hle : ((Examples.Raft.step (nodeOfC nC)
                Event.electionTimeout).1.role == Role.leader &&
              ((nodeOfC nC).role != Role.leader ||
                (nodeOfC nC).currentTerm !=
                  (Examples.Raft.step (nodeOfC nC) Event.electionTimeout).1.currentTerm)) = true
          · simp only [mkSt, hle, ↓reduceIte] at he
            rw [canonElections_mem] at he
            rcases List.mem_cons.mp he with rfl | he
            · exact hidx3
            · exact helec_bounds _ he
          · have hlef : ((Examples.Raft.step (nodeOfC nC)
                Event.electionTimeout).1.role == Role.leader &&
              ((nodeOfC nC).role != Role.leader ||
                (nodeOfC nC).currentTerm !=
                  (Examples.Raft.step (nodeOfC nC) Event.electionTimeout).1.currentTerm)) = false :=
              bool_eq_false_of_not hle
            simp only [mkSt, hlef, Bool.false_eq_true, ↓reduceIte] at he
            exact helec_bounds _ he
        · intro x hx
          have hx' : x ∈ s.lapses ++ (lapsesOf (nodeOfC nC)
                (Examples.Raft.step (nodeOfC nC) Event.electionTimeout).1 ++
              grantLapseLog (nodeOfC nC)
                (Examples.Raft.step (nodeOfC nC) Event.electionTimeout).2
                (Ev.timeout j) ++
              completenessLapseLog s (nodeOfC nC)
                (Examples.Raft.step (nodeOfC nC) Event.electionTimeout).1).filter
                (!s.lapses.contains ·) := hx
          rw [List.mem_append, List.mem_filter] at hx'
          by_cases h1 : x ∈ s.lapses
          · exact hlapses x h1
          by_cases h2 : x ∈ lapsesOf (nodeOfC nC) (Examples.Raft.step (nodeOfC nC) Event.electionTimeout).1
          · have hsub := lapsesOf_subset h2
            exact (by decide : (["termMonotone", "voteStable", "leaderNeedsQuorum", "leaderAppendOnly", "commitMonotone"] : List String) ⊆ ["termMonotone", "voteStable", "leaderNeedsQuorum", "leaderAppendOnly", "commitMonotone", "leaderCompleteness", "grantRequiresUpToDate"]) hsub
          by_cases h3 : x ∈ grantLapseLog (nodeOfC nC) (Examples.Raft.step (nodeOfC nC) Event.electionTimeout).2 (Ev.timeout j)
          · rw [grantLapseLog_eq h3]
            decide
          by_cases h4 : x ∈ completenessLapseLog s (nodeOfC nC) (Examples.Raft.step (nodeOfC nC) Event.electionTimeout).1
          · rw [completenessLapseLog_eq h4]
            decide
          · simp [h1, h2, h3, h4] at hx'
      | heartbeat j =>
        have hidx_eq : idx = j := by
          have h := hev
          simp only [targetLog] at h
          injection h with h'
          exact h'.symm
        rw [hidx_eq] at hnode hpeers hid hidx3
        simp [enabledLog, cfgLog_heartbeats] at hen
      | request j cmd =>
        have hidx_eq : idx = j := by
          have h := hev
          simp only [targetLog] at h
          injection h with h'
          exact h'.symm
        rw [hidx_eq] at hnode hpeers hid hidx3
        have henR : s.requests < 1 ∧ cmd = s!"c{s.requests}" ∧ nC.role == Role.leader := by
          have h := hen
          simp only [enabledLog, hnode, cfgLog_requests, Bool.and_eq_true,
            decide_eq_true_eq, beq_iff_eq] at h
          exact ⟨of_decide_eq_true h.1.1, h.1.2, by rw [beq_iff_eq]; exact h.2⟩
        simp only [stepLog, hen, show targetLog (Ev.request j cmd) = some j from rfl,
          hnode, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.getD_some] at hstep'
        have hs' : s' = _ := (Option.some.inj hstep').symm
        obtain ⟨hWF', hid', hpeers', hpackets⟩ :=
          step_preserves (n := nodeOfC nC) hWF_nodeOfC hid3 hpeers_nodeOfC
            (e := Event.clientRequest cmd) (fun p hp => by cases hp)
        subst hs'
        refine ⟨by simp [mkSt, hlen], ?_, rfl, rfl, ?_, ?_, ?_, ?_,
          htimeout, hheart, by simp only [mkSt]; omega, hrest, ?_⟩
        · intro k m hk
          by_cases hki : k = j
          · rw [hki] at hk
            have hjm : m = cnodeOf (Examples.Raft.step (nodeOfC nC)
                (Event.clientRequest cmd)).1 := by
              have hj2 := hk
              simp only [mkSt, List.getElem?_set, eq_self_iff_true, ↓reduceIte, hlen, hidx3] at hj2
              exact (Option.some.inj hj2).symm
            subst hjm
            refine ⟨hid'.trans (hid.trans hki.symm), hpeers'.trans (hpeers.trans (by rw [hki])),
              by simp [cnodeOf, peerMap], by simp [cnodeOf, peerMap]⟩
          · have hjm : s.nodes[k]? = some m := by
              have hj' := hk
              simp only [mkSt, List.getElem?_set, show ¬(j = k) from fun h => hki h.symm, ↓reduceIte] at hj'
              exact hj'
            exact hnodes k m hjm
        · show insertPacketsLog s.sent
              (Examples.Raft.step (nodeOfC nC) (Event.clientRequest cmd)).2 =
            sortPacketsLog (insertPacketsLog s.sent
              (Examples.Raft.step (nodeOfC nC) (Event.clientRequest cmd)).2)
          rw [hsent_canon,
            insertPacketsLog_eq_sort _ _ (nodup_sortPacketsLog s.sent)
              (pairwise_sortPacketsLog s.sent), sortPacketsLog_idem]
        · intro p hp
          have hp' : p ∈ insertPacketsLog s.sent
              (Examples.Raft.step (nodeOfC nC) (Event.clientRequest cmd)).2 := hp
          rw [mem_insertPacketsLog] at hp'
          rcases hp' with hp' | hp'
          · exact hsent_bounds p hp'
          · exact hpackets p hp'
        · by_cases hle : ((Examples.Raft.step (nodeOfC nC)
              (Event.clientRequest cmd)).1.role == Role.leader &&
            ((nodeOfC nC).role != Role.leader ||
              (nodeOfC nC).currentTerm !=
                (Examples.Raft.step (nodeOfC nC) (Event.clientRequest cmd)).1.currentTerm)) = true
          · simp only [mkSt, hle, ↓reduceIte]
            exact (canonElections_idem _).symm
          · have hlef : ((Examples.Raft.step (nodeOfC nC)
                (Event.clientRequest cmd)).1.role == Role.leader &&
              ((nodeOfC nC).role != Role.leader ||
                (nodeOfC nC).currentTerm !=
                  (Examples.Raft.step (nodeOfC nC) (Event.clientRequest cmd)).1.currentTerm)) = false :=
              bool_eq_false_of_not hle
            simp only [mkSt, hlef, Bool.false_eq_true, ↓reduceIte]
            exact helec_canon
        · intro e he
          by_cases hle : ((Examples.Raft.step (nodeOfC nC)
                (Event.clientRequest cmd)).1.role == Role.leader &&
              ((nodeOfC nC).role != Role.leader ||
                (nodeOfC nC).currentTerm !=
                  (Examples.Raft.step (nodeOfC nC) (Event.clientRequest cmd)).1.currentTerm)) = true
          · simp only [mkSt, hle, ↓reduceIte] at he
            rw [canonElections_mem] at he
            rcases List.mem_cons.mp he with rfl | he
            · exact hidx3
            · exact helec_bounds _ he
          · have hlef : ((Examples.Raft.step (nodeOfC nC)
                (Event.clientRequest cmd)).1.role == Role.leader &&
              ((nodeOfC nC).role != Role.leader ||
                (nodeOfC nC).currentTerm !=
                  (Examples.Raft.step (nodeOfC nC) (Event.clientRequest cmd)).1.currentTerm)) = false :=
              bool_eq_false_of_not hle
            simp only [mkSt, hlef, Bool.false_eq_true, ↓reduceIte] at he
            exact helec_bounds _ he
        · intro x hx
          have hx' : x ∈ s.lapses ++ (lapsesOf (nodeOfC nC)
                (Examples.Raft.step (nodeOfC nC) (Event.clientRequest cmd)).1 ++
              grantLapseLog (nodeOfC nC)
                (Examples.Raft.step (nodeOfC nC) (Event.clientRequest cmd)).2
                (Ev.request j cmd) ++
              completenessLapseLog s (nodeOfC nC)
                (Examples.Raft.step (nodeOfC nC)
                  (Event.clientRequest cmd)).1).filter
                (!s.lapses.contains ·) := hx
          rw [List.mem_append, List.mem_filter] at hx'
          by_cases h1 : x ∈ s.lapses
          · exact hlapses x h1
          by_cases h2 : x ∈ lapsesOf (nodeOfC nC) (Examples.Raft.step (nodeOfC nC) (Event.clientRequest cmd)).1
          · have hsub := lapsesOf_subset h2
            exact (by decide : (["termMonotone", "voteStable", "leaderNeedsQuorum", "leaderAppendOnly", "commitMonotone"] : List String) ⊆ ["termMonotone", "voteStable", "leaderNeedsQuorum", "leaderAppendOnly", "commitMonotone", "leaderCompleteness", "grantRequiresUpToDate"]) hsub
          by_cases h3 : x ∈ grantLapseLog (nodeOfC nC) (Examples.Raft.step (nodeOfC nC) (Event.clientRequest cmd)).2 (Ev.request j cmd)
          · rw [grantLapseLog_eq h3]
            decide
          by_cases h4 : x ∈ completenessLapseLog s (nodeOfC nC) (Examples.Raft.step (nodeOfC nC) (Event.clientRequest cmd)).1
          · rw [completenessLapseLog_eq h4]
            decide
          · simp [h1, h2, h3, h4] at hx'
      | restart j =>
        have hidx_eq : idx = j := by
          have h := hev
          simp only [targetLog] at h
          injection h with h'
          exact h'.symm
        rw [hidx_eq] at hnode hpeers hid hidx3
        simp [enabledLog, cfgLog_restarts] at hen
      | deliver p =>
        have hidx_eq : idx = p.dst := by
          have h := hev
          simp only [targetLog] at h
          injection h with h'
          exact h'.symm
        rw [hidx_eq] at hnode hpeers hid hidx3
        have hsent_p : p ∈ s.sent := by
          have h := hen
          simp only [enabledLog, List.contains_iff_mem] at h
          exact h
        obtain ⟨hpsrc, hpdst, hpsrc_ne⟩ := hsent_bounds p hsent_p
        have hsrc_mem_obs : p.src ∈ (nodeOfC nC).peers := by
          show p.src ∈ nC.peers
          rw [hpeers]
          exact mem_peers_explicit.mpr ⟨hpsrc, hpsrc_ne⟩
        simp only [stepLog, hen, show targetLog (Ev.deliver p) = some p.dst from rfl,
          hnode, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.getD_some] at hstep'
        have hs' : s' = _ := (Option.some.inj hstep').symm
        obtain ⟨hWF', hid', hpeers', hpackets⟩ :=
          step_preserves (n := nodeOfC nC) hWF_nodeOfC hid3 hpeers_nodeOfC
            (e := Event.recv p) (fun q hq => by
              injection hq with hq'
              subst hq'
              exact ⟨hpsrc, by show p.src ≠ nC.id; rw [hid]; exact hpsrc_ne, hsrc_mem_obs⟩)
        subst hs'
        refine ⟨by simp [mkSt, hlen], ?_, rfl, rfl, ?_, ?_, ?_, ?_,
          htimeout, hheart, hreq, hrest, ?_⟩
        · intro k m hk
          by_cases hki : k = p.dst
          · rw [hki] at hk
            have hjm : m = cnodeOf (Examples.Raft.step (nodeOfC nC)
                (Event.recv p)).1 := by
              have hj2 := hk
              simp only [mkSt, List.getElem?_set, eq_self_iff_true, ↓reduceIte, hlen, hidx3] at hj2
              exact (Option.some.inj hj2).symm
            subst hjm
            refine ⟨hid'.trans (hid.trans hki.symm), hpeers'.trans (hpeers.trans (by rw [hki])),
              by simp [cnodeOf, peerMap], by simp [cnodeOf, peerMap]⟩
          · have hjm : s.nodes[k]? = some m := by
              have hj' := hk
              simp only [mkSt, List.getElem?_set, show ¬(p.dst = k) from fun h => hki h.symm, ↓reduceIte] at hj'
              exact hj'
            exact hnodes k m hjm
        · show insertPacketsLog s.sent
              (Examples.Raft.step (nodeOfC nC) (Event.recv p)).2 =
            sortPacketsLog (insertPacketsLog s.sent
              (Examples.Raft.step (nodeOfC nC) (Event.recv p)).2)
          rw [hsent_canon,
            insertPacketsLog_eq_sort _ _ (nodup_sortPacketsLog s.sent)
              (pairwise_sortPacketsLog s.sent), sortPacketsLog_idem]
        · intro p' hp'
          have hp'' : p' ∈ insertPacketsLog s.sent
              (Examples.Raft.step (nodeOfC nC) (Event.recv p)).2 := hp'
          rw [mem_insertPacketsLog] at hp''
          rcases hp'' with hp'' | hp''
          · exact hsent_bounds p' hp''
          · exact hpackets p' hp''
        · by_cases hle : ((Examples.Raft.step (nodeOfC nC)
              (Event.recv p)).1.role == Role.leader &&
            ((nodeOfC nC).role != Role.leader ||
              (nodeOfC nC).currentTerm !=
                (Examples.Raft.step (nodeOfC nC) (Event.recv p)).1.currentTerm)) = true
          · simp only [mkSt, hle, ↓reduceIte]
            exact (canonElections_idem _).symm
          · have hlef : ((Examples.Raft.step (nodeOfC nC)
                (Event.recv p)).1.role == Role.leader &&
              ((nodeOfC nC).role != Role.leader ||
                (nodeOfC nC).currentTerm !=
                  (Examples.Raft.step (nodeOfC nC) (Event.recv p)).1.currentTerm)) = false :=
              bool_eq_false_of_not hle
            simp only [mkSt, hlef, Bool.false_eq_true, ↓reduceIte]
            exact helec_canon
        · intro e he
          by_cases hle : ((Examples.Raft.step (nodeOfC nC)
                (Event.recv p)).1.role == Role.leader &&
              ((nodeOfC nC).role != Role.leader ||
                (nodeOfC nC).currentTerm !=
                  (Examples.Raft.step (nodeOfC nC) (Event.recv p)).1.currentTerm)) = true
          · simp only [mkSt, hle, ↓reduceIte] at he
            rw [canonElections_mem] at he
            rcases List.mem_cons.mp he with rfl | he
            · exact hidx3
            · exact helec_bounds _ he
          · have hlef : ((Examples.Raft.step (nodeOfC nC)
                (Event.recv p)).1.role == Role.leader &&
              ((nodeOfC nC).role != Role.leader ||
                (nodeOfC nC).currentTerm !=
                  (Examples.Raft.step (nodeOfC nC) (Event.recv p)).1.currentTerm)) = false :=
              bool_eq_false_of_not hle
            simp only [mkSt, hlef, Bool.false_eq_true, ↓reduceIte] at he
            exact helec_bounds _ he
        · intro x hx
          have hx' : x ∈ s.lapses ++ (lapsesOf (nodeOfC nC)
                (Examples.Raft.step (nodeOfC nC) (Event.recv p)).1 ++
              grantLapseLog (nodeOfC nC)
                (Examples.Raft.step (nodeOfC nC) (Event.recv p)).2
                (Ev.deliver p) ++
              completenessLapseLog s (nodeOfC nC)
                (Examples.Raft.step (nodeOfC nC) (Event.recv p)).1).filter
                (!s.lapses.contains ·) := hx
          rw [List.mem_append, List.mem_filter] at hx'
          by_cases h1 : x ∈ s.lapses
          · exact hlapses x h1
          by_cases h2 : x ∈ lapsesOf (nodeOfC nC) (Examples.Raft.step (nodeOfC nC) (Event.recv p)).1
          · have hsub := lapsesOf_subset h2
            exact (by decide : (["termMonotone", "voteStable", "leaderNeedsQuorum", "leaderAppendOnly", "commitMonotone"] : List String) ⊆ ["termMonotone", "voteStable", "leaderNeedsQuorum", "leaderAppendOnly", "commitMonotone", "leaderCompleteness", "grantRequiresUpToDate"]) hsub
          by_cases h3 : x ∈ grantLapseLog (nodeOfC nC) (Examples.Raft.step (nodeOfC nC) (Event.recv p)).2 (Ev.deliver p)
          · rw [grantLapseLog_eq h3]
            decide
          by_cases h4 : x ∈ completenessLapseLog s (nodeOfC nC) (Examples.Raft.step (nodeOfC nC) (Event.recv p)).1
          · rw [completenessLapseLog_eq h4]
            decide
          · simp [h1, h2, h3, h4] at hx'


/-! ## Step commutation helpers -/

theorem nodeRel_symm {a b : Node} (h : NodeRel a b) : NodeRel b a :=
  ⟨h.id.symm, h.peers.symm, h.currentTerm.symm, h.votedFor.symm, h.log.symm,
    h.role.symm, h.commitIndex.symm, h.leader.symm, h.heard.symm, h.votes.symm,
    fun k => (h.nextEq k).symm, fun k => (h.matchEq k).symm⟩

theorem renNode_rel_congr {π : List Nat} (hπ : π ∈ groupLog cfgLog)
    {a b : Node} (h : NodeRel a b) (ha : NodeWF a) (hb : NodeWF b)
    (hnd : a.peers.Nodup) (hpeers3 : ∀ x ∈ a.peers, x < 3) :
    NodeRel (renNode π a) (renNode π b) := by
  have hpeers3_b : ∀ x ∈ b.peers, x < 3 := h.peers ▸ hpeers3
  have hnd_b : b.peers.Nodup := h.peers ▸ hnd
  refine ⟨by simp [renNode, h.id], by simp [renNode, h.peers],
    by simp [renNode, h.currentTerm], by simp [renNode, h.votedFor],
    by simp [renNode, h.log], by simp [renNode, h.role],
    by simp [renNode, h.commitIndex], by simp [renNode, h.leader],
    by simp [renNode, h.heard], by simp [renNode, h.votes], ?_, ?_⟩
  · intro q
    show (renMap π a.peers a.nextIndex).get? q =
      (renMap π b.peers b.nextIndex).get? q
    rw [renMap_get?_eq hπ hnd hpeers3 ha.sortedNext ha.keysNext,
      renMap_get?_eq hπ hnd_b hpeers3_b hb.sortedNext hb.keysNext, h.nextEq]
  · intro q
    show (renMap π a.peers a.matchIndex).get? q =
      (renMap π b.peers b.matchIndex).get? q
    rw [renMap_get?_eq hπ hnd hpeers3 ha.sortedMatch ha.keysMatch,
      renMap_get?_eq hπ hnd_b hpeers3_b hb.sortedMatch hb.keysMatch, h.matchEq]

theorem peerMap_mapOfPeers_list : ∀ {peers : List Nat} {vals : List (Option Nat)},
    peers.Nodup → vals.length = peers.length →
    peers.map ((mapOfPeers peers vals).get? ·) = vals := by
  intro peers
  induction peers with
  | nil =>
    intro vals _ hlen
    have : vals = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
    subst this
    rfl
  | cons p ps ih =>
    intro vals hnd hlen
    cases vals with
    | nil => simp at hlen
    | cons v vs =>
      have hnd_ps : ps.Nodup := (List.nodup_cons.mp hnd).2
      have hlen_ps : vs.length = ps.length := by simpa using hlen
      simp only [List.map_cons]
      rw [get?_mapOfPeers_of_mem hnd (by simpa using hlen) (List.mem_cons_self)]
      congr 1
      have hcong : ps.map ((mapOfPeers (p :: ps) (v :: vs)).get? ·) =
          ps.map ((mapOfPeers ps vs).get? ·) := by
        apply List.map_congr_left
        intro q hq
        obtain ⟨w, hw⟩ := exists_zip_eq_of_mem hlen_ps hq
        rw [get?_mapOfPeers_of_mem hnd (by simpa using hlen)
          (List.mem_cons_of_mem _ hw),
          get?_mapOfPeers_of_mem hnd_ps hlen_ps hw]
      rw [hcong, ih hnd_ps hlen_ps]

theorem cnodeOf_nodeOfC {Y : CNode} (hnd : Y.peers.Nodup)
    (hlen_next : Y.nextIndex.length = Y.peers.length)
    (hlen_match : Y.matchIndex.length = Y.peers.length) :
    cnodeOf (nodeOfC Y) = Y := by
  cases Y with
  | mk id peers currentTerm votedFor log role commitIndex leader heard votes
      nextIndex matchIndex =>
    simp only [cnodeOf, nodeOfC, peerMap, peerMap_mapOfPeers_list hnd hlen_next,
      peerMap_mapOfPeers_list hnd hlen_match]

theorem cnodeOf_renNode_eq {π : List Nat} (hπ : π ∈ groupLog cfgLog)
    {X : Node} (hWF : NodeWF X) (hnd : X.peers.Nodup)
    (hpeers3 : ∀ x ∈ X.peers, x < 3) :
    cnodeOf (renNode π X) = mapNodeLog π (cnodeOf X) := by
  have hWF_c : NodeWF (nodeOfC (cnodeOf X)) := by
    refine ⟨sorted_mapOfPeers _ _, sorted_mapOfPeers _ _,
      keys_mapOfPeers_subset _ _, keys_mapOfPeers_subset _ _⟩
  have hlen_next_c : (cnodeOf X).nextIndex.length = (cnodeOf X).peers.length := by
    simp [cnodeOf, peerMap]
  have hlen_match_c : (cnodeOf X).matchIndex.length = (cnodeOf X).peers.length := by
    simp [cnodeOf, peerMap]
  have hrel : NodeRel (renNode π X) (nodeOfC (mapNodeLog π (cnodeOf X))) :=
    nodeRel_trans
      (renNode_rel_congr hπ (nodeRel_symm (rel_rebuilt hWF hnd)) hWF hWF_c
        (by show X.peers.Nodup; exact hnd)
        (by show ∀ x ∈ X.peers, x < 3; exact hpeers3))
      (nodeRel_symm (nodeOfC_mapNodeLog_rel_renNode hπ
        (by show (cnodeOf X).peers.Nodup; exact hnd)
        (by show ∀ x ∈ (cnodeOf X).peers, x < 3; exact hpeers3)
        hlen_next_c hlen_match_c))
  rw [cnodeOf_eq_of_rel hrel,
    cnodeOf_nodeOfC (nodup_mergeSort_map_img hπ hnd) (by simp [mapNodeLog])
      (by simp [mapNodeLog])]


theorem mapPacketLog_injective {π : List Nat} (hπ : π ∈ groupLog cfgLog) :
    Function.Injective (mapPacketLog π) := by
  intro a b hab
  obtain ⟨as, ad, am⟩ := a
  obtain ⟨bs, bd, bm⟩ := b
  simp only [mapPacketLog, Packet.mk.injEq] at hab
  obtain ⟨h1, h2, h3⟩ := hab
  have h1' : as = bs := imgLog_injective hπ h1
  have h2' : ad = bd := imgLog_injective hπ h2
  subst h1'
  subst h2'
  subst h3
  rfl

theorem enabledLog_mapStLog {π : List Nat} (hπ : π ∈ groupLog cfgLog)
    {s : St} (hGood : raftLogGood s) (e : Ev) :
    enabledLog cfgLog (mapStLog π s) (mapEvLog π e) = enabledLog cfgLog s e := by
  obtain ⟨hlen, hnodes, -, -, -, -, -, -, -, -, -, -, -⟩ := hGood
  cases e with
  | timeout i =>
    by_cases hi3 : i < 3
    · obtain ⟨nC, hnode⟩ : ∃ nC, s.nodes[i]? = some nC :=
        ⟨s.nodes[i]'(by rw [hlen]; exact hi3), List.getElem?_eq_getElem _⟩
      have hnodeM : (mapStLog π s).nodes[imgLog π i]? =
          some (mapNodeLog π nC) :=
        mapStLog_nodes_getElem? hπ hlen (imgLog_lt3 hπ hi3)
          (by rw [preLog_imgLog hπ hi3]; exact hnode)
      simp only [enabledLog, mapEvLog]
      simp only [hnodeM, hnode]
      simp only [mapStLog, mkSt, mapNodeLog]
      rfl
    · have hnode : s.nodes[i]? = none :=
        List.getElem?_eq_none_iff.mpr (by rw [hlen]; exact Nat.not_lt.mp hi3)
      have himg : imgLog π i = i := by
        have h1 := group_length hπ
        exact imgLog_of_ge (a := i) (by rw [group_length hπ]; exact Nat.not_lt.mp hi3)
      have hnodeM : (mapStLog π s).nodes[imgLog π i]? = none := by
        rw [himg]
        exact List.getElem?_eq_none_iff.mpr (by
          rw [mapStLog_nodes_length, hlen]; exact Nat.not_lt.mp hi3)
      simp only [enabledLog, mapEvLog]
      simp only [hnodeM, hnode]
      simp only [mapStLog, mkSt]
      rfl
  | heartbeat i =>
    by_cases hi3 : i < 3
    · obtain ⟨nC, hnode⟩ : ∃ nC, s.nodes[i]? = some nC :=
        ⟨s.nodes[i]'(by rw [hlen]; exact hi3), List.getElem?_eq_getElem _⟩
      have hnodeM : (mapStLog π s).nodes[imgLog π i]? =
          some (mapNodeLog π nC) :=
        mapStLog_nodes_getElem? hπ hlen (imgLog_lt3 hπ hi3)
          (by rw [preLog_imgLog hπ hi3]; exact hnode)
      simp only [enabledLog, mapEvLog]
      simp only [hnodeM, hnode]
      simp only [mapStLog, mkSt, mapNodeLog]
      rfl
    · have hnode : s.nodes[i]? = none :=
        List.getElem?_eq_none_iff.mpr (by rw [hlen]; exact Nat.not_lt.mp hi3)
      have himg : imgLog π i = i := by
        have h1 := group_length hπ
        exact imgLog_of_ge (a := i) (by rw [group_length hπ]; exact Nat.not_lt.mp hi3)
      have hnodeM : (mapStLog π s).nodes[imgLog π i]? = none := by
        rw [himg]
        exact List.getElem?_eq_none_iff.mpr (by
          rw [mapStLog_nodes_length, hlen]; exact Nat.not_lt.mp hi3)
      simp only [enabledLog, mapEvLog]
      simp only [hnodeM, hnode]
      simp only [mapStLog, mkSt]
      rfl
  | request i cmd =>
    by_cases hi3 : i < 3
    · obtain ⟨nC, hnode⟩ : ∃ nC, s.nodes[i]? = some nC :=
        ⟨s.nodes[i]'(by rw [hlen]; exact hi3), List.getElem?_eq_getElem _⟩
      have hnodeM : (mapStLog π s).nodes[imgLog π i]? =
          some (mapNodeLog π nC) :=
        mapStLog_nodes_getElem? hπ hlen (imgLog_lt3 hπ hi3)
          (by rw [preLog_imgLog hπ hi3]; exact hnode)
      simp only [enabledLog, mapEvLog]
      simp only [hnodeM, hnode]
      simp only [mapStLog, mkSt, mapNodeLog]
      rfl
    · have hnode : s.nodes[i]? = none :=
        List.getElem?_eq_none_iff.mpr (by rw [hlen]; exact Nat.not_lt.mp hi3)
      have himg : imgLog π i = i := by
        have h1 := group_length hπ
        exact imgLog_of_ge (a := i) (by rw [group_length hπ]; exact Nat.not_lt.mp hi3)
      have hnodeM : (mapStLog π s).nodes[imgLog π i]? = none := by
        rw [himg]
        exact List.getElem?_eq_none_iff.mpr (by
          rw [mapStLog_nodes_length, hlen]; exact Nat.not_lt.mp hi3)
      simp only [enabledLog, mapEvLog]
      simp only [hnodeM, hnode]
      simp only [mapStLog, mkSt]
      rfl
  | restart i =>
    by_cases hi3 : i < 3
    · obtain ⟨nC, hnode⟩ : ∃ nC, s.nodes[i]? = some nC :=
        ⟨s.nodes[i]'(by rw [hlen]; exact hi3), List.getElem?_eq_getElem _⟩
      have hnodeM : (mapStLog π s).nodes[imgLog π i]? =
          some (mapNodeLog π nC) :=
        mapStLog_nodes_getElem? hπ hlen (imgLog_lt3 hπ hi3)
          (by rw [preLog_imgLog hπ hi3]; exact hnode)
      simp only [enabledLog, mapEvLog]
      simp only [hnodeM, hnode]
      simp only [mapStLog, mkSt]
      rfl
    · have hnode : s.nodes[i]? = none :=
        List.getElem?_eq_none_iff.mpr (by rw [hlen]; exact Nat.not_lt.mp hi3)
      have himg : imgLog π i = i := by
        have h1 := group_length hπ
        exact imgLog_of_ge (a := i) (by rw [group_length hπ]; exact Nat.not_lt.mp hi3)
      have hnodeM : (mapStLog π s).nodes[imgLog π i]? = none := by
        rw [himg]
        exact List.getElem?_eq_none_iff.mpr (by
          rw [mapStLog_nodes_length, hlen]; exact Nat.not_lt.mp hi3)
      simp only [enabledLog, mapEvLog]
      simp only [hnodeM, hnode]
      simp only [mapStLog, mkSt]
      rfl
  | deliver p =>
    rw [Bool.eq_iff_iff]
    simp only [enabledLog, mapEvLog, List.contains_iff_mem, mem_mapStLog_sent]
    constructor
    · rintro ⟨p0, hp0, hpeq⟩
      have hpp : p = p0 := mapPacketLog_injective hπ hpeq
      subst hpp
      exact hp0
    · intro hp
      exact ⟨p, hp, rfl⟩


theorem lapsesOf_renNode {π : List Nat} (hπ : π ∈ groupLog cfgLog)
    {n m X Y : Node} (hrel_n : NodeRel (renNode π n) m)
    (hrel_X : NodeRel (renNode π X) Y) :
    lapsesOf m Y = lapsesOf n X := by
  have hterm_m : m.currentTerm = n.currentTerm := hrel_n.currentTerm.symm
  have hterm_Y : Y.currentTerm = X.currentTerm := hrel_X.currentTerm.symm
  have hrole_m : m.role = n.role := hrel_n.role.symm
  have hrole_Y : Y.role = X.role := hrel_X.role.symm
  have hvoted_m : m.votedFor = n.votedFor.map (imgLog π) := hrel_n.votedFor.symm
  have hvoted_Y : Y.votedFor = X.votedFor.map (imgLog π) := hrel_X.votedFor.symm
  have hlog_Y : Y.log = X.log := hrel_X.log.symm
  have hcommit_m : m.commitIndex = n.commitIndex := hrel_n.commitIndex.symm
  have hcommit_Y : Y.commitIndex = X.commitIndex := hrel_X.commitIndex.symm
  have hvotes_len : Y.votes.length = X.votes.length := by
    have h1 : Y.votes = X.votes.map (imgLog π) := hrel_X.votes.symm
    rw [h1, List.length_map]
  have hquorum_Y : quorum Y = quorum X := by
    have h1 : Y.peers = (X.peers.map (imgLog π)).mergeSort (· ≤ ·) :=
      hrel_X.peers.symm
    simp [quorum, h1, (List.mergeSort_perm _ _).length_eq]
  have hquorum_eq : quorum m = quorum n := by
    have h1 : m.peers = (n.peers.map (imgLog π)).mergeSort (· ≤ ·) := by
      rw [← hrel_n.peers]
      rfl
    simp [quorum, h1, (List.mergeSort_perm _ _).length_eq]
  by_cases h1 : n.currentTerm ≤ X.currentTerm <;>
  by_cases h2 : (Y.currentTerm == m.currentTerm) = true <;>
  by_cases h3 : (m.role != Role.leader && Y.role == Role.leader &&
    Y.votes.length < quorum Y) = true <;>
  by_cases h4 : (m.role == Role.leader && Y.role == Role.leader &&
    !(m.log.toList.isPrefixOf Y.log.toList)) = true <;>
  by_cases h5 : n.commitIndex ≤ X.commitIndex <;>
  cases hv : n.votedFor with
  | none =>
    simp [lapsesOf, h1, h2, h3, h4, h5, hv, hterm_m, hterm_Y, hrole_m, hrole_Y,
      hvoted_m, hvoted_Y, hlog_Y, hcommit_m, hcommit_Y, hvotes_len, hquorum_eq, hquorum_Y,
      show m.log = n.log from hrel_n.log.symm]
  | some c =>
    by_cases h6 : (Y.votedFor == some (imgLog π c)) = true <;>
    simp [lapsesOf, h1, h2, h3, h4, h5, hv, h6, hterm_m, hterm_Y, hrole_m, hrole_Y,
      hvoted_m, hvoted_Y, hlog_Y, hcommit_m, hcommit_Y, hvotes_len, hquorum_eq, hquorum_Y,
      show m.log = n.log from hrel_n.log.symm,
      show (Y.votedFor == some (imgLog π c)) = (X.votedFor == some c) from by
        rw [hvoted_Y]
        cases hvX : X.votedFor with
        | none => simp
        | some v =>
          simp only [Option.map_some]
          rw [Bool.eq_iff_iff]
          simp only [beq_iff_eq, Option.some.injEq, (imgLog_injective hπ).eq_iff]]
    all_goals congr 1
    all_goals congr 1
    all_goals exact propext ⟨fun ⟨a, ha, himg⟩ => by
      have hac : a = c := imgLog_injective hπ himg
      subst hac
      exact ha, fun h => ⟨c, h, rfl⟩⟩

theorem completenessLapseLog_renNode {π : List Nat} (hπ : π ∈ groupLog cfgLog)
    {s : St} (hGood : raftLogGood s) {n m X Y : Node}
    (hrel_n : NodeRel (renNode π n) m) (hrel_X : NodeRel (renNode π X) Y) :
    completenessLapseLog (mapStLog π s) m Y = completenessLapseLog s n X := by
  have hlen : s.nodes.length = 3 := hGood.1
  have hrole_m : m.role = n.role := hrel_n.role.symm
  have hterm_m : m.currentTerm = n.currentTerm := hrel_n.currentTerm.symm
  have hrole_Y : Y.role = X.role := hrel_X.role.symm
  have hterm_Y : Y.currentTerm = X.currentTerm := hrel_X.currentTerm.symm
  have hlog_Y : Y.log = X.log := hrel_X.log.symm
  have hall_eq : (mapStLog π s).nodes.all
        (fun b => isPrefix (committedC b) Y.log) =
      s.nodes.all (fun b => isPrefix (committedC b) X.log) := by
    rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true, mem_mapStLog_nodes hπ hlen]
    constructor
    · intro hall b hb
      have h1 := hall (mapNodeLog π b) ⟨b, hb, rfl⟩
      rw [hlog_Y] at h1
      exact h1
    · intro hall b hb
      obtain ⟨b0, hb0, hb_eq⟩ := hb
      have h1 := hall b0 hb0
      rw [hb_eq, hlog_Y]
      exact h1
  by_cases hcond : (Y.role == Role.leader &&
      (m.role != Role.leader || m.currentTerm != Y.currentTerm) &&
      !((mapStLog π s).nodes.all fun b => isPrefix (committedC b) Y.log)) = true
  · have hcond' : (X.role == Role.leader &&
        (n.role != Role.leader || n.currentTerm != X.currentTerm) &&
        !(s.nodes.all fun b => isPrefix (committedC b) X.log)) = true := by
      simp only [hrole_Y, hrole_m, hterm_m, hterm_Y, hall_eq] at hcond
      exact hcond
    simp only [completenessLapseLog, hcond, hcond', ↓reduceIte]
  · have hcondf : (Y.role == Role.leader &&
        (m.role != Role.leader || m.currentTerm != Y.currentTerm) &&
        !((mapStLog π s).nodes.all fun b => isPrefix (committedC b) Y.log)) = false :=
      bool_eq_false_of_not hcond
    have hcond'f : (X.role == Role.leader &&
        (n.role != Role.leader || n.currentTerm != X.currentTerm) &&
        !(s.nodes.all fun b => isPrefix (committedC b) X.log)) = false := by
      simp only [hrole_Y, hrole_m, hterm_m, hterm_Y, hall_eq] at hcondf
      exact hcondf
    simp only [completenessLapseLog, hcondf, hcond'f, Bool.false_eq_true,
      ↓reduceIte]

theorem grantLapseLog_renNode {π : List Nat} (hπ : π ∈ groupLog cfgLog)
    {n m : Node} (hrel_n : NodeRel (renNode π n) m)
    {outX outY : List Packet}
    (hpackets : ∀ q, q ∈ outY ↔ ∃ p ∈ outX, q = mapPacketLog π p)
    (p : Packet) :
    grantLapseLog m outY (Ev.deliver (mapPacketLog π p)) =
      grantLapseLog n outX (Ev.deliver p) := by
  have hterm_m : m.currentTerm = n.currentTerm := hrel_n.currentTerm.symm
  have hlog_m : m.log = n.log := hrel_n.log.symm
  cases hmsg : p.msg with
  | requestVote t li lt =>
    have hany : (outY.any fun q => match q.msg with
          | .vote _ true =>
            !(m.currentTerm ≤ t &&
              (m.lastTerm < lt || (m.lastTerm == lt && m.lastIndex ≤ li)))
          | _ => false) =
        (outX.any fun q => match q.msg with
          | .vote _ true =>
            !(n.currentTerm ≤ t &&
              (n.lastTerm < lt || (n.lastTerm == lt && n.lastIndex ≤ li)))
          | _ => false) := by
      rw [Bool.eq_iff_iff]
      simp only [List.any_eq_true]
      constructor
      · rintro ⟨q, hqY, hqpred⟩
        obtain ⟨p0, hp0, rfl⟩ := (hpackets q).mp hqY
        refine ⟨p0, hp0, ?_⟩
        simp only [mapPacketLog] at hqpred
        cases hqmsg : p0.msg with
        | vote tv gv =>
          cases gv with
          | false => simp [hqmsg] at hqpred
          | true =>
            simp only [hqmsg] at hqpred ⊢
            simp only [hterm_m, hlog_m, Node.lastTerm, Node.lastIndex] at hqpred ⊢
            exact hqpred
        | requestVote t2 li2 lt2 => simp [hqmsg] at hqpred
        | appendEntries t2 pi2 pt2 es2 c2 => simp [hqmsg] at hqpred
        | appendReply t2 s2 i2 => simp [hqmsg] at hqpred
      · rintro ⟨p0, hp0, hppred⟩
        refine ⟨mapPacketLog π p0, (hpackets _).mpr ⟨p0, hp0, rfl⟩, ?_⟩
        simp only [mapPacketLog]
        cases hqmsg : p0.msg with
        | vote tv gv =>
          cases gv with
          | false => simp [hqmsg] at hppred
          | true =>
            simp only [hqmsg] at hppred ⊢
            simp only [hterm_m, hlog_m, Node.lastTerm, Node.lastIndex] at hppred ⊢
            exact hppred
        | requestVote t2 li2 lt2 => simp [hqmsg] at hppred
        | appendEntries t2 pi2 pt2 es2 c2 => simp [hqmsg] at hppred
        | appendReply t2 s2 i2 => simp [hqmsg] at hppred
    simp only [grantLapseLog, mapPacketLog, hmsg]
    congr 1
    exact congrArg (· = true) hany
  | vote t g => simp [grantLapseLog, mapPacketLog, hmsg]
  | appendEntries t pi pt es c => simp [grantLapseLog, mapPacketLog, hmsg]
  | appendReply t s i => simp [grantLapseLog, mapPacketLog, hmsg]


theorem stepLog_mapStLog_comm_timeout {π : List Nat} (hπ : π ∈ groupLog cfgLog)
    {s : St} (hGood : raftLogGood s) {j : Nat} (hj : j < 3)
    (hen : enabledLog cfgLog s (Ev.timeout j) = true) :
    stepLog cfgLog Examples.Raft.step (mapStLog π s) (Ev.timeout (imgLog π j)) =
      (stepLog cfgLog Examples.Raft.step s (Ev.timeout j)).map (mapStLog π) := by
  have hGood0 := hGood
  obtain ⟨hlen, hnodes, -, -, hsent_canon, -, helec_canon, -, -, -, -, -, -⟩ := hGood
  obtain ⟨nC, hnode⟩ : ∃ nC, s.nodes[j]? = some nC :=
    ⟨s.nodes[j]'(by rw [hlen]; exact hj), List.getElem?_eq_getElem _⟩
  obtain ⟨hid, hpeers, hlen_next, hlen_match⟩ := hnodes j nC hnode
  have hnodeM : (mapStLog π s).nodes[imgLog π j]? = some (mapNodeLog π nC) :=
    mapStLog_nodes_getElem? hπ hlen (imgLog_lt3 hπ hj)
      (by rw [preLog_imgLog hπ hj]; exact hnode)
  have hnd_nC : nC.peers.Nodup := by
    rw [hpeers]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> decide
  have hpeers3_nC : ∀ x ∈ nC.peers, x < 3 := by
    rw [hpeers]
    intro x hx
    exact List.mem_range.mp (List.mem_filter.mp hx).1
  have hWF_n : NodeWF (nodeOfC nC) :=
    ⟨sorted_mapOfPeers _ _, sorted_mapOfPeers _ _,
     keys_mapOfPeers_subset _ _, keys_mapOfPeers_subset _ _⟩
  have hWF_ren : NodeWF (renNode π (nodeOfC nC)) := renNode_NodeWF hWF_n
  have hWF_mapped : NodeWF (nodeOfC (mapNodeLog π nC)) :=
    ⟨sorted_mapOfPeers _ _, sorted_mapOfPeers _ _,
     keys_mapOfPeers_subset _ _, keys_mapOfPeers_subset _ _⟩
  have hid3 : (nodeOfC nC).id < 3 := by
    show nC.id < 3
    rw [hid]; exact hj
  have hpeers_nodeOfC : (nodeOfC nC).peers =
      (List.range 3).filter (· != (nodeOfC nC).id) := by
    show nC.peers = (List.range 3).filter (· != nC.id)
    rw [hpeers, hid]
  have hrel_n : NodeRel (renNode π (nodeOfC nC)) (nodeOfC (mapNodeLog π nC)) :=
    nodeRel_symm (nodeOfC_mapNodeLog_rel_renNode hπ hnd_nC hpeers3_nC
      hlen_next hlen_match)
  have hstep_rel := step_rel hrel_n hWF_ren hWF_mapped Event.electionTimeout
  have hren_step := renNode_step hπ (n := nodeOfC nC) hWF_n hnd_nC hpeers3_nC
    Event.electionTimeout (fun p hp => by cases hp)
  have hrel_result : NodeRel
      (renNode π (Examples.Raft.step (nodeOfC nC) Event.electionTimeout).1)
      (Examples.Raft.step (nodeOfC (mapNodeLog π nC)) Event.electionTimeout).1 :=
    nodeRel_trans hren_step.1 hstep_rel.1
  have hpres := step_preserves (n := nodeOfC nC) hWF_n hid3 hpeers_nodeOfC
    (e := Event.electionTimeout) (fun p hp => by cases hp)
  have hWF_step : NodeWF (Examples.Raft.step (nodeOfC nC) Event.electionTimeout).1 :=
    hpres.1
  have hnd_step : (Examples.Raft.step (nodeOfC nC) Event.electionTimeout).1.peers.Nodup := by
    rw [hpres.2.2.1]
    exact hnd_nC
  have hpeers3_step : ∀ x ∈ (Examples.Raft.step (nodeOfC nC)
      Event.electionTimeout).1.peers, x < 3 := by
    rw [hpres.2.2.1]
    exact hpeers3_nC
  have hcnode_eq : cnodeOf (Examples.Raft.step (nodeOfC (mapNodeLog π nC))
        Event.electionTimeout).1 =
      mapNodeLog π (cnodeOf (Examples.Raft.step (nodeOfC nC)
        Event.electionTimeout).1) :=
    (cnodeOf_eq_of_rel (nodeRel_symm hrel_result)).trans
      (cnodeOf_renNode_eq hπ hWF_step hnd_step hpeers3_step)
  have hpackets : ∀ q,
      q ∈ (Examples.Raft.step (nodeOfC (mapNodeLog π nC)) Event.electionTimeout).2 ↔
      ∃ p ∈ (Examples.Raft.step (nodeOfC nC) Event.electionTimeout).2,
        q = mapPacketLog π p := by
    intro q
    rw [← hstep_rel.2]
    exact hren_step.2 q
  have henM : enabledLog cfgLog (mapStLog π s) (Ev.timeout (imgLog π j)) = true := by
    have h := enabledLog_mapStLog hπ hGood0 (Ev.timeout j)
    simp only [mapEvLog] at h
    rw [h]
    exact hen
  simp only [stepLog, henM, hen,
    show targetLog (Ev.timeout (imgLog π j)) = some (imgLog π j) from rfl,
    show targetLog (Ev.timeout j) = some j from rfl,
    hnodeM, hnode, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Option.getD_some]
  congr 1
  congr 1
  · apply List.ext_getElem?
    intro k
    by_cases hk : k < 3
    · by_cases hkj : k = imgLog π j
      · subst hkj
        simp only [List.getElem?_set, eq_self_iff_true, ↓reduceIte]
        rw [if_pos (by rw [mapStLog_nodes_length, hlen]; exact imgLog_lt3 hπ hj)]
        simp only [List.getElem?_map, List.getElem?_range, mkSt, List.length_set,
          hlen, imgLog_lt3 hπ hj, hj, ↓reduceIte, Option.map_some, Option.getD_some,
          preLog_imgLog hπ hj, List.getD_eq_getElem?_getD, List.getElem?_set,
          eq_self_iff_true, hnode]
        rw [hcnode_eq]
      · have hpre_ne : preLog π k ≠ j := by
          intro hh
          apply hkj
          have himg : imgLog π (preLog π k) = imgLog π j := by rw [hh]
          rwa [imgLog_preLog hπ hk] at himg
        obtain ⟨nCk, hnodek⟩ : ∃ nC, s.nodes[preLog π k]? = some nC :=
          ⟨s.nodes[preLog π k]'(by rw [hlen]; exact preLog_lt3 hπ hk),
            List.getElem?_eq_getElem _⟩
        have hnodeMk : (mapStLog π s).nodes[k]? = some (mapNodeLog π nCk) :=
          mapStLog_nodes_getElem? hπ hlen hk hnodek
        simp only [List.getElem?_set, show ¬(imgLog π j = k) from fun h => hkj h.symm,
          ↓reduceIte, hnodeMk]
        simp only [List.getElem?_map, List.getElem?_range, mkSt, List.length_set,
          hlen, hk, ↓reduceIte, Option.map_some, Option.getD_some,
          List.getD_eq_getElem?_getD, List.getElem?_set,
          show ¬(j = preLog π k) from fun h => hpre_ne h.symm, hnodek]
    · rw [List.getElem?_eq_none_iff.mpr (by simp only [mkSt, List.length_set, mapStLog_nodes_length, hlen]; exact Nat.not_lt.mp hk),
        List.getElem?_eq_none_iff.mpr (by simp only [mkSt, List.length_set, mapStLog_nodes_length, hlen]; exact Nat.not_lt.mp hk)]
  · have hsent_eq : insertPacketsLog (mapStLog π s).sent
        (Examples.Raft.step (nodeOfC (mapNodeLog π nC)) Event.electionTimeout).2 =
        sortPacketsLog ((insertPacketsLog s.sent
          (Examples.Raft.step (nodeOfC nC) Event.electionTimeout).2).map
            (mapPacketLog π)) := by
      have e1 : (mapStLog π s).sent =
          sortPacketsLog (s.sent.map (mapPacketLog π)) := rfl
      rw [e1, insertPacketsLog_eq_sort _ _ (nodup_sortPacketsLog _)
        (pairwise_sortPacketsLog _)]
      apply sortPacketsLog_eq_of_mem_iff
      intro x
      simp only [mem_sortPacketsLog, List.mem_append, List.mem_map,
        mem_insertPacketsLog]
      constructor
      · rintro (⟨p, hp, rfl⟩ | hx)
        · exact ⟨p, Or.inl hp, rfl⟩
        · obtain ⟨p0, hp0, rfl⟩ := (hpackets _).mp hx
          exact ⟨p0, Or.inr hp0, rfl⟩
      · rintro ⟨p, (hp | hp), rfl⟩
        · exact Or.inl ⟨p, hp, rfl⟩
        · exact Or.inr ((hpackets (mapPacketLog π p)).mpr ⟨p, hp, rfl⟩)
    exact hsent_eq
  · have hcond_eq : ((Examples.Raft.step (nodeOfC (mapNodeLog π nC))
          Event.electionTimeout).1.role == Role.leader &&
        ((nodeOfC (mapNodeLog π nC)).role != Role.leader ||
          (nodeOfC (mapNodeLog π nC)).currentTerm !=
            (Examples.Raft.step (nodeOfC (mapNodeLog π nC))
              Event.electionTimeout).1.currentTerm)) =
        ((Examples.Raft.step (nodeOfC nC) Event.electionTimeout).1.role ==
            Role.leader &&
          ((nodeOfC nC).role != Role.leader ||
            (nodeOfC nC).currentTerm !=
              (Examples.Raft.step (nodeOfC nC) Event.electionTimeout).1.currentTerm)) := by
      have hrole_Y : (Examples.Raft.step (nodeOfC (mapNodeLog π nC))
          Event.electionTimeout).1.role =
          (Examples.Raft.step (nodeOfC nC) Event.electionTimeout).1.role :=
        hrel_result.role.symm
      have hterm_Y : (Examples.Raft.step (nodeOfC (mapNodeLog π nC))
          Event.electionTimeout).1.currentTerm =
          (Examples.Raft.step (nodeOfC nC) Event.electionTimeout).1.currentTerm :=
        hrel_result.currentTerm.symm
      have hrole_m : (nodeOfC (mapNodeLog π nC)).role = (nodeOfC nC).role := rfl
      have hterm_m : (nodeOfC (mapNodeLog π nC)).currentTerm =
          (nodeOfC nC).currentTerm := rfl
      simp only [hrole_Y, hterm_Y, hrole_m, hterm_m]
    by_cases hcondX : ((Examples.Raft.step (nodeOfC nC) Event.electionTimeout).1.role ==
          Role.leader &&
        ((nodeOfC nC).role != Role.leader ||
          (nodeOfC nC).currentTerm !=
            (Examples.Raft.step (nodeOfC nC) Event.electionTimeout).1.currentTerm)) = true
    · have hcondY : ((Examples.Raft.step (nodeOfC (mapNodeLog π nC))
            Event.electionTimeout).1.role == Role.leader &&
          ((nodeOfC (mapNodeLog π nC)).role != Role.leader ||
            (nodeOfC (mapNodeLog π nC)).currentTerm !=
              (Examples.Raft.step (nodeOfC (mapNodeLog π nC))
                Event.electionTimeout).1.currentTerm)) = true := by
        rw [hcond_eq]; exact hcondX
      simp only [mapStLog, mkSt, hcondY, hcondX, ↓reduceIte]
      apply canonElections_eq_of_mem_iff
      intro x
      have hterm_eq : (Examples.Raft.step (nodeOfC (mapNodeLog π nC))
          Event.electionTimeout).1.currentTerm =
          (Examples.Raft.step (nodeOfC nC) Event.electionTimeout).1.currentTerm :=
        hrel_result.currentTerm.symm
      simp only [canonElections_mem, List.mem_cons, hterm_eq]
      constructor
      · rintro (rfl | hx)
        · exact List.mem_map.mpr ⟨((Examples.Raft.step (nodeOfC nC)
            Event.electionTimeout).1.currentTerm, j),
            canonElections_mem.mpr List.mem_cons_self, rfl⟩
        · obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp hx
          exact List.mem_map.mpr ⟨e0, canonElections_mem.mpr (List.mem_cons_of_mem _ he0), rfl⟩
      · intro hx
        obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp hx
        rw [canonElections_mem] at he0
        rcases List.mem_cons.mp he0 with rfl | he0
        · exact Or.inl rfl
        · exact Or.inr (List.mem_map.mpr ⟨e0, he0, rfl⟩)
    · have hcondXf : ((Examples.Raft.step (nodeOfC nC) Event.electionTimeout).1.role ==
            Role.leader &&
          ((nodeOfC nC).role != Role.leader ||
            (nodeOfC nC).currentTerm !=
              (Examples.Raft.step (nodeOfC nC) Event.electionTimeout).1.currentTerm)) = false :=
        bool_eq_false_of_not hcondX
      have hcondYf : ((Examples.Raft.step (nodeOfC (mapNodeLog π nC))
            Event.electionTimeout).1.role == Role.leader &&
          ((nodeOfC (mapNodeLog π nC)).role != Role.leader ||
            (nodeOfC (mapNodeLog π nC)).currentTerm !=
              (Examples.Raft.step (nodeOfC (mapNodeLog π nC))
                Event.electionTimeout).1.currentTerm)) = false := by
        rw [hcond_eq]; exact hcondXf
      simp only [mapStLog, mkSt, hcondYf, hcondXf, Bool.false_eq_true, ↓reduceIte]
  · have hlapsesOf_eq : lapsesOf (nodeOfC (mapNodeLog π nC))
        (Examples.Raft.step (nodeOfC (mapNodeLog π nC)) Event.electionTimeout).1 =
      lapsesOf (nodeOfC nC) (Examples.Raft.step (nodeOfC nC) Event.electionTimeout).1 :=
    lapsesOf_renNode hπ hrel_n hrel_result
    have hcompleteness_eq : completenessLapseLog (mapStLog π s) (nodeOfC (mapNodeLog π nC))
        (Examples.Raft.step (nodeOfC (mapNodeLog π nC)) Event.electionTimeout).1 =
      completenessLapseLog s (nodeOfC nC)
        (Examples.Raft.step (nodeOfC nC) Event.electionTimeout).1 :=
    completenessLapseLog_renNode hπ hGood0 hrel_n hrel_result
    simp only [grantLapseLog, hlapsesOf_eq, hcompleteness_eq] <;> rfl

theorem stepLog_mapStLog_comm_request {π : List Nat} (hπ : π ∈ groupLog cfgLog)
    {s : St} (hGood : raftLogGood s) {j : Nat} (hj : j < 3) (cmd : String)
    (hen : enabledLog cfgLog s (Ev.request j cmd) = true) :
    stepLog cfgLog Examples.Raft.step (mapStLog π s) (Ev.request (imgLog π j) cmd) =
      (stepLog cfgLog Examples.Raft.step s (Ev.request j cmd)).map (mapStLog π) := by
  have hGood0 := hGood
  obtain ⟨hlen, hnodes, -, -, hsent_canon, -, helec_canon, -, -, -, -, -, -⟩ := hGood
  obtain ⟨nC, hnode⟩ : ∃ nC, s.nodes[j]? = some nC :=
    ⟨s.nodes[j]'(by rw [hlen]; exact hj), List.getElem?_eq_getElem _⟩
  obtain ⟨hid, hpeers, hlen_next, hlen_match⟩ := hnodes j nC hnode
  have hnodeM : (mapStLog π s).nodes[imgLog π j]? = some (mapNodeLog π nC) :=
    mapStLog_nodes_getElem? hπ hlen (imgLog_lt3 hπ hj)
      (by rw [preLog_imgLog hπ hj]; exact hnode)
  have hnd_nC : nC.peers.Nodup := by
    rw [hpeers]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> decide
  have hpeers3_nC : ∀ x ∈ nC.peers, x < 3 := by
    rw [hpeers]
    intro x hx
    exact List.mem_range.mp (List.mem_filter.mp hx).1
  have hWF_n : NodeWF (nodeOfC nC) :=
    ⟨sorted_mapOfPeers _ _, sorted_mapOfPeers _ _,
     keys_mapOfPeers_subset _ _, keys_mapOfPeers_subset _ _⟩
  have hWF_ren : NodeWF (renNode π (nodeOfC nC)) := renNode_NodeWF hWF_n
  have hWF_mapped : NodeWF (nodeOfC (mapNodeLog π nC)) :=
    ⟨sorted_mapOfPeers _ _, sorted_mapOfPeers _ _,
     keys_mapOfPeers_subset _ _, keys_mapOfPeers_subset _ _⟩
  have hid3 : (nodeOfC nC).id < 3 := by
    show nC.id < 3
    rw [hid]; exact hj
  have hpeers_nodeOfC : (nodeOfC nC).peers =
      (List.range 3).filter (· != (nodeOfC nC).id) := by
    show nC.peers = (List.range 3).filter (· != nC.id)
    rw [hpeers, hid]
  have hrel_n : NodeRel (renNode π (nodeOfC nC)) (nodeOfC (mapNodeLog π nC)) :=
    nodeRel_symm (nodeOfC_mapNodeLog_rel_renNode hπ hnd_nC hpeers3_nC
      hlen_next hlen_match)
  have hstep_rel := step_rel hrel_n hWF_ren hWF_mapped (Event.clientRequest cmd)
  have hren_step := renNode_step hπ (n := nodeOfC nC) hWF_n hnd_nC hpeers3_nC
    (Event.clientRequest cmd) (fun p hp => by cases hp)
  have hrel_result : NodeRel
      (renNode π (Examples.Raft.step (nodeOfC nC) (Event.clientRequest cmd)).1)
      (Examples.Raft.step (nodeOfC (mapNodeLog π nC)) (Event.clientRequest cmd)).1 :=
    nodeRel_trans hren_step.1 hstep_rel.1
  have hpres := step_preserves (n := nodeOfC nC) hWF_n hid3 hpeers_nodeOfC
    (e := (Event.clientRequest cmd)) (fun p hp => by cases hp)
  have hWF_step : NodeWF (Examples.Raft.step (nodeOfC nC) (Event.clientRequest cmd)).1 :=
    hpres.1
  have hnd_step : (Examples.Raft.step (nodeOfC nC) (Event.clientRequest cmd)).1.peers.Nodup := by
    rw [hpres.2.2.1]
    exact hnd_nC
  have hpeers3_step : ∀ x ∈ (Examples.Raft.step (nodeOfC nC)
      (Event.clientRequest cmd)).1.peers, x < 3 := by
    rw [hpres.2.2.1]
    exact hpeers3_nC
  have hcnode_eq : cnodeOf (Examples.Raft.step (nodeOfC (mapNodeLog π nC))
        (Event.clientRequest cmd)).1 =
      mapNodeLog π (cnodeOf (Examples.Raft.step (nodeOfC nC)
        (Event.clientRequest cmd)).1) :=
    (cnodeOf_eq_of_rel (nodeRel_symm hrel_result)).trans
      (cnodeOf_renNode_eq hπ hWF_step hnd_step hpeers3_step)
  have hpackets : ∀ q,
      q ∈ (Examples.Raft.step (nodeOfC (mapNodeLog π nC)) (Event.clientRequest cmd)).2 ↔
      ∃ p ∈ (Examples.Raft.step (nodeOfC nC) (Event.clientRequest cmd)).2,
        q = mapPacketLog π p := by
    intro q
    rw [← hstep_rel.2]
    exact hren_step.2 q
  have henM : enabledLog cfgLog (mapStLog π s) (Ev.request (imgLog π j) cmd) = true := by
    have h := enabledLog_mapStLog hπ hGood0 (Ev.request j cmd)
    simp only [mapEvLog] at h
    rw [h]
    exact hen
  simp only [stepLog, henM, hen,
    show targetLog (Ev.request (imgLog π j) cmd) = some (imgLog π j) from rfl,
    show targetLog (Ev.request j cmd) = some j from rfl,
    hnodeM, hnode, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Option.getD_some]
  congr 1
  congr 1
  · apply List.ext_getElem?
    intro k
    by_cases hk : k < 3
    · by_cases hkj : k = imgLog π j
      · subst hkj
        simp only [List.getElem?_set, eq_self_iff_true, ↓reduceIte]
        rw [if_pos (by rw [mapStLog_nodes_length, hlen]; exact imgLog_lt3 hπ hj)]
        simp only [List.getElem?_map, List.getElem?_range, mkSt, List.length_set,
          hlen, imgLog_lt3 hπ hj, hj, ↓reduceIte, Option.map_some, Option.getD_some,
          preLog_imgLog hπ hj, List.getD_eq_getElem?_getD, List.getElem?_set,
          eq_self_iff_true, hnode]
        rw [hcnode_eq]
      · have hpre_ne : preLog π k ≠ j := by
          intro hh
          apply hkj
          have himg : imgLog π (preLog π k) = imgLog π j := by rw [hh]
          rwa [imgLog_preLog hπ hk] at himg
        obtain ⟨nCk, hnodek⟩ : ∃ nC, s.nodes[preLog π k]? = some nC :=
          ⟨s.nodes[preLog π k]'(by rw [hlen]; exact preLog_lt3 hπ hk),
            List.getElem?_eq_getElem _⟩
        have hnodeMk : (mapStLog π s).nodes[k]? = some (mapNodeLog π nCk) :=
          mapStLog_nodes_getElem? hπ hlen hk hnodek
        simp only [List.getElem?_set, show ¬(imgLog π j = k) from fun h => hkj h.symm,
          ↓reduceIte, hnodeMk]
        simp only [List.getElem?_map, List.getElem?_range, mkSt, List.length_set,
          hlen, hk, ↓reduceIte, Option.map_some, Option.getD_some,
          List.getD_eq_getElem?_getD, List.getElem?_set,
          show ¬(j = preLog π k) from fun h => hpre_ne h.symm, hnodek]
    · rw [List.getElem?_eq_none_iff.mpr (by simp only [mkSt, List.length_set, mapStLog_nodes_length, hlen]; exact Nat.not_lt.mp hk),
        List.getElem?_eq_none_iff.mpr (by simp only [mkSt, List.length_set, mapStLog_nodes_length, hlen]; exact Nat.not_lt.mp hk)]
  · have hsent_eq : insertPacketsLog (mapStLog π s).sent
        (Examples.Raft.step (nodeOfC (mapNodeLog π nC)) (Event.clientRequest cmd)).2 =
        sortPacketsLog ((insertPacketsLog s.sent
          (Examples.Raft.step (nodeOfC nC) (Event.clientRequest cmd)).2).map
            (mapPacketLog π)) := by
      have e1 : (mapStLog π s).sent =
          sortPacketsLog (s.sent.map (mapPacketLog π)) := rfl
      rw [e1, insertPacketsLog_eq_sort _ _ (nodup_sortPacketsLog _)
        (pairwise_sortPacketsLog _)]
      apply sortPacketsLog_eq_of_mem_iff
      intro x
      simp only [mem_sortPacketsLog, List.mem_append, List.mem_map,
        mem_insertPacketsLog]
      constructor
      · rintro (⟨p, hp, rfl⟩ | hx)
        · exact ⟨p, Or.inl hp, rfl⟩
        · obtain ⟨p0, hp0, rfl⟩ := (hpackets _).mp hx
          exact ⟨p0, Or.inr hp0, rfl⟩
      · rintro ⟨p, (hp | hp), rfl⟩
        · exact Or.inl ⟨p, hp, rfl⟩
        · exact Or.inr ((hpackets (mapPacketLog π p)).mpr ⟨p, hp, rfl⟩)
    exact hsent_eq
  · have hcond_eq : ((Examples.Raft.step (nodeOfC (mapNodeLog π nC))
          (Event.clientRequest cmd)).1.role == Role.leader &&
        ((nodeOfC (mapNodeLog π nC)).role != Role.leader ||
          (nodeOfC (mapNodeLog π nC)).currentTerm !=
            (Examples.Raft.step (nodeOfC (mapNodeLog π nC))
              (Event.clientRequest cmd)).1.currentTerm)) =
        ((Examples.Raft.step (nodeOfC nC) (Event.clientRequest cmd)).1.role ==
            Role.leader &&
          ((nodeOfC nC).role != Role.leader ||
            (nodeOfC nC).currentTerm !=
              (Examples.Raft.step (nodeOfC nC) (Event.clientRequest cmd)).1.currentTerm)) := by
      have hrole_Y : (Examples.Raft.step (nodeOfC (mapNodeLog π nC))
          (Event.clientRequest cmd)).1.role =
          (Examples.Raft.step (nodeOfC nC) (Event.clientRequest cmd)).1.role :=
        hrel_result.role.symm
      have hterm_Y : (Examples.Raft.step (nodeOfC (mapNodeLog π nC))
          (Event.clientRequest cmd)).1.currentTerm =
          (Examples.Raft.step (nodeOfC nC) (Event.clientRequest cmd)).1.currentTerm :=
        hrel_result.currentTerm.symm
      have hrole_m : (nodeOfC (mapNodeLog π nC)).role = (nodeOfC nC).role := rfl
      have hterm_m : (nodeOfC (mapNodeLog π nC)).currentTerm =
          (nodeOfC nC).currentTerm := rfl
      simp only [hrole_Y, hterm_Y, hrole_m, hterm_m]
    by_cases hcondX : ((Examples.Raft.step (nodeOfC nC) (Event.clientRequest cmd)).1.role ==
          Role.leader &&
        ((nodeOfC nC).role != Role.leader ||
          (nodeOfC nC).currentTerm !=
            (Examples.Raft.step (nodeOfC nC) (Event.clientRequest cmd)).1.currentTerm)) = true
    · have hcondY : ((Examples.Raft.step (nodeOfC (mapNodeLog π nC))
            (Event.clientRequest cmd)).1.role == Role.leader &&
          ((nodeOfC (mapNodeLog π nC)).role != Role.leader ||
            (nodeOfC (mapNodeLog π nC)).currentTerm !=
              (Examples.Raft.step (nodeOfC (mapNodeLog π nC))
                (Event.clientRequest cmd)).1.currentTerm)) = true := by
        rw [hcond_eq]; exact hcondX
      simp only [mapStLog, mkSt, hcondY, hcondX, ↓reduceIte]
      apply canonElections_eq_of_mem_iff
      intro x
      have hterm_eq : (Examples.Raft.step (nodeOfC (mapNodeLog π nC))
          (Event.clientRequest cmd)).1.currentTerm =
          (Examples.Raft.step (nodeOfC nC) (Event.clientRequest cmd)).1.currentTerm :=
        hrel_result.currentTerm.symm
      simp only [canonElections_mem, List.mem_cons, hterm_eq]
      constructor
      · rintro (rfl | hx)
        · exact List.mem_map.mpr ⟨((Examples.Raft.step (nodeOfC nC)
            (Event.clientRequest cmd)).1.currentTerm, j),
            canonElections_mem.mpr List.mem_cons_self, rfl⟩
        · obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp hx
          exact List.mem_map.mpr ⟨e0, canonElections_mem.mpr (List.mem_cons_of_mem _ he0), rfl⟩
      · intro hx
        obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp hx
        rw [canonElections_mem] at he0
        rcases List.mem_cons.mp he0 with rfl | he0
        · exact Or.inl rfl
        · exact Or.inr (List.mem_map.mpr ⟨e0, he0, rfl⟩)
    · have hcondXf : ((Examples.Raft.step (nodeOfC nC) (Event.clientRequest cmd)).1.role ==
            Role.leader &&
          ((nodeOfC nC).role != Role.leader ||
            (nodeOfC nC).currentTerm !=
              (Examples.Raft.step (nodeOfC nC) (Event.clientRequest cmd)).1.currentTerm)) = false :=
        bool_eq_false_of_not hcondX
      have hcondYf : ((Examples.Raft.step (nodeOfC (mapNodeLog π nC))
            (Event.clientRequest cmd)).1.role == Role.leader &&
          ((nodeOfC (mapNodeLog π nC)).role != Role.leader ||
            (nodeOfC (mapNodeLog π nC)).currentTerm !=
              (Examples.Raft.step (nodeOfC (mapNodeLog π nC))
                (Event.clientRequest cmd)).1.currentTerm)) = false := by
        rw [hcond_eq]; exact hcondXf
      simp only [mapStLog, mkSt, hcondYf, hcondXf, Bool.false_eq_true, ↓reduceIte]
  · have hlapsesOf_eq : lapsesOf (nodeOfC (mapNodeLog π nC))
        (Examples.Raft.step (nodeOfC (mapNodeLog π nC)) (Event.clientRequest cmd)).1 =
      lapsesOf (nodeOfC nC) (Examples.Raft.step (nodeOfC nC) (Event.clientRequest cmd)).1 :=
    lapsesOf_renNode hπ hrel_n hrel_result
    have hcompleteness_eq : completenessLapseLog (mapStLog π s) (nodeOfC (mapNodeLog π nC))
        (Examples.Raft.step (nodeOfC (mapNodeLog π nC)) (Event.clientRequest cmd)).1 =
      completenessLapseLog s (nodeOfC nC)
        (Examples.Raft.step (nodeOfC nC) (Event.clientRequest cmd)).1 :=
    completenessLapseLog_renNode hπ hGood0 hrel_n hrel_result
    simp only [grantLapseLog, hlapsesOf_eq, hcompleteness_eq] <;> rfl


theorem stepLog_mapStLog_comm_deliver {π : List Nat} (hπ : π ∈ groupLog cfgLog)
    {s : St} (hGood : raftLogGood s) {j : Nat} (hj : j < 3) (p : Packet) (hjp : j = p.dst) (hp : p ∈ s.sent) :
    stepLog cfgLog Examples.Raft.step (mapStLog π s) (Ev.deliver (mapPacketLog π p)) =
      (stepLog cfgLog Examples.Raft.step s (Ev.deliver p)).map (mapStLog π) := by
  have hGood0 := hGood
  obtain ⟨hlen, hnodes, -, -, hsent_canon, hsent_bounds, helec_canon, -, -, -, -, -, -⟩ := hGood
  obtain ⟨nC, hnode⟩ : ∃ nC, s.nodes[j]? = some nC :=
    ⟨s.nodes[j]'(by rw [hlen]; exact hj), List.getElem?_eq_getElem _⟩
  obtain ⟨hid, hpeers, hlen_next, hlen_match⟩ := hnodes j nC hnode
  have hnodeM : (mapStLog π s).nodes[imgLog π j]? = some (mapNodeLog π nC) :=
    mapStLog_nodes_getElem? hπ hlen (imgLog_lt3 hπ hj)
      (by rw [preLog_imgLog hπ hj]; exact hnode)
  have hnd_nC : nC.peers.Nodup := by
    rw [hpeers]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> decide
  have hpeers3_nC : ∀ x ∈ nC.peers, x < 3 := by
    rw [hpeers]
    intro x hx
    exact List.mem_range.mp (List.mem_filter.mp hx).1
  have hWF_n : NodeWF (nodeOfC nC) :=
    ⟨sorted_mapOfPeers _ _, sorted_mapOfPeers _ _,
     keys_mapOfPeers_subset _ _, keys_mapOfPeers_subset _ _⟩
  have hWF_ren : NodeWF (renNode π (nodeOfC nC)) := renNode_NodeWF hWF_n
  have hWF_mapped : NodeWF (nodeOfC (mapNodeLog π nC)) :=
    ⟨sorted_mapOfPeers _ _, sorted_mapOfPeers _ _,
     keys_mapOfPeers_subset _ _, keys_mapOfPeers_subset _ _⟩
  have hid3 : (nodeOfC nC).id < 3 := by
    show nC.id < 3
    rw [hid]; exact hj
  have hpeers_nodeOfC : (nodeOfC nC).peers =
      (List.range 3).filter (· != (nodeOfC nC).id) := by
    show nC.peers = (List.range 3).filter (· != nC.id)
    rw [hpeers, hid]
  have hrel_n : NodeRel (renNode π (nodeOfC nC)) (nodeOfC (mapNodeLog π nC)) :=
    nodeRel_symm (nodeOfC_mapNodeLog_rel_renNode hπ hnd_nC hpeers3_nC
      hlen_next hlen_match)
  have hstep_rel := step_rel hrel_n hWF_ren hWF_mapped (Event.recv (mapPacketLog π p))
  have hren_step := renNode_step hπ (n := nodeOfC nC) hWF_n hnd_nC hpeers3_nC
    (Event.recv p) (fun q hq => by injection hq with hq'; subst hq'; exact ⟨(hsent_bounds p hp).1, by show p.src ≠ nC.id; rw [hid, hjp]; exact (hsent_bounds p hp).2.2, by show p.src ∈ nC.peers; rw [hpeers]; exact mem_peers_explicit.mpr ⟨(hsent_bounds p hp).1, by rw [hjp]; exact (hsent_bounds p hp).2.2⟩⟩)
  have hrel_result : NodeRel
      (renNode π (Examples.Raft.step (nodeOfC nC) (Event.recv p)).1)
      (Examples.Raft.step (nodeOfC (mapNodeLog π nC)) (Event.recv (mapPacketLog π p))).1 :=
    nodeRel_trans hren_step.1 hstep_rel.1
  have hpres := step_preserves (n := nodeOfC nC) hWF_n hid3 hpeers_nodeOfC
    (e := (Event.recv p)) (fun q hq => by injection hq with hq'; subst hq'; exact ⟨(hsent_bounds p hp).1, by show p.src ≠ nC.id; rw [hid, hjp]; exact (hsent_bounds p hp).2.2, by show p.src ∈ nC.peers; rw [hpeers]; exact mem_peers_explicit.mpr ⟨(hsent_bounds p hp).1, by rw [hjp]; exact (hsent_bounds p hp).2.2⟩⟩)
  have hWF_step : NodeWF (Examples.Raft.step (nodeOfC nC) (Event.recv p)).1 :=
    hpres.1
  have hnd_step : (Examples.Raft.step (nodeOfC nC) (Event.recv p)).1.peers.Nodup := by
    rw [hpres.2.2.1]
    exact hnd_nC
  have hpeers3_step : ∀ x ∈ (Examples.Raft.step (nodeOfC nC)
      (Event.recv p)).1.peers, x < 3 := by
    rw [hpres.2.2.1]
    exact hpeers3_nC
  have hcnode_eq : cnodeOf (Examples.Raft.step (nodeOfC (mapNodeLog π nC)) (Event.recv (mapPacketLog π p))).1 =
      mapNodeLog π (cnodeOf (Examples.Raft.step (nodeOfC nC)
        (Event.recv p)).1) :=
    (cnodeOf_eq_of_rel (nodeRel_symm hrel_result)).trans
      (cnodeOf_renNode_eq hπ hWF_step hnd_step hpeers3_step)
  have hpackets : ∀ q,
      q ∈ (Examples.Raft.step (nodeOfC (mapNodeLog π nC)) (Event.recv (mapPacketLog π p))).2 ↔
      ∃ p0 ∈ (Examples.Raft.step (nodeOfC nC) (Event.recv p)).2,
        q = mapPacketLog π p0 := by
    intro q
    rw [← hstep_rel.2]
    have h2 := hren_step.2 q
    simp only [renEvNode] at h2
    exact h2
  have hen : enabledLog cfgLog s (Ev.deliver p) = true :=
    List.contains_iff_mem.mpr hp
  have henM : enabledLog cfgLog (mapStLog π s) (Ev.deliver (mapPacketLog π p)) = true := by
    have h := enabledLog_mapStLog hπ hGood0 (Ev.deliver p)
    simp only [mapEvLog] at h
    rw [h]
    exact hen
  rw [hjp] at hnodeM hnode
  simp only [stepLog, henM, hen,
    show targetLog (Ev.deliver (mapPacketLog π p)) = some (imgLog π p.dst) from rfl,
    show targetLog (Ev.deliver p) = some p.dst from rfl,
    hnodeM, hnode, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Option.getD_some]
  congr 1
  congr 1
  · apply List.ext_getElem?
    intro k
    by_cases hk : k < 3
    · by_cases hkj : k = imgLog π p.dst
      · subst hkj
        simp only [List.getElem?_set, eq_self_iff_true, ↓reduceIte]
        rw [if_pos (by rw [mapStLog_nodes_length, hlen]; exact imgLog_lt3 hπ (hsent_bounds p hp).2.1)]
        simp only [List.getElem?_map, List.getElem?_range, mkSt, List.length_set,
          hlen, imgLog_lt3 hπ (hsent_bounds p hp).2.1, (hsent_bounds p hp).2.1, hj, ↓reduceIte, Option.map_some, Option.getD_some,
          preLog_imgLog hπ (hsent_bounds p hp).2.1, List.getD_eq_getElem?_getD, List.getElem?_set,
          eq_self_iff_true, hnode]
        rw [hcnode_eq]
      · have hpre_ne : preLog π k ≠ p.dst := by
          intro hh
          apply hkj
          have himg : imgLog π (preLog π k) = imgLog π p.dst := by rw [hh]
          rwa [imgLog_preLog hπ hk] at himg
        obtain ⟨nCk, hnodek⟩ : ∃ nC, s.nodes[preLog π k]? = some nC :=
          ⟨s.nodes[preLog π k]'(by rw [hlen]; exact preLog_lt3 hπ hk),
            List.getElem?_eq_getElem _⟩
        have hnodeMk : (mapStLog π s).nodes[k]? = some (mapNodeLog π nCk) :=
          mapStLog_nodes_getElem? hπ hlen hk hnodek
        simp only [List.getElem?_set, show ¬(imgLog π p.dst = k) from fun h => hkj h.symm,
          ↓reduceIte, hnodeMk]
        simp only [List.getElem?_map, List.getElem?_range, mkSt, List.length_set,
          hlen, hk, hj, ↓reduceIte, Option.map_some, Option.getD_some,
          List.getD_eq_getElem?_getD, List.getElem?_set,
          show ¬(p.dst = preLog π k) from fun h => hpre_ne h.symm, hnodek]
    · rw [List.getElem?_eq_none_iff.mpr (by simp only [mkSt, List.length_set, mapStLog_nodes_length, hlen]; exact Nat.not_lt.mp hk),
        List.getElem?_eq_none_iff.mpr (by simp only [mkSt, List.length_set, mapStLog_nodes_length, hlen]; exact Nat.not_lt.mp hk)]
  · have hsent_eq : insertPacketsLog (mapStLog π s).sent
        (Examples.Raft.step (nodeOfC (mapNodeLog π nC)) (Event.recv (mapPacketLog π p))).2 =
        sortPacketsLog ((insertPacketsLog s.sent
          (Examples.Raft.step (nodeOfC nC) (Event.recv p)).2).map
            (mapPacketLog π)) := by
      have e1 : (mapStLog π s).sent =
          sortPacketsLog (s.sent.map (mapPacketLog π)) := rfl
      rw [e1, insertPacketsLog_eq_sort _ _ (nodup_sortPacketsLog _)
        (pairwise_sortPacketsLog _)]
      apply sortPacketsLog_eq_of_mem_iff
      intro x
      simp only [mem_sortPacketsLog, List.mem_append, List.mem_map,
        mem_insertPacketsLog]
      constructor
      · rintro (⟨p, hp, rfl⟩ | hx)
        · exact ⟨p, Or.inl hp, rfl⟩
        · obtain ⟨p0, hp0, rfl⟩ := (hpackets x).mp hx
          exact ⟨p0, Or.inr hp0, rfl⟩
      · rintro ⟨p0, (hp | hp), rfl⟩
        · exact Or.inl ⟨p0, hp, rfl⟩
        · exact Or.inr ((hpackets (mapPacketLog π p0)).mpr ⟨p0, hp, rfl⟩)
    exact hsent_eq
  · have hcond_eq : ((Examples.Raft.step (nodeOfC (mapNodeLog π nC)) (Event.recv (mapPacketLog π p))).1.role == Role.leader &&
        ((nodeOfC (mapNodeLog π nC)).role != Role.leader ||
          (nodeOfC (mapNodeLog π nC)).currentTerm !=
            (Examples.Raft.step (nodeOfC (mapNodeLog π nC)) (Event.recv (mapPacketLog π p))).1.currentTerm)) =
        ((Examples.Raft.step (nodeOfC nC) (Event.recv p)).1.role ==
            Role.leader &&
          ((nodeOfC nC).role != Role.leader ||
            (nodeOfC nC).currentTerm !=
              (Examples.Raft.step (nodeOfC nC) (Event.recv p)).1.currentTerm)) := by
      have hrole_Y : (Examples.Raft.step (nodeOfC (mapNodeLog π nC)) (Event.recv (mapPacketLog π p))).1.role =
          (Examples.Raft.step (nodeOfC nC) (Event.recv p)).1.role :=
        hrel_result.role.symm
      have hterm_Y : (Examples.Raft.step (nodeOfC (mapNodeLog π nC)) (Event.recv (mapPacketLog π p))).1.currentTerm =
          (Examples.Raft.step (nodeOfC nC) (Event.recv p)).1.currentTerm :=
        hrel_result.currentTerm.symm
      have hrole_m : (nodeOfC (mapNodeLog π nC)).role = (nodeOfC nC).role := rfl
      have hterm_m : (nodeOfC (mapNodeLog π nC)).currentTerm =
          (nodeOfC nC).currentTerm := rfl
      simp only [hrole_Y, hterm_Y, hrole_m, hterm_m]
    by_cases hcondX : ((Examples.Raft.step (nodeOfC nC) (Event.recv p)).1.role ==
          Role.leader &&
        ((nodeOfC nC).role != Role.leader ||
          (nodeOfC nC).currentTerm !=
            (Examples.Raft.step (nodeOfC nC) (Event.recv p)).1.currentTerm)) = true
    · have hcondY : ((Examples.Raft.step (nodeOfC (mapNodeLog π nC)) (Event.recv (mapPacketLog π p))).1.role == Role.leader &&
          ((nodeOfC (mapNodeLog π nC)).role != Role.leader ||
            (nodeOfC (mapNodeLog π nC)).currentTerm !=
              (Examples.Raft.step (nodeOfC (mapNodeLog π nC)) (Event.recv (mapPacketLog π p))).1.currentTerm)) = true := by
        rw [hcond_eq]; exact hcondX
      simp only [mapStLog, mkSt, hcondY, hcondX, ↓reduceIte]
      apply canonElections_eq_of_mem_iff
      intro x
      have hterm_eq : (Examples.Raft.step (nodeOfC (mapNodeLog π nC)) (Event.recv (mapPacketLog π p))).1.currentTerm =
          (Examples.Raft.step (nodeOfC nC) (Event.recv p)).1.currentTerm :=
        hrel_result.currentTerm.symm
      simp only [canonElections_mem, List.mem_cons, hterm_eq]
      constructor
      · rintro (rfl | hx)
        · exact List.mem_map.mpr ⟨((Examples.Raft.step (nodeOfC nC)
            (Event.recv p)).1.currentTerm, p.dst),
            canonElections_mem.mpr (by cases hjp; exact List.mem_cons_self), rfl⟩
        · obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp hx
          exact List.mem_map.mpr ⟨e0, canonElections_mem.mpr (List.mem_cons_of_mem _ he0), rfl⟩
      · intro hx
        obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp hx
        rw [canonElections_mem] at he0
        rcases List.mem_cons.mp he0 with rfl | he0
        · exact Or.inl (by congr 1)
        · exact Or.inr (List.mem_map.mpr ⟨e0, he0, rfl⟩)
    · have hcondXf : ((Examples.Raft.step (nodeOfC nC) (Event.recv p)).1.role ==
            Role.leader &&
          ((nodeOfC nC).role != Role.leader ||
            (nodeOfC nC).currentTerm !=
              (Examples.Raft.step (nodeOfC nC) (Event.recv p)).1.currentTerm)) = false :=
        bool_eq_false_of_not hcondX
      have hcondYf : ((Examples.Raft.step (nodeOfC (mapNodeLog π nC)) (Event.recv (mapPacketLog π p))).1.role == Role.leader &&
          ((nodeOfC (mapNodeLog π nC)).role != Role.leader ||
            (nodeOfC (mapNodeLog π nC)).currentTerm !=
              (Examples.Raft.step (nodeOfC (mapNodeLog π nC)) (Event.recv (mapPacketLog π p))).1.currentTerm)) = false := by
        rw [hcond_eq]; exact hcondXf
      simp only [mapStLog, mkSt, hcondYf, hcondXf, Bool.false_eq_true, ↓reduceIte]
  · have hlapsesOf_eq : lapsesOf (nodeOfC (mapNodeLog π nC))
        (Examples.Raft.step (nodeOfC (mapNodeLog π nC)) (Event.recv (mapPacketLog π p))).1 =
      lapsesOf (nodeOfC nC) (Examples.Raft.step (nodeOfC nC) (Event.recv p)).1 :=
    lapsesOf_renNode hπ hrel_n hrel_result
    have hcompleteness_eq : completenessLapseLog (mapStLog π s) (nodeOfC (mapNodeLog π nC))
        (Examples.Raft.step (nodeOfC (mapNodeLog π nC)) (Event.recv (mapPacketLog π p))).1 =
      completenessLapseLog s (nodeOfC nC)
        (Examples.Raft.step (nodeOfC nC) (Event.recv p)).1 :=
    completenessLapseLog_renNode hπ hGood0 hrel_n hrel_result
    have hgrant_eq : grantLapseLog (nodeOfC (mapNodeLog π nC))
        (Examples.Raft.step (nodeOfC (mapNodeLog π nC)) (Event.recv (mapPacketLog π p))).2
        (Ev.deliver (mapPacketLog π p)) =
      grantLapseLog (nodeOfC nC)
        (Examples.Raft.step (nodeOfC nC) (Event.recv p)).2 (Ev.deliver p) :=
    grantLapseLog_renNode hπ hrel_n hpackets p
    simp only [hgrant_eq, hlapsesOf_eq, hcompleteness_eq] <;> rfl



theorem stepLog_mapStLog_comm {π : List Nat} (hπ : π ∈ groupLog cfgLog)
    {s : St} (hGood : raftLogGood s) {e : Ev} (he : e ∈ inputsLog cfgLog) :
    stepLog cfgLog Examples.Raft.step (mapStLog π s) (mapEvLog π e) =
      (stepLog cfgLog Examples.Raft.step s e).map (mapStLog π) := by
  have hen_eq := enabledLog_mapStLog hπ hGood e
  by_cases hen : enabledLog cfgLog s e = true
  · cases e with
    | timeout j =>
      have hj : j < 3 := by
        refine Classical.byContradiction (fun hj3 => ?_)
        have hnode : s.nodes[j]? = none :=
          List.getElem?_eq_none_iff.mpr (by rw [hGood.1]; exact Nat.not_lt.mp hj3)
        simp [enabledLog, hnode] at hen
      have henM : enabledLog cfgLog (mapStLog π s) (mapEvLog π (Ev.timeout j)) = true := by
        rw [hen_eq]; exact hen
      simp only [mapEvLog] at henM ⊢
      exact stepLog_mapStLog_comm_timeout hπ hGood hj hen
    | heartbeat j =>
      simp [enabledLog, cfgLog_heartbeats] at hen
    | request j cmd =>
      have hj : j < 3 := by
        refine Classical.byContradiction (fun hj3 => ?_)
        have hnode : s.nodes[j]? = none :=
          List.getElem?_eq_none_iff.mpr (by rw [hGood.1]; exact Nat.not_lt.mp hj3)
        simp [enabledLog, hnode] at hen
      have henM : enabledLog cfgLog (mapStLog π s) (mapEvLog π (Ev.request j cmd)) = true := by
        rw [hen_eq]; exact hen
      simp only [mapEvLog] at henM ⊢
      exact stepLog_mapStLog_comm_request hπ hGood hj cmd hen
    | restart j =>
      simp [enabledLog, cfgLog_restarts] at hen
    | deliver p =>
      have hp : p ∈ s.sent := by
        have h := hen
        simp only [enabledLog, List.contains_iff_mem] at h
        exact h
      have hpdst3 : p.dst < 3 := (hGood.2.2.2.2.2.1 p hp).2.1
      have henM : enabledLog cfgLog (mapStLog π s) (mapEvLog π (Ev.deliver p)) = true := by
        rw [hen_eq]; exact hen
      simp only [mapEvLog] at henM ⊢
      exact stepLog_mapStLog_comm_deliver hπ hGood hpdst3 p rfl hp
  · have henF : enabledLog cfgLog s e = false := bool_eq_false_of_not hen
    have henMF : enabledLog cfgLog (mapStLog π s) (mapEvLog π e) = false := by
      rw [hen_eq]; exact henF
    simp [stepLog, henF, henMF]


/-! ## Invariants are unchanged by renaming -/

theorem electionSafe_mapStLog {π : List Nat} (hπ : π ∈ groupLog cfgLog) (s : St) :
    electionSafe (mapStLog π s) = electionSafe s := by
  rw [Bool.eq_iff_iff]
  simp only [electionSafe, List.all_eq_true, decide_eq_true_eq, beq_iff_eq,
    Bool.or_eq_true]
  constructor
  · intro hall x hx y hy
    obtain ⟨t, l⟩ := x
    obtain ⟨t', l'⟩ := y
    have hxM : (t, imgLog π l) ∈ (mapStLog π s).elections :=
      (mem_mapStLog_elections).mpr ⟨(t, l), hx, rfl⟩
    have hyM : (t', imgLog π l') ∈ (mapStLog π s).elections :=
      (mem_mapStLog_elections).mpr ⟨(t', l'), hy, rfl⟩
    have h := hall (t, imgLog π l) hxM (t', imgLog π l') hyM
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (imgLog_injective hπ h)
  · intro hall x hx y hy
    obtain ⟨t, l⟩ := x
    obtain ⟨t', l'⟩ := y
    rw [mem_mapStLog_elections] at hx hy
    obtain ⟨e0, he0, he0eq⟩ := hx
    obtain ⟨e1, he1, he1eq⟩ := hy
    injection he0eq with ht_eq hl_eq
    injection he1eq with ht'_eq hl'_eq
    subst ht_eq
    subst hl_eq
    subst ht'_eq
    subst hl'_eq
    have h := hall e0 he0 e1 he1
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (congrArg (imgLog π) h)

theorem logMatchingC_mapStLog {π : List Nat} (hπ : π ∈ groupLog cfgLog)
    {s : St} (hGood : raftLogGood s) :
    logMatchingC (mapStLog π s) = logMatchingC s := by
  rw [Bool.eq_iff_iff]
  simp only [logMatchingC, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro hall a ha b hb
    have h := hall (mapNodeLog π a) ((mem_mapStLog_nodes hπ hGood.1).mpr ⟨a, ha, rfl⟩)
      (mapNodeLog π b) ((mem_mapStLog_nodes hπ hGood.1).mpr ⟨b, hb, rfl⟩)
    exact h
  · intro hall a ha b hb
    obtain ⟨a0, ha0, rfl⟩ := (mem_mapStLog_nodes hπ hGood.1).mp ha
    obtain ⟨b0, hb0, rfl⟩ := (mem_mapStLog_nodes hπ hGood.1).mp hb
    have h := hall a0 ha0 b0 hb0
    exact h

theorem stateMachineSafetyC_mapStLog {π : List Nat} (hπ : π ∈ groupLog cfgLog)
    {s : St} (hGood : raftLogGood s) :
    stateMachineSafetyC (mapStLog π s) = stateMachineSafetyC s := by
  rw [Bool.eq_iff_iff]
  simp only [stateMachineSafetyC, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro hall a ha b hb
    have h := hall (mapNodeLog π a) ((mem_mapStLog_nodes hπ hGood.1).mpr ⟨a, ha, rfl⟩)
      (mapNodeLog π b) ((mem_mapStLog_nodes hπ hGood.1).mpr ⟨b, hb, rfl⟩)
    exact h
  · intro hall a ha b hb
    obtain ⟨a0, ha0, rfl⟩ := (mem_mapStLog_nodes hπ hGood.1).mp ha
    obtain ⟨b0, hb0, rfl⟩ := (mem_mapStLog_nodes hπ hGood.1).mp hb
    have h := hall a0 ha0 b0 hb0
    exact h

theorem commitWithinLogC_mapStLog {π : List Nat} (hπ : π ∈ groupLog cfgLog)
    {s : St} (hGood : raftLogGood s) :
    commitWithinLogC (mapStLog π s) = commitWithinLogC s := by
  rw [Bool.eq_iff_iff]
  simp only [commitWithinLogC, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro hall a ha
    have h := hall (mapNodeLog π a) ((mem_mapStLog_nodes hπ hGood.1).mpr ⟨a, ha, rfl⟩)
    exact h
  · intro hall a ha
    obtain ⟨a0, ha0, rfl⟩ := (mem_mapStLog_nodes hπ hGood.1).mp ha
    have h := hall a0 ha0
    exact h

theorem leaderHasQuorumVotes_mapStLog {π : List Nat} (hπ : π ∈ groupLog cfgLog)
    {s : St} (hGood : raftLogGood s) :
    leaderHasQuorumVotes (mapStLog π s) = leaderHasQuorumVotes s := by
  rw [Bool.eq_iff_iff]
  simp only [leaderHasQuorumVotes, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro hall a ha
    have h := hall (mapNodeLog π a) ((mem_mapStLog_nodes hπ hGood.1).mpr ⟨a, ha, rfl⟩)
    have hvotes_len : (mapNodeLog π a).votes.length = a.votes.length := by
      simp [mapNodeLog]
    simp only [quorumC, mapNodeLog_peers_length, hvotes_len] at h ⊢
    exact h
  · intro hall a ha
    obtain ⟨a0, ha0, rfl⟩ := (mem_mapStLog_nodes hπ hGood.1).mp ha
    have h := hall a0 ha0
    have hvotes_len : (mapNodeLog π a0).votes.length = a0.votes.length := by
      simp [mapNodeLog]
    simp only [quorumC, mapNodeLog_peers_length, hvotes_len] at h ⊢
    exact h

theorem candidatesVoteForThemselves_mapStLog {π : List Nat} (hπ : π ∈ groupLog cfgLog)
    {s : St} (hGood : raftLogGood s) :
    candidatesVoteForThemselves (mapStLog π s) = candidatesVoteForThemselves s := by
  rw [Bool.eq_iff_iff]
  simp only [candidatesVoteForThemselves, List.all_eq_true, decide_eq_true_eq,
    beq_iff_eq, Bool.or_eq_true]
  constructor
  · intro hall a ha
    have h := hall (mapNodeLog π a) ((mem_mapStLog_nodes hπ hGood.1).mpr ⟨a, ha, rfl⟩)
    rcases h with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      cases hv : a.votedFor with
      | none => simp [mapNodeLog, hv] at h
      | some v =>
        simp only [mapNodeLog, hv, Option.map_some, Option.some.injEq] at h
        have h2 : imgLog π v = imgLog π a.id := h
        have h3 : v = a.id := imgLog_injective hπ h2
        simp [hv, h3]
  · intro hall a ha
    obtain ⟨a0, ha0, rfl⟩ := (mem_mapStLog_nodes hπ hGood.1).mp ha
    have h := hall a0 ha0
    rcases h with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      cases hv : a0.votedFor with
      | none => simp [mapNodeLog, hv] at h
      | some v =>
        have h2 : v = a0.id := Option.some.inj (hv.symm.trans h)
        simp [mapNodeLog, hv, h2]

theorem grantedVotesRecorded_mapStLog {π : List Nat} (hπ : π ∈ groupLog cfgLog)
    {s : St} (hGood : raftLogGood s) :
    grantedVotesRecorded (mapStLog π s) = grantedVotesRecorded s := by
  obtain ⟨hlen, hnodes, -, -, -, hsent_bounds, -, -, -, -, -, -, -⟩ := hGood
  rw [Bool.eq_iff_iff]
  simp only [grantedVotesRecorded, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro hall p hp
    have h := hall (mapPacketLog π p) ((mem_mapStLog_sent).mpr ⟨p, hp, rfl⟩)
    have hp0src : p.src < 3 := (hsent_bounds p hp).1
    obtain ⟨voter, hvoter⟩ : ∃ voter, s.nodes[p.src]? = some voter :=
      ⟨s.nodes[p.src]'(by rw [hlen]; exact hp0src), List.getElem?_eq_getElem _⟩
    have hvoterM : (mapStLog π s).nodes[imgLog π p.src]? =
        some (mapNodeLog π voter) :=
      mapStLog_nodes_getElem? hπ hlen (imgLog_lt3 hπ hp0src)
        (by rw [preLog_imgLog hπ hp0src]; exact hvoter)
    simp only [mapPacketLog, hvoterM] at h
    cases hmsg : p.msg with
    | vote t g =>
      cases g with
      | false => simp [hmsg]
      | true =>
        simp only [hmsg, hvoter, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
        by_cases hv : voter.votedFor = none
        · simp [mapNodeLog, hv] at h ⊢; exact h
        · obtain ⟨v, hv'⟩ : ∃ v, voter.votedFor = some v := by
            cases hvv : voter.votedFor with
            | none => exact absurd hvv hv
            | some v => exact ⟨v, rfl⟩
          simp only [mapNodeLog, hv', Option.map_some, Option.some.injEq,
            beq_iff_eq, Bool.or_eq_true, hvoter] at h ⊢
          rcases h with h | h
          · exact Or.inl h
          · refine Or.inr ?_
            rw [Bool.and_eq_true] at h ⊢
            refine ⟨h.1, ?_⟩
            simp only [beq_iff_eq, Option.some.injEq] at h ⊢
            exact imgLog_injective hπ h.2
    | requestVote t li lt => simp [hmsg]
    | appendEntries t pi pt es c => simp [hmsg]
    | appendReply t s i => simp [hmsg]

  · intro hall p hp
    obtain ⟨p0, hp0, rfl⟩ := (mem_mapStLog_sent).mp hp
    have hp0src : p0.src < 3 := (hsent_bounds p0 hp0).1
    obtain ⟨voter, hvoter⟩ : ∃ voter, s.nodes[p0.src]? = some voter :=
      ⟨s.nodes[p0.src]'(by rw [hlen]; exact hp0src), List.getElem?_eq_getElem _⟩
    have hvoterM : (mapStLog π s).nodes[imgLog π p0.src]? =
        some (mapNodeLog π voter) :=
      mapStLog_nodes_getElem? hπ hlen (imgLog_lt3 hπ hp0src)
        (by rw [preLog_imgLog hπ hp0src]; exact hvoter)
    have h := hall p0 hp0
    simp only [mapPacketLog, hvoterM] at h ⊢
    cases hmsg : p0.msg with
    | vote t g =>
      cases g with
      | false => simp [hmsg]
      | true =>
        simp only [hmsg, hvoter, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
        by_cases hv : voter.votedFor = none
        · simp [mapNodeLog, hv] at h ⊢; exact h
        · obtain ⟨v, hv'⟩ : ∃ v, voter.votedFor = some v := by
            cases hvv : voter.votedFor with
            | none => exact absurd hvv hv
            | some v => exact ⟨v, rfl⟩
          simp only [mapNodeLog, hv', Option.map_some, Option.some.injEq,
            beq_iff_eq, Bool.or_eq_true, hvoter] at h ⊢
          rcases h with h | h
          · exact Or.inl h
          · refine Or.inr ?_
            rw [Bool.and_eq_true] at h ⊢
            refine ⟨h.1, ?_⟩
            simp only [beq_iff_eq, Option.some.injEq] at h ⊢
            exact congrArg (imgLog π) h.2
    | requestVote t li lt => simp [hmsg]
    | appendEntries t pi pt es c => simp [hmsg]
    | appendReply t s i => simp [hmsg]
theorem packetOKLog_mapPacketLog {π : List Nat} (hπ : π ∈ groupLog cfgLog)
    (p : Packet) :
    packetOKLog cfgLog (mapPacketLog π p) = packetOKLog cfgLog p := by
  have himg_src_lt : imgLog π p.src < cfgLog.nodes ↔ p.src < cfgLog.nodes := by
    constructor
    · intro hh
      refine Classical.byContradiction (fun hc => ?_)
      have h1 : imgLog π p.src = p.src :=
        imgLog_of_ge (a := p.src) (by rw [group_length hπ]; exact Nat.not_lt.mp hc)
      exact hc (h1 ▸ hh)
    · intro hh
      exact imgLog_lt3 hπ hh
  have himg_dst_lt : imgLog π p.dst < cfgLog.nodes ↔ p.dst < cfgLog.nodes := by
    constructor
    · intro hh
      refine Classical.byContradiction (fun hc => ?_)
      have h1 : imgLog π p.dst = p.dst :=
        imgLog_of_ge (a := p.dst) (by rw [group_length hπ]; exact Nat.not_lt.mp hc)
      exact hc (h1 ▸ hh)
    · intro hh
      exact imgLog_lt3 hπ hh
  have himg_ne : (imgLog π p.src != imgLog π p.dst) = (p.src != p.dst) := by
    by_cases heq : p.src = p.dst
    · simp [heq]
    · have himg_ne' : imgLog π p.src ≠ imgLog π p.dst :=
        fun hh => heq (imgLog_injective hπ hh)
      cases hb : (imgLog π p.src == imgLog π p.dst) <;>
      cases hb2 : (p.src == p.dst) <;>
      simp_all [bne, beq_iff_eq, (imgLog_injective hπ).eq_iff] <;> rw [Bool.eq_iff_iff] <;> simp only [beq_iff_eq, (imgLog_injective hπ).eq_iff]
  simp [packetOKLog, mapPacketLog, himg_src_lt, himg_dst_lt, himg_ne] <;> rfl

theorem packetsInAlphabetLog_mapStLog {π : List Nat} (hπ : π ∈ groupLog cfgLog)
    (s : St) :
    packetsInAlphabetLog cfgLog (mapStLog π s) = packetsInAlphabetLog cfgLog s := by
  rw [Bool.eq_iff_iff]
  simp only [packetsInAlphabetLog, List.all_eq_true, decide_eq_true_eq,
    mem_mapStLog_sent, packetOKLog_mapPacketLog hπ]
  constructor
  · intro hall p hp
    rw [← packetOKLog_mapPacketLog hπ p]
    exact hall (mapPacketLog π p) ⟨p, hp, rfl⟩
  · intro hall p hp
    refine Exists.elim hp (fun p0 hp0 => ?_)
    obtain ⟨hp0, hpeq⟩ := hp0
    rw [hpeq, packetOKLog_mapPacketLog hπ p0]
    exact hall p0 hp0

theorem mapStLog_invariantsHold {π : List Nat} (hπ : π ∈ groupLog cfgLog)
    {s : St} (hGood : raftLogGood s) :
    raftLog.invariantsHold (mapStLog π s) = raftLog.invariantsHold s := by
  have h_ev := electionSafe_mapStLog hπ s
  have h_lm := logMatchingC_mapStLog hπ hGood
  have h_sms := stateMachineSafetyC_mapStLog hπ hGood
  have h_cw := commitWithinLogC_mapStLog hπ hGood
  have h_lv := leaderHasQuorumVotes_mapStLog hπ hGood
  have h_gv := grantedVotesRecorded_mapStLog hπ hGood
  have h_cv := candidatesVoteForThemselves_mapStLog hπ hGood
  have h_pa := packetsInAlphabetLog_mapStLog hπ s
  have h_lc : leaderCompleteC (mapStLog π s) = leaderCompleteC s := rfl
  have h_gu : grantUpToDateC (mapStLog π s) = grantUpToDateC s := rfl
  have h_ts : transitionSpecsHold (mapStLog π s) = transitionSpecsHold s := rfl
  simp [raftLog, machineLog, invariantsLog, Machine.invariantsHold,
    h_ev, h_lm, h_sms, h_lc, h_gu, h_cw, h_ts, h_lv, h_gv, h_cv, h_pa]

/-! ## Composition and identity of renamings -/

theorem imgLog_id_all (i : Nat) : imgLog [0, 1, 2] i = i := by
  by_cases hi : i < 3
  · exact imgLog_id_of_lt3 hi
  · exact imgLog_of_ge (a := i) (by simp only [List.length_cons, List.length_nil]; omega)

theorem imgLog_bne {π : List Nat} (hπ : π ∈ groupLog cfgLog) (a b : Nat) :
    (imgLog π a != imgLog π b) = (a != b) := by
  by_cases heq : a = b
  · simp [heq]
  · have himg_ne' : imgLog π a ≠ imgLog π b :=
      fun hh => heq (imgLog_injective hπ hh)
    cases hb : (imgLog π a == imgLog π b) <;>
    cases hb2 : (a == b) <;>
    simp_all [bne, beq_iff_eq, (imgLog_injective hπ).eq_iff] <;>
    rw [Bool.eq_iff_iff] <;> simp only [beq_iff_eq, (imgLog_injective hπ).eq_iff]

theorem mapPacketLog_comp {π σ : List Nat} (hπ : π ∈ groupLog cfgLog)
    (hσ : σ ∈ groupLog cfgLog) (p : Packet) :
    mapPacketLog σ (mapPacketLog π p) = mapPacketLog (permComp π σ) p := by
  cases p with
  | mk src dst msg => simp [mapPacketLog, imgLog_permComp hπ hσ]

theorem mapPacketLog_id_all (p : Packet) :
    mapPacketLog [0, 1, 2] p = p := by
  cases p with
  | mk src dst msg => simp [mapPacketLog, imgLog_id_all]

theorem pairwise_mergeSort_le (l : List Nat) :
    (l.mergeSort (· ≤ ·)).Pairwise (· ≤ ·) := by
  have h := List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
    (by intro a b c h1 h2
        simp only [decide_eq_true_eq] at h1 h2 ⊢
        omega)
    (by intro a b
        simp only [decide_eq_true_eq, Bool.or_eq_true]
        omega)
    l
  exact h.imp (fun h => of_decide_eq_true h)

theorem mergeSort_le_eq_of_perm {l₁ l₂ : List Nat} (hp : l₁.Perm l₂) :
    l₁.mergeSort (· ≤ ·) = l₂.mergeSort (· ≤ ·) :=
  eq_of_pairwise_perm_gen (fun h1 h2 => by omega)
    (pairwise_mergeSort_le l₁) (pairwise_mergeSort_le l₂)
    ((List.mergeSort_perm l₁ _).trans (hp.trans (List.mergeSort_perm l₂ _).symm))

theorem renMap_comp_good {π σ : List Nat} (hπ : π ∈ groupLog cfgLog)
    (hσ : σ ∈ groupLog cfgLog)
    {peers : List Nat} (hnd : peers.Nodup) (hpeers : ∀ x ∈ peers, x < 3)
    {m : Leanto.Map Nat Nat} (hsorted : m.Sorted)
    (hkeys : ∀ k ∈ m.keys, k ∈ peers) :
    renMap σ ((peers.map (imgLog π)).mergeSort (· ≤ ·)) (renMap π peers m) =
      renMap (permComp π σ) peers m := by
  have hcomp := permComp_mem_group hπ hσ
  have hpeers₁ : (((peers.map (imgLog π)).mergeSort (· ≤ ·)).map (imgLog σ)).mergeSort (· ≤ ·)
      = ((peers.map (imgLog (permComp π σ))).mergeSort (· ≤ ·)) := by
    apply mergeSort_le_eq_of_perm
    refine ((List.mergeSort_perm _ _).map (imgLog σ)).trans ?_
    rw [List.map_map]
    have hmap : peers.map (imgLog σ ∘ imgLog π) =
        peers.map (imgLog (permComp π σ)) :=
      List.map_congr_left (fun x _ => (imgLog_permComp hπ hσ x).symm)
    rw [hmap]
  unfold renMap
  rw [hpeers₁]
  congr 1
  apply List.map_congr_left
  intro q hq
  have hq3 : q < 3 := by
    rw [List.mem_mergeSort, List.mem_map] at hq
    obtain ⟨x, hx, rfl⟩ := hq
    exact imgLog_lt3 hcomp (hpeers x hx)
  have h1 : (renMap π peers m).get? (preLog σ q) =
      m.get? (preLog (permComp π σ) q) := by
    rw [renMap_get?_eq hπ hnd hpeers hsorted hkeys, ← preLog_permComp hπ hσ hq3]
  exact h1

theorem renNode_comp {π σ : List Nat} (hπ : π ∈ groupLog cfgLog)
    (hσ : σ ∈ groupLog cfgLog)
    {n : Node} (hWF : NodeWF n) (hnd : n.peers.Nodup)
    (hpeers : ∀ x ∈ n.peers, x < 3) :
    renNode σ (renNode π n) = renNode (permComp π σ) n := by
  have hpeers_eq : (((n.peers.map (imgLog π)).mergeSort (· ≤ ·)).map (imgLog σ)).mergeSort (· ≤ ·)
      = ((n.peers.map (imgLog (permComp π σ))).mergeSort (· ≤ ·)) := by
    apply mergeSort_le_eq_of_perm
    refine ((List.mergeSort_perm _ _).map (imgLog σ)).trans ?_
    rw [List.map_map]
    have hmap : n.peers.map (imgLog σ ∘ imgLog π) =
        n.peers.map (imgLog (permComp π σ)) :=
      List.map_congr_left (fun x _ => (imgLog_permComp hπ hσ x).symm)
    rw [hmap]
  have hnext : renMap σ ((n.peers.map (imgLog π)).mergeSort (· ≤ ·))
        (renMap π n.peers n.nextIndex)
      = renMap (permComp π σ) n.peers n.nextIndex :=
    renMap_comp_good hπ hσ hnd hpeers hWF.sortedNext hWF.keysNext
  have hmatch : renMap σ ((n.peers.map (imgLog π)).mergeSort (· ≤ ·))
        (renMap π n.peers n.matchIndex)
      = renMap (permComp π σ) n.peers n.matchIndex :=
    renMap_comp_good hπ hσ hnd hpeers hWF.sortedMatch hWF.keysMatch
  cases n with
  | mk id peers currentTerm votedFor log role commitIndex leader heard votes
      nextIndex matchIndex =>
    simp only [renNode, hpeers_eq, hnext, hmatch, Option.map_map, List.map_map,
      Function.comp_def, ← imgLog_permComp hπ hσ]

theorem mapNodeLog_comp_good {π σ : List Nat} (hπ : π ∈ groupLog cfgLog)
    (hσ : σ ∈ groupLog cfgLog)
    {cn : CNode} (hid : cn.id < 3)
    (hpeers : cn.peers = (List.range 3).filter (· != cn.id))
    (hlen_next : cn.nextIndex.length = cn.peers.length)
    (hlen_match : cn.matchIndex.length = cn.peers.length) :
    mapNodeLog σ (mapNodeLog π cn) = mapNodeLog (permComp π σ) cn := by
  have hcomp := permComp_mem_group hπ hσ
  have hnd : cn.peers.Nodup := by
    rw [hpeers]
    have hc : cn.id = 0 ∨ cn.id = 1 ∨ cn.id = 2 := by omega
    rcases hc with hh | hh | hh <;> rw [hh] <;> decide
  have hpeers3 : ∀ x ∈ cn.peers, x < 3 := by
    intro x hx
    rw [hpeers, List.mem_filter] at hx
    exact List.mem_range.mp hx.1
  have hWF : NodeWF (nodeOfC cn) :=
    ⟨sorted_mapOfPeers _ _, sorted_mapOfPeers _ _, keys_mapOfPeers_subset _ _,
      keys_mapOfPeers_subset _ _⟩
  have hid' : (mapNodeLog π cn).id < 3 := by
    simp only [mapNodeLog]
    exact imgLog_lt3 hπ hid
  have hpeers' : (mapNodeLog π cn).peers =
      (List.range 3).filter (· != (mapNodeLog π cn).id) := by
    have h := mapNodeLog_peers_of_good hπ hid hpeers
    simpa [mapNodeLog] using h
  have hlen_next' : (mapNodeLog π cn).nextIndex.length =
      (mapNodeLog π cn).peers.length := by simp [mapNodeLog]
  have hlen_match' : (mapNodeLog π cn).matchIndex.length =
      (mapNodeLog π cn).peers.length := by simp [mapNodeLog]
  have hnd' : (mapNodeLog π cn).peers.Nodup := by
    rw [hpeers']
    have hc : (mapNodeLog π cn).id = 0 ∨ (mapNodeLog π cn).id = 1 ∨
        (mapNodeLog π cn).id = 2 := by omega
    rcases hc with hh | hh | hh <;> rw [hh] <;> decide
  have hpeers3' : ∀ x ∈ (mapNodeLog π cn).peers, x < 3 := by
    intro x hx
    rw [hpeers', List.mem_filter] at hx
    exact List.mem_range.mp hx.1
  have hWF' : NodeWF (nodeOfC (mapNodeLog π cn)) :=
    ⟨sorted_mapOfPeers _ _, sorted_mapOfPeers _ _, keys_mapOfPeers_subset _ _,
      keys_mapOfPeers_subset _ _⟩
  have hrel : NodeRel (nodeOfC (mapNodeLog π cn)) (renNode π (nodeOfC cn)) :=
    nodeOfC_mapNodeLog_rel_renNode hπ hnd hpeers3 hlen_next hlen_match
  calc mapNodeLog σ (mapNodeLog π cn)
      = cnodeOf (renNode σ (nodeOfC (mapNodeLog π cn))) := by
        rw [cnodeOf_renNode_eq hσ hWF' hnd' hpeers3',
          cnodeOf_nodeOfC hnd' hlen_next' hlen_match']
    _ = cnodeOf (renNode σ (renNode π (nodeOfC cn))) :=
        cnodeOf_eq_of_rel (renNode_rel_congr hσ hrel hWF' (renNode_NodeWF hWF) hnd' hpeers3')
    _ = cnodeOf (renNode (permComp π σ) (nodeOfC cn)) := by
        rw [renNode_comp hπ hσ hWF hnd hpeers3]
    _ = mapNodeLog (permComp π σ) cn := by
        rw [cnodeOf_renNode_eq hcomp hWF hnd hpeers3,
          cnodeOf_nodeOfC hnd hlen_next hlen_match]

theorem mapNodeLog_id_good {cn : CNode} (hid : cn.id < 3)
    (hpeers : cn.peers = (List.range 3).filter (· != cn.id))
    (hlen_next : cn.nextIndex.length = cn.peers.length)
    (hlen_match : cn.matchIndex.length = cn.peers.length) :
    mapNodeLog [0, 1, 2] cn = cn := by
  have hnd : cn.peers.Nodup := by
    rw [hpeers]
    have hc : cn.id = 0 ∨ cn.id = 1 ∨ cn.id = 2 := by omega
    rcases hc with hh | hh | hh <;> rw [hh] <;> decide
  have hpeers3 : ∀ x ∈ cn.peers, x < 3 := by
    intro x hx
    rw [hpeers, List.mem_filter] at hx
    exact List.mem_range.mp hx.1
  have hpre : ∀ q ∈ cn.peers, preLog [0, 1, 2] q = q :=
    fun q hq => preLog_id_of_lt3 (hpeers3 q hq)
  have hmap_next : cn.peers.map (fun q => peerVal cn.peers cn.nextIndex (preLog [0, 1, 2] q))
      = cn.nextIndex := by
    have h1 : cn.peers.map (fun q => peerVal cn.peers cn.nextIndex (preLog [0, 1, 2] q))
        = cn.peers.map (fun q => peerVal cn.peers cn.nextIndex q) :=
      List.map_congr_left (fun q hq => by rw [hpre q hq])
    rw [h1]
    have h2 : cn.peers.map (fun q => peerVal cn.peers cn.nextIndex q)
        = cn.peers.map ((mapOfPeers cn.peers cn.nextIndex).get? ·) :=
      List.map_congr_left (fun q _ => peerVal_eq_get?_mapOfPeers hnd hlen_next)
    rw [h2]
    exact peerMap_mapOfPeers_list hnd hlen_next
  have hmap_match : cn.peers.map (fun q => peerVal cn.peers cn.matchIndex (preLog [0, 1, 2] q))
      = cn.matchIndex := by
    have h1 : cn.peers.map (fun q => peerVal cn.peers cn.matchIndex (preLog [0, 1, 2] q))
        = cn.peers.map (fun q => peerVal cn.peers cn.matchIndex q) :=
      List.map_congr_left (fun q hq => by rw [hpre q hq])
    rw [h1]
    have h2 : cn.peers.map (fun q => peerVal cn.peers cn.matchIndex q)
        = cn.peers.map ((mapOfPeers cn.peers cn.matchIndex).get? ·) :=
      List.map_congr_left (fun q _ => peerVal_eq_get?_mapOfPeers hnd hlen_match)
    rw [h2]
    exact peerMap_mapOfPeers_list hnd hlen_match
  have hvoted : cn.votedFor.map (imgLog [0, 1, 2]) = cn.votedFor := by
    cases cn.votedFor with
    | none => rfl
    | some v => simp [imgLog_id_all]
  have hleader : cn.leader.map (imgLog [0, 1, 2]) = cn.leader := by
    cases cn.leader with
    | none => rfl
    | some v => simp [imgLog_id_all]
  have hvotes : cn.votes.map (imgLog [0, 1, 2]) = cn.votes := by
    rw [List.map_congr_left (g := fun a : Nat => a) (fun x _ => imgLog_id_all x)]
    exact List.map_id _
  have hmap_peers : cn.peers.map (imgLog [0, 1, 2]) = cn.peers := by
    rw [List.map_congr_left (g := fun a : Nat => a) (fun x _ => imgLog_id_all x)]
    exact List.map_id _
  have hsort : cn.peers.mergeSort (· ≤ ·) = cn.peers := by
    have hpair : cn.peers.Pairwise (· ≤ ·) := by
      rw [hpeers]
      exact (by decide : (List.range 3).Pairwise (· ≤ ·)).filter _
    exact eq_of_pairwise_perm_gen (fun h1 h2 => by omega)
      (pairwise_mergeSort_le _) hpair (List.mergeSort_perm _ _)
  cases cn with
  | mk id peers currentTerm votedFor log role commitIndex leader heard votes
      nextIndex matchIndex =>
    simp only [mapNodeLog, imgLog_id_all, hmap_next, hmap_match, hvoted, hleader,
      hvotes, hmap_peers, hsort]

theorem mapStLog_comp_good {π σ : List Nat} (hπ : π ∈ groupLog cfgLog)
    (hσ : σ ∈ groupLog cfgLog)
    {s : St} (hGood : raftLogGood s) :
    mapStLog σ (mapStLog π s) = mapStLog (permComp π σ) s := by
  have hcomp := permComp_mem_group hπ hσ
  obtain ⟨hlen, hnodes, hnhash, hshash, hsent_canon, hsent_bounds, helec_canon,
    helec_bounds, htimeout, hheart, hreq, hrest, hlapses⟩ := hGood
  have hnodes_eq : (mapStLog σ (mapStLog π s)).nodes =
      (mapStLog (permComp π σ) s).nodes := by
    apply List.ext_getElem?
    intro j
    by_cases hj : j < 3
    · have hpre3 : preLog π (preLog σ j) < 3 := preLog_lt3 hπ (preLog_lt3 hσ hj)
      obtain ⟨nC, hnC⟩ : ∃ nC, s.nodes[preLog π (preLog σ j)]? = some nC :=
        ⟨s.nodes[preLog π (preLog σ j)]'(by rw [hlen]; exact hpre3),
          List.getElem?_eq_getElem _⟩
      obtain ⟨hid_eq, hpeers_eq, hlen_next, hlen_match⟩ :=
        hnodes _ nC hnC
      have hid3 : nC.id < 3 := hid_eq.symm ▸ hpre3
      have hpeers_form : nC.peers = (List.range 3).filter (· != nC.id) := by
        rw [hid_eq]; exact hpeers_eq
      have e1 : (mapStLog σ (mapStLog π s)).nodes[j]? =
          some (mapNodeLog σ (mapNodeLog π nC)) :=
        mapStLog_nodes_getElem? hσ (by rw [mapStLog_nodes_length, hlen]) hj
          (mapStLog_nodes_getElem? hπ hlen (preLog_lt3 hσ hj) hnC)
      have e2 : (mapStLog (permComp π σ) s).nodes[j]? =
          some (mapNodeLog (permComp π σ) nC) := by
        apply mapStLog_nodes_getElem? hcomp hlen hj
        rwa [preLog_permComp hπ hσ hj]
      rw [e1, e2, mapNodeLog_comp_good hπ hσ hid3 hpeers_form hlen_next hlen_match]
    · have hnone : ∀ n : List CNode, n.length = 3 → n[j]? = none :=
        fun n hn => List.getElem?_eq_none_iff.mpr (by rw [hn]; omega)
      rw [hnone _ (by rw [mapStLog_nodes_length, mapStLog_nodes_length, hlen]),
        hnone _ (by rw [mapStLog_nodes_length, hlen])]
  have hsent_eq : (mapStLog σ (mapStLog π s)).sent =
      (mapStLog (permComp π σ) s).sent := by
    show sortPacketsLog ((sortPacketsLog (s.sent.map (mapPacketLog π))).map (mapPacketLog σ)) =
      sortPacketsLog (s.sent.map (mapPacketLog (permComp π σ)))
    apply sortPacketsLog_eq_of_mem_iff
    intro x
    simp only [mem_sortPacketsLog, List.mem_map]
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨q, hq, rfl⟩ := hp
      exact ⟨q, hq, (mapPacketLog_comp hπ hσ q).symm⟩
    · rintro ⟨q, hq, rfl⟩
      refine ⟨mapPacketLog π q, ?_, mapPacketLog_comp hπ hσ q⟩
      exact ⟨q, hq, rfl⟩
  have helec_eq : (mapStLog σ (mapStLog π s)).elections =
      (mapStLog (permComp π σ) s).elections := by
    show canonElections ((canonElections (s.elections.map (fun e => (e.1, imgLog π e.2)))).map
        (fun e => (e.1, imgLog σ e.2))) =
      canonElections (s.elections.map (fun e => (e.1, imgLog (permComp π σ) e.2)))
    apply canonElections_eq_of_mem_iff
    intro x
    simp only [canonElections_mem, List.mem_map]
    constructor
    · rintro ⟨e, ⟨e₀, he₀, rfl⟩, rfl⟩
      exact ⟨e₀, he₀, by simp [imgLog_permComp hπ hσ]⟩
    · rintro ⟨e₀, he₀, rfl⟩
      refine ⟨(e₀.1, imgLog π e₀.2), ?_, by simp [imgLog_permComp hπ hσ]⟩
      exact ⟨e₀, he₀, rfl⟩
  cases s with
  | mk nh sh ns se to hb rq rs el la =>
    simp only [mapStLog, mkSt, List.length_map, List.length_range] at hnodes_eq hsent_eq helec_eq ⊢
    rw [hnodes_eq, hsent_eq, helec_eq]

theorem mapStLog_id_good {s : St} (hGood : raftLogGood s) :
    mapStLog [0, 1, 2] s = s := by
  obtain ⟨hlen, hnodes, hnhash, hshash, hsent_canon, hsent_bounds, helec_canon,
    helec_bounds, htimeout, hheart, hreq, hrest, hlapses⟩ := hGood
  have hid_mem : [0, 1, 2] ∈ groupLog cfgLog := by
    rw [groupLog_cfgLog_eq]; decide
  have hnodes_eq : (mapStLog [0, 1, 2] s).nodes = s.nodes := by
    apply List.ext_getElem?
    intro j
    by_cases hj : j < 3
    · obtain ⟨nC, hnC⟩ : ∃ nC, s.nodes[j]? = some nC :=
        ⟨s.nodes[j]'(by rw [hlen]; exact hj), List.getElem?_eq_getElem _⟩
      obtain ⟨hid_eq, hpeers_eq, hlen_next, hlen_match⟩ := hnodes j nC hnC
      have hid3 : nC.id < 3 := hid_eq.symm ▸ hj
      have hpeers_form : nC.peers = (List.range 3).filter (· != nC.id) := by
        rw [hid_eq]; exact hpeers_eq
      have e1 : (mapStLog [0, 1, 2] s).nodes[j]? = some (mapNodeLog [0, 1, 2] nC) :=
        mapStLog_nodes_getElem? hid_mem hlen hj (by rwa [preLog_id_of_lt3 hj])
      rw [e1, hnC, mapNodeLog_id_good hid3 hpeers_form hlen_next hlen_match]
    · have hnone : ∀ n : List CNode, n.length = 3 → n[j]? = none :=
        fun n hn => List.getElem?_eq_none_iff.mpr (by rw [hn]; omega)
      rw [hnone _ (by rw [mapStLog_nodes_length, hlen]),
        hnone _ hlen]
  have hsent_eq : (mapStLog [0, 1, 2] s).sent = s.sent := by
    show sortPacketsLog (s.sent.map (mapPacketLog [0, 1, 2])) = s.sent
    rw [List.map_congr_left (g := fun a : Packet => a)
      (fun p _ => mapPacketLog_id_all p)]
    rw [List.map_id']
    exact hsent_canon.symm
  have helec_eq : (mapStLog [0, 1, 2] s).elections = s.elections := by
    show canonElections (s.elections.map (fun e => (e.1, imgLog [0, 1, 2] e.2))) =
      s.elections
    have hmap : s.elections.map (fun e => (e.1, imgLog [0, 1, 2] e.2)) = s.elections := by
      rw [List.map_congr_left (g := fun e : Nat × Nat => e)
        (fun e _ => by simp [imgLog_id_all])]
      exact List.map_id' _
    rw [hmap]
    exact helec_canon.symm
  cases s with
  | mk nh sh ns se to hb rq rs el la =>
    dsimp only at hnhash hshash
    simp only [mapStLog, mkSt, List.length_map, List.length_range] at hnodes_eq hsent_eq helec_eq ⊢
    rw [hnodes_eq, hsent_eq, helec_eq, ← hnhash, ← hshash]

theorem permComp_inv_exists {π : List Nat} (hπ : π ∈ groupLog cfgLog) :
    ∃ σ ∈ groupLog cfgLog, permComp π σ = [0, 1, 2] := by
  rcases group_cases hπ with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨[0, 1, 2], by rw [groupLog_cfgLog_eq]; decide, by decide⟩
  · exact ⟨[1, 0, 2], by rw [groupLog_cfgLog_eq]; decide, by decide⟩
  · exact ⟨[2, 0, 1], by rw [groupLog_cfgLog_eq]; decide, by decide⟩
  · exact ⟨[0, 2, 1], by rw [groupLog_cfgLog_eq]; decide, by decide⟩
  · exact ⟨[1, 2, 0], by rw [groupLog_cfgLog_eq]; decide, by decide⟩
  · exact ⟨[2, 1, 0], by rw [groupLog_cfgLog_eq]; decide, by decide⟩

theorem mapPacketLog_mem_alphabetLog {π : List Nat} (hπ : π ∈ groupLog cfgLog)
    {p : Packet} (hp : p ∈ alphabetLog cfgLog) :
    mapPacketLog π p ∈ alphabetLog cfgLog := by
  simp only [alphabetLog, cfgLog, List.mem_flatMap, List.mem_filter, List.mem_range,
    List.mem_append, List.mem_map, List.mem_cons, List.mem_singleton,
    List.not_mem_nil, Bool.and_eq_true, decide_eq_true_eq] at hp ⊢
  obtain ⟨a, ha, b, hb, t, ht, hcase⟩ := hp
  refine ⟨imgLog π a, imgLog_lt3 hπ ha, imgLog π b,
    ⟨imgLog_lt3 hπ hb.1, ?_⟩, t, ht, ?_⟩
  · rw [imgLog_bne hπ]
    exact hb.2
  · rcases hcase with ((((⟨li, hli, lt, hlt, rfl⟩ | rfl | rfl | hfalse) |
        ⟨prev, hprev, pt, hpt, es, hes, hpmem⟩) | ⟨i, hi, hcase3⟩))
    · exact Or.inl (Or.inl (Or.inl ⟨li, hli, lt, hlt, by simp [mapPacketLog]⟩))
    · exact Or.inl (Or.inl (Or.inr (Or.inl (by simp [mapPacketLog]))))
    · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (by simp [mapPacketLog])))))
    · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr hfalse))))
    · by_cases hle : prev + es.length ≤ 1
      · simp [hle] at hpmem
        obtain ⟨c, hc, rfl⟩ := hpmem
        refine Or.inl (Or.inr ⟨prev, hprev, pt, hpt, es, hes, ?_⟩)
        simp [hle]
        exact ⟨c, hc, by simp [mapPacketLog]⟩
      · simp [hle] at hpmem
    · rcases hcase3 with rfl | rfl | hfalse2
      · exact Or.inr ⟨i, hi, Or.inl (by simp [mapPacketLog])⟩
      · exact Or.inr ⟨i, hi, Or.inr (Or.inl (by simp [mapPacketLog]))⟩
      · exact hfalse2.elim

theorem mapEvLog_mem_inputsLog {π : List Nat} (hπ : π ∈ groupLog cfgLog)
    {e : Ev} (he : e ∈ inputsLog cfgLog) :
    mapEvLog π e ∈ inputsLog cfgLog := by
  simp only [inputsLog, cfgLog, List.mem_append, List.mem_flatMap, List.mem_range,
    List.mem_map, List.mem_cons, List.mem_singleton, List.not_mem_nil] at he ⊢
  rcases he with ⟨i, hi, hcase⟩ | ⟨p, hp, hpeq⟩
  · refine Or.inl ⟨imgLog π i, imgLog_lt3 hπ hi, ?_⟩
    rcases hcase with ((rfl | rfl | rfl | hfalse) | ⟨k, hk, rfl⟩)
    · exact Or.inl (Or.inl (by simp [mapEvLog]))
    · exact Or.inl (Or.inr (Or.inl (by simp [mapEvLog])))
    · exact Or.inl (Or.inr (Or.inr (Or.inl (by simp [mapEvLog]))))
    · exact hfalse.elim
    · exact Or.inr ⟨k, hk, by simp [mapEvLog]⟩
  · rw [← hpeq]
    refine Or.inr ⟨mapPacketLog π p, mapPacketLog_mem_alphabetLog hπ hp, ?_⟩
    simp [mapEvLog]

/-! ## The structural encoding `keyLog` is injective

Each component encoding (`eNatLog`, `eListLog`, `eOptLog`, … in
`Examples.RaftLogMachine`) is prefix-free (`PrefLog`): appending any
suffix to the encodings of two values gives equal lists only when the
values are equal and the suffixes are equal, so a concatenation of
fields decodes uniquely. Chaining the fields of a node, then of a
state, gives `keyLog_inj` on *every* state (the fingerprints are
encoded fields too), with no well-formedness assumption. -/

/-- An encoding into lists of naturals is prefix-free if equal
concatenations force equal values and equal remainders. -/
def PrefLog {α : Type} (e : α → List Nat) : Prop :=
  ∀ (a b : α) (r s : List Nat), e a ++ r = e b ++ s → a = b ∧ r = s

theorem prefNatLog : PrefLog eNatLog := by
  intro a b r s h
  simp [eNatLog] at h
  exact h

/-- Equal-length prefixes of equal concatenations are equal. -/
theorem append_inj_of_length_eqLog {α : Type} : ∀ (l₁ l₂ r s : List α),
    l₁.length = l₂.length → l₁ ++ r = l₂ ++ s → l₁ = l₂ ∧ r = s
  | [], [], _, _, _, h => ⟨rfl, by simpa using h⟩
  | [], _ :: _, _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _ => by simp at hlen
  | x :: xs, y :: ys, r, s, hlen, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨hxs, hrs⟩ := append_inj_of_length_eqLog xs ys r s hlen h.2
    exact ⟨by rw [h.1, hxs], hrs⟩

theorem prefStrLog : PrefLog strKey := by
  intro a b r s h
  have h' : a.toList.length :: (a.toList.map Char.toNat ++ r) =
      b.toList.length :: (b.toList.map Char.toNat ++ s) := h
  rw [List.cons.injEq] at h'
  obtain ⟨hlen, htail⟩ := h'
  have hlenmap : (a.toList.map Char.toNat).length =
      (b.toList.map Char.toNat).length := by simp [hlen]
  obtain ⟨htake, hdrop⟩ := append_inj_of_length_eqLog _ _ _ _ hlenmap htail
  exact ⟨String.toList_inj.1 (map_toNat_inj _ _ htake), hdrop⟩

theorem prefListLog {α : Type} {e : α → List Nat} (he : PrefLog e) :
    PrefLog (eListLog e) := by
  intro a b r s h
  induction a generalizing b r s with
  | nil =>
    cases b with
    | nil => exact ⟨rfl, by simpa [eListLog] using h⟩
    | cons y ys => simp [eListLog] at h
  | cons x xs ih =>
    cases b with
    | nil => simp [eListLog] at h
    | cons y ys =>
      simp only [eListLog, List.length_cons, List.map_cons, List.flatten_cons,
        List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
      obtain ⟨hlen, htail⟩ := h
      obtain ⟨hxy, hrest⟩ := he x y _ _ htail
      have hlen' : xs.length = ys.length := by omega
      have h' : eListLog e xs ++ r = eListLog e ys ++ s := by
        simp only [eListLog, hlen', List.cons_append]
        exact congrArg _ hrest
      obtain ⟨hxs, hrs⟩ := ih ys r s h'
      exact ⟨by rw [hxy, hxs], hrs⟩

theorem prefPairLog {α β : Type} {ea : α → List Nat} {eb : β → List Nat}
    (ha : PrefLog ea) (hb : PrefLog eb) : PrefLog (ePairLog ea eb) := by
  intro p q r s h
  simp only [ePairLog, List.append_assoc] at h
  obtain ⟨h1, h2⟩ := ha p.1 q.1 _ _ h
  obtain ⟨h2', h3⟩ := hb p.2 q.2 _ _ h2
  exact ⟨Prod.ext h1 h2', h3⟩

theorem prefOptLog {α : Type} {e : α → List Nat} (he : PrefLog e) :
    PrefLog (eOptLog e) := by
  intro a b r s h
  cases a with
  | none =>
    cases b with
    | none => exact ⟨rfl, by simpa [eOptLog] using h⟩
    | some y => simp [eOptLog] at h
  | some x =>
    cases b with
    | none => simp [eOptLog] at h
    | some y =>
      simp only [eOptLog, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨h1, h2⟩ := he x y r s h
      exact ⟨by rw [h1], h2⟩

theorem prefBoolLog : PrefLog eBoolLog := by
  intro a b r s h
  cases a <;> cases b <;> simp [eBoolLog] at h ⊢ <;> exact h

theorem prefEntryLog : PrefLog eEntryLog := by
  intro a b r s h
  obtain ⟨aet, ac⟩ := a
  obtain ⟨bet, bc⟩ := b
  simp only [eEntryLog, List.cons_append, List.cons.injEq, true_and] at h
  obtain ⟨hcmd, hrest⟩ := prefStrLog ac bc r s h.2
  simp [h.1, hcmd, hrest]

theorem prefRoleLog : PrefLog eRoleLog := by
  intro a b r s h
  cases a <;> cases b <;> simp [eRoleLog] at h ⊢ <;> exact h

theorem prefMsgLog : PrefLog eMsgLog := by
  intro a b r s h
  cases a with
  | requestVote t1 li1 lt1 =>
    cases b with
    | requestVote t2 li2 lt2 =>
      simp [eMsgLog] at h ⊢; exact ⟨⟨h.1, h.2.1, h.2.2.1⟩, h.2.2.2⟩
    | _ => simp [eMsgLog] at h
  | vote t1 g1 =>
    cases b with
    | vote t2 g2 =>
      cases g1 <;> cases g2 <;> simp [eMsgLog] at h ⊢ <;> exact h
    | _ => simp [eMsgLog] at h
  | appendEntries t1 pi1 pt1 es1 c1 =>
    cases b with
    | appendEntries t2 pi2 pt2 es2 c2 =>
      simp only [eMsgLog, List.append_assoc] at h
      obtain ⟨-, h⟩ := prefNatLog 2 2 _ _ h
      obtain ⟨h1, h⟩ := prefNatLog t1 t2 _ _ h
      obtain ⟨h2, h⟩ := prefNatLog pi1 pi2 _ _ h
      obtain ⟨h3, h⟩ := prefNatLog pt1 pt2 _ _ h
      obtain ⟨h4, h⟩ := prefListLog prefEntryLog es1.toList es2.toList _ _ h
      obtain ⟨h5, h6⟩ := prefNatLog c1 c2 r s h
      have hes : es1 = es2 := Array.toList_inj.1 h4
      simp [h1, h2, h3, hes, h5, h6]
    | _ => simp [eMsgLog] at h
  | appendReply t1 s1 i1 =>
    cases b with
    | appendReply t2 s2 i2 =>
      cases s1 <;> cases s2 <;> simp [eMsgLog] at h ⊢ <;> exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩
    | _ => simp [eMsgLog] at h

theorem prefPacketLog : PrefLog ePacketLog := by
  intro a b r s h
  simp only [ePacketLog, List.append_assoc] at h
  obtain ⟨hsrc, h⟩ := prefNatLog a.src b.src _ _ h
  obtain ⟨hdst, h⟩ := prefNatLog a.dst b.dst _ _ h
  obtain ⟨hmsg, hr⟩ := prefMsgLog a.msg b.msg r s h
  obtain ⟨as, ad, am⟩ := a
  obtain ⟨bs, bd, bm⟩ := b
  simp_all

theorem prefNodeLog : PrefLog eNodeLog := by
  intro a b r s h
  obtain ⟨aid, apeers, aterm, avoted, alog, arole, acomp, aleader, ahead,
    avotes, anext, amatch⟩ := a
  obtain ⟨bid, bpeers, bterm, bvoted, blog, brole, bcomp, bleader, bhead,
    bvotes, bnext, bmatch⟩ := b
  simp only [eNodeLog, List.append_assoc] at h
  obtain ⟨h1, h⟩ := prefNatLog aid bid _ _ h
  obtain ⟨h2, h⟩ := prefListLog prefNatLog apeers bpeers _ _ h
  obtain ⟨h3, h⟩ := prefNatLog aterm bterm _ _ h
  obtain ⟨h4, h⟩ := prefOptLog prefNatLog avoted bvoted _ _ h
  obtain ⟨h5, h⟩ := prefListLog prefEntryLog alog.toList blog.toList _ _ h
  obtain ⟨h6, h⟩ := prefRoleLog arole brole _ _ h
  obtain ⟨h7, h⟩ := prefNatLog acomp bcomp _ _ h
  obtain ⟨h8, h⟩ := prefOptLog prefNatLog aleader bleader _ _ h
  obtain ⟨h9, h⟩ := prefBoolLog ahead bhead _ _ h
  obtain ⟨h10, h⟩ := prefListLog prefNatLog avotes bvotes _ _ h
  obtain ⟨h11, h⟩ := prefListLog (prefOptLog prefNatLog) anext bnext _ _ h
  obtain ⟨h12, h13⟩ := prefListLog (prefOptLog prefNatLog) amatch bmatch r s h
  have hlog : alog = blog := Array.toList_inj.1 h5
  simp [h1, h2, h3, h4, hlog, h6, h7, h8, h9, h10, h11, h12, h13]

/-- `keyLog` is injective on every state: the chained prefix-free field
encodings decode uniquely, fingerprints included. -/
theorem keyLog_inj {a b : St} (h : keyLog a = keyLog b) : a = b := by
  have h' : keyLog a ++ [] = keyLog b ++ [] := by simp [h]
  simp only [keyLog, List.append_assoc] at h'
  obtain ⟨hnh, h⟩ := prefNatLog a.nodesHash.toNat b.nodesHash.toNat _ _ h'
  obtain ⟨hsh, h⟩ := prefNatLog a.sentHash.toNat b.sentHash.toNat _ _ h
  obtain ⟨hnodes, h⟩ := prefListLog prefNodeLog a.nodes b.nodes _ _ h
  obtain ⟨hsent, h⟩ := prefListLog prefPacketLog a.sent b.sent _ _ h
  obtain ⟨htimeout, h⟩ := prefNatLog a.timeouts b.timeouts _ _ h
  obtain ⟨hheart, h⟩ := prefNatLog a.heartbeats b.heartbeats _ _ h
  obtain ⟨hrequest, h⟩ := prefNatLog a.requests b.requests _ _ h
  obtain ⟨hrestart, h⟩ := prefNatLog a.restarts b.restarts _ _ h
  obtain ⟨helec, h⟩ :=
    prefListLog (prefPairLog prefNatLog prefNatLog) a.elections b.elections _ _ h
  obtain ⟨hlapses, -⟩ := prefListLog prefStrLog a.lapses b.lapses [] [] h
  obtain ⟨anh, ash, an, as_, ato, ahe, arq, ars, ael, ala⟩ := a
  obtain ⟨bnh, bsh, bn, bs, bto, bhe, brq, brs, bel, bla⟩ := b
  simp only [] at hnh hsh hnodes hsent htimeout hheart hrequest hrestart helec hlapses
  simp [UInt64.toNat_inj.1 hnh, UInt64.toNat_inj.1 hsh, hnodes, hsent, htimeout,
    hheart, hrequest, hrestart, helec, hlapses]

/-! ## The tie-breaking key order on states -/

/-- The strict key order `canonLog`'s fold minimises (hashes, then
`keyLog`), without the distinctness guard. -/
def kltLog (a b : St) : Prop :=
  a.nodesHash < b.nodesHash ∨
  (a.nodesHash = b.nodesHash ∧ a.sentHash < b.sentHash) ∨
  (a.nodesHash = b.nodesHash ∧ a.sentHash = b.sentHash ∧ keyLog a < keyLog b)

/-- Equal keys. -/
def keqLog (a b : St) : Prop :=
  a.nodesHash = b.nodesHash ∧ a.sentHash = b.sentHash ∧ keyLog a = keyLog b

theorem kltLog_irrefl {a : St} (h : kltLog a a) : False := by
  simp only [kltLog] at h
  rcases h with h | h | h
  · exact UInt64.lt_irrefl _ h
  · exact UInt64.lt_irrefl _ h.2
  · exact Std.lt_irrefl h.2.2

theorem kltLog_trans {a b c : St} (h1 : kltLog a b) (h2 : kltLog b c) :
    kltLog a c := by
  rcases h1 with h | h | h <;> rcases h2 with h' | h' | h'
  · exact Or.inl (UInt64.lt_trans h h')
  · exact Or.inl (h'.1 ▸ h)
  · exact Or.inl (h'.1 ▸ h)
  · exact Or.inl (h.1.symm ▸ h')
  · exact Or.inr (Or.inl ⟨h.1.trans h'.1, UInt64.lt_trans h.2 h'.2⟩)
  · exact Or.inr (Or.inl ⟨h.1.trans h'.1, h'.2.1 ▸ h.2⟩)
  · exact Or.inl (h.1.symm ▸ h')
  · exact Or.inr (Or.inl ⟨h.1.trans h'.1, h.2.1.symm ▸ h'.2⟩)
  · exact Or.inr (Or.inr ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, Std.lt_trans h.2.2 h'.2.2⟩)

theorem kltLog_asymm {a b : St} (h1 : kltLog a b) (h2 : kltLog b a) : False := by
  rcases h1 with h | h | h <;> rcases h2 with h' | h' | h'
  · exact UInt64.lt_irrefl _ (UInt64.lt_trans h h')
  · exact UInt64.lt_irrefl _ (h'.1 ▸ h)
  · exact UInt64.lt_irrefl _ (h'.1 ▸ h)
  · exact UInt64.lt_irrefl _ (h.1 ▸ h')
  · exact UInt64.lt_irrefl _ (UInt64.lt_trans h.2 h'.2)
  · exact UInt64.lt_irrefl _ (h'.2.1 ▸ h.2)
  · exact UInt64.lt_irrefl _ (h.1 ▸ h')
  · exact UInt64.lt_irrefl _ (h.2.1 ▸ h'.2)
  · exact Std.lt_irrefl (Std.lt_trans h.2.2 h'.2.2)

theorem keqLog_symm {a b : St} (h : keqLog a b) : keqLog b a :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

theorem kltLog_of_keqLog_left {a b c : St} (h : keqLog a b) (h2 : kltLog b c) :
    kltLog a c := by
  simp only [kltLog] at h2 ⊢
  rcases h2 with h2 | h2 | h2
  · exact Or.inl (h.1.symm ▸ h2)
  · exact Or.inr (Or.inl ⟨h.1.trans h2.1, h.2.1.symm ▸ h2.2⟩)
  · exact Or.inr (Or.inr ⟨h.1.trans h2.1, h.2.1.trans h2.2.1, h.2.2.symm ▸ h2.2.2⟩)

theorem kltLog_of_keqLog_right {a b c : St} (h1 : kltLog a b) (h : keqLog b c) :
    kltLog a c := by
  simp only [kltLog] at h1 ⊢
  rcases h1 with h1 | h1 | h1
  · exact Or.inl (h.1 ▸ h1)
  · exact Or.inr (Or.inl ⟨h1.1.trans h.1, h.2.1 ▸ h1.2⟩)
  · exact Or.inr (Or.inr ⟨h1.1.trans h.1, h1.2.1.trans h.2.1, h.2.2 ▸ h1.2.2⟩)

theorem kltLog_trichotomy (a b : St) :
    kltLog a b ∨ keqLog a b ∨ kltLog b a := by
  rcases Std.lt_trichotomy a.nodesHash b.nodesHash with hh | hh | hh <;>
  rcases Std.lt_trichotomy a.sentHash b.sentHash with hs | hs | hs <;>
  rcases Std.lt_trichotomy (keyLog a) (keyLog b) with hk | hk | hk <;>
    simp only [kltLog, keqLog] <;>
    first
      | exact Or.inl (Or.inl hh)
      | exact Or.inl (Or.inr (Or.inl ⟨hh, hs⟩))
      | exact Or.inl (Or.inr (Or.inr ⟨hh, hs, hk⟩))
      | exact Or.inr (Or.inl ⟨hh, hs, hk⟩)
      | exact Or.inr (Or.inr (Or.inl hh))
      | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hh.symm, hs⟩)))
      | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hh.symm, hs.symm, hk⟩)))

/-- `canonLog`'s fold comparison, as a Bool. -/
def ltStLog (x b : St) : Bool :=
  x.nodesHash < b.nodesHash ||
    (x.nodesHash == b.nodesHash && x.sentHash < b.sentHash) ||
    (x.nodesHash == b.nodesHash && x.sentHash == b.sentHash && !(x == b) &&
      decide (keyLog x < keyLog b))

theorem ltStLog_eq_true_iff {x b : St} :
    ltStLog x b = true ↔ kltLog x b ∧ x ≠ b := by
  constructor
  · intro h
    simp only [ltStLog, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at h
    exact h.elim
      (fun h => h.elim
        (fun h => ⟨Or.inl h, fun he => by rw [he] at h; exact UInt64.lt_irrefl _ h⟩)
        (fun h => ⟨Or.inr (Or.inl h),
          fun he => by rw [he] at h; exact UInt64.lt_irrefl _ h.2⟩))
      (fun h => ⟨Or.inr (Or.inr ⟨h.1.1.1, h.1.1.2, h.2⟩),
        fun he => by rw [he] at h; exact Std.lt_irrefl h.2⟩)
  · rintro ⟨h, hab⟩
    simp only [kltLog] at h
    simp only [ltStLog, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq]
    rcases h with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · refine Or.inr ⟨⟨⟨h.1, h.2.1⟩, ?_⟩, h.2.2⟩
      cases hb3 : (x == b) <;> simp_all [beq_iff_eq]

theorem ltStLog_self (x : St) : ltStLog x x = false := by
  simp [ltStLog]

/-- One fold step of `canonLog`'s minimisation. -/
def stepStLog (b x : St) : St := if ltStLog x b then x else b

theorem foldl_stepStLog_min : ∀ (l : List St) (b : St),
    l.foldl stepStLog b ∈ b :: l ∧
    ∀ x ∈ b :: l, ¬kltLog x (l.foldl stepStLog b) ∨ l.foldl stepStLog b = x := by
  intro l
  induction l with
  | nil =>
    intro b
    refine ⟨List.mem_cons_self, ?_⟩
    intro x hx
    rw [List.mem_singleton] at hx
    subst hx
    exact Or.inr rfl
  | cons x xs ih =>
    intro b
    have hstep_or : stepStLog b x = x ∨ stepStLog b x = b := by
      unfold stepStLog
      by_cases h : ltStLog x b = true <;> simp [h]
    obtain ⟨hmem, hmin⟩ := ih (stepStLog b x)
    simp only [List.foldl_cons]
    refine ⟨?_, ?_⟩
    · rcases List.mem_cons.mp hmem with h | h
      · rw [h]
        rcases hstep_or with hs | hs
        · rw [hs]; exact List.mem_cons_of_mem b List.mem_cons_self
        · rw [hs]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem b (List.mem_cons_of_mem x h)
    · intro y hy
      rcases List.mem_cons.mp hy with hby | hy
      · rw [hby]
        -- y = b
        rcases List.mem_cons.mp hmem with hfold | hfold
        · -- fold = step
          rw [hfold]
          rcases hstep_or with hs | hs
          · rw [hs]
            by_cases hlt : ltStLog x b = true
            · left
              exact fun hk => kltLog_asymm hk (ltStLog_eq_true_iff.mp hlt).1
            · right
              have hf : ltStLog x b = false := bool_eq_false_of_not hlt
              have hsb : stepStLog b x = b := by unfold stepStLog; simp [hf]
              rw [hs] at hsb
              exact hsb
          · rw [hs]
            exact Or.inr rfl
        · -- fold ∈ xs
          rcases hstep_or with hs | hs
          · have hmin_step := hmin x (by rw [hs]; exact List.mem_cons_self)
            by_cases hlt : ltStLog x b = true
            · left
              intro hkb
              have hklt : kltLog x b := (ltStLog_eq_true_iff.mp hlt).1
              rcases hmin_step with hnx | hfx
              · rcases kltLog_trichotomy x (xs.foldl stepStLog (stepStLog b x)) with
                  h1 | h1 | h1
                · exact hnx h1
                · exact kltLog_asymm (kltLog_of_keqLog_right hkb (keqLog_symm h1)) hklt
                · exact kltLog_asymm (kltLog_trans hkb h1) hklt
              · exact kltLog_asymm (hfx ▸ hkb) hklt
            · have hf : ltStLog x b = false := bool_eq_false_of_not hlt
              have hsb : stepStLog b x = b := by unfold stepStLog; simp [hf]
              rw [hs] at hsb
              subst hsb
              exact hmin_step
          · have hmin_b := hmin (stepStLog b x) (List.mem_cons_self)
            rw [hs] at hmin_b
            rw [hs]
            exact hmin_b
      · rcases List.mem_cons.mp hy with hxy | hy
        · rw [hxy]
          -- y = x
          cases hb2 : ltStLog x b with
          | true =>
            have hsx : stepStLog b x = x := by unfold stepStLog; simp [hb2]
            exact hmin x (by rw [hsx]; exact List.mem_cons_self)
          | false =>
            have hsb : stepStLog b x = b := by unfold stepStLog; simp [hb2]
            rcases hmin (stepStLog b x) (List.mem_cons_self) with hb1 | hb1
            · rw [hsb] at hb1
              rw [hsb]
              left
              intro hkx
              rcases kltLog_trichotomy (xs.foldl stepStLog b) b with
                h1 | h1 | h1
              · have hkxb : kltLog x b := kltLog_trans hkx h1
                have hxne : x ≠ b := by
                  intro he
                  rw [he] at hkx
                  exact hb1 hkx
                have hcontra := (ltStLog_eq_true_iff.mpr ⟨hkxb, hxne⟩)
                rw [hb2] at hcontra
                exact Bool.false_ne_true hcontra
              · have hkxb : kltLog x b := kltLog_of_keqLog_right hkx h1
                have hxne : x ≠ b := by
                  intro he
                  rw [he] at hkx
                  exact hb1 hkx
                have hcontra := (ltStLog_eq_true_iff.mpr ⟨hkxb, hxne⟩)
                rw [hb2] at hcontra
                exact Bool.false_ne_true hcontra
              · exact hb1 h1
            · by_cases he : x = b
              · right
                rw [hb1, he]
                simp [stepStLog, ltStLog_self]
              · left
                intro hkx
                have hFb : xs.foldl stepStLog (stepStLog b x) = b := hb1.trans hsb
                rw [hFb] at hkx
                have hcontra := (ltStLog_eq_true_iff.mpr ⟨hkx, he⟩)
                rw [hb2] at hcontra
                exact Bool.false_ne_true hcontra
        · exact hmin y (List.mem_cons_of_mem _ hy)

/-! ## `canonLog` picks the least orbit image -/

/-- (Injectivity of the tie-break key is `keyLog_inj` above, proved
for every state; no hypothesis is carried here.) -/

theorem getElem?_eq_some_imgLog {ρ : List Nat} (hρ : ρ ∈ groupLog cfgLog)
    {k : Nat} (hk : k < 3) : ρ[k]? = some (imgLog ρ k) := by
  rw [List.getElem?_eq_some_iff]
  have hlen : k < ρ.length := by rw [group_length hρ]; exact hk
  refine ⟨hlen, ?_⟩
  have hget : ρ[k]? = some (ρ[k]'hlen) := List.getElem?_eq_getElem hlen
  simp only [imgLog, List.getD_eq_getElem?_getD, hget, Option.getD_some]

theorem permComp_injective {π σ₁ σ₂ : List Nat} (hπ : π ∈ groupLog cfgLog)
    (h1 : σ₁ ∈ groupLog cfgLog) (h2 : σ₂ ∈ groupLog cfgLog)
    (heq : permComp π σ₁ = permComp π σ₂) : σ₁ = σ₂ := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k < 3
  · have hmem1 : (permComp π σ₁)[preLog π k]? = some (imgLog σ₁ k) := by
      simp [permComp, List.getElem?_map, List.getElem?_range, preLog_lt3 hπ hk,
        imgLog_preLog hπ hk]
    have hmem2 : (permComp π σ₂)[preLog π k]? = some (imgLog σ₂ k) := by
      simp [permComp, List.getElem?_map, List.getElem?_range, preLog_lt3 hπ hk,
        imgLog_preLog hπ hk]
    rw [heq] at hmem1
    rw [hmem2] at hmem1
    have himg : imgLog σ₁ k = imgLog σ₂ k := (Option.some.inj hmem1).symm
    rw [getElem?_eq_some_imgLog h1 hk, getElem?_eq_some_imgLog h2 hk, himg]
  · rw [List.getElem?_eq_none_iff.mpr (by rw [group_length h1]; omega),
      List.getElem?_eq_none_iff.mpr (by rw [group_length h2]; omega)]

theorem permComp_perm {π : List Nat} (hπ : π ∈ groupLog cfgLog) :
    List.Perm ((groupLog cfgLog).map (permComp π)) (groupLog cfgLog) := by
  have hnd : (groupLog cfgLog).Nodup := by
    rw [groupLog_cfgLog_eq]; decide
  have hndmap : ∀ {l : List (List Nat)}, l.Nodup →
      (∀ x ∈ l, x ∈ groupLog cfgLog) → (l.map (permComp π)).Nodup := by
    intro l
    induction l with
    | nil => intro _ _; simp
    | cons a l ih =>
      intro hndl hall
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih (List.nodup_cons.mp hndl).2
        (fun x hx => hall x (List.mem_cons_of_mem a hx))⟩
      intro hmem
      rw [List.mem_map] at hmem
      obtain ⟨b, hb, hbeq⟩ := hmem
      have hba : b = a :=
        permComp_injective hπ (hall b (List.mem_cons_of_mem a hb))
          (hall a List.mem_cons_self) hbeq
      subst hba
      exact (List.nodup_cons.mp hndl).1 hb
  refine (List.perm_ext_iff_of_nodup ?_ hnd).mpr ?_
  · exact hndmap hnd (fun x hx => hx)
  · intro ρ
    constructor
    · intro hρ
      rw [List.mem_map] at hρ
      obtain ⟨σ, hσ, rfl⟩ := hρ
      exact permComp_mem_group hπ hσ
    · intro hρ
      obtain ⟨σ₀, hσ₀, h_id⟩ := permComp_inv_exists hπ
      refine List.mem_map.mpr ⟨permComp σ₀ ρ, permComp_mem_group hσ₀ hρ, ?_⟩
      apply List.ext_getElem?
      intro k
      by_cases hk : k < 3
      · have himg : imgLog σ₀ (imgLog π k) = k := by
          have e1 : (permComp π σ₀)[k]? = some (imgLog σ₀ (imgLog π k)) := by
            simp [permComp, List.getElem?_map, List.getElem?_range, hk]
          have e2 : ([0, 1, 2] : List Nat)[k]? = some k := by
            rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> rfl
          rw [h_id, e2] at e1
          exact (Option.some.inj e1).symm
        calc (permComp π (permComp σ₀ ρ))[k]?
            = some (imgLog (permComp σ₀ ρ) (imgLog π k)) := by
              simp [permComp, List.getElem?_map, List.getElem?_range, hk]
          _ = some (imgLog ρ k) := by
              rw [imgLog_permComp hσ₀ hρ, himg]
          _ = ρ[k]? := (getElem?_eq_some_imgLog hρ hk).symm
      · have e1 : (permComp π (permComp σ₀ ρ))[k]? = none :=
          List.getElem?_eq_none_iff.mpr (by rw [group_length (permComp_mem_group hπ (permComp_mem_group hσ₀ hρ))]; omega)
        have e2 : ρ[k]? = none :=
          List.getElem?_eq_none_iff.mpr (by rw [group_length hρ]; omega)
        rw [e1, e2]

theorem canonLog_eq_fold {gs : List (List Nat)} {s : St} {c : St} {rest : List St}
    (h : gs.map (mapStLog · s) = c :: rest) :
    canonLog gs s = rest.foldl stepStLog c := by
  simp only [canonLog, h]
  rfl

theorem canonLog_mem_images {s : St} :
    canonLog (groupLog cfgLog) s ∈ (groupLog cfgLog).map (mapStLog · s) ∧
    ∀ x ∈ (groupLog cfgLog).map (mapStLog · s),
      ¬kltLog x (canonLog (groupLog cfgLog) s) ∨
        x = canonLog (groupLog cfgLog) s := by
  have hne : (groupLog cfgLog).map (mapStLog · s) ≠ [] := by
    rw [groupLog_cfgLog_eq]
    simp
  obtain ⟨c, rest, hc⟩ := List.exists_cons_of_ne_nil hne
  rw [canonLog_eq_fold hc, hc]
  refine ⟨(foldl_stepStLog_min rest c).1, ?_⟩
  intro x hx
  rcases (foldl_stepStLog_min rest c).2 x hx with h1 | h1
  · exact Or.inl h1
  · exact Or.inr h1.symm

theorem canonLog_eq_of_rel {s : St} (hGood : raftLogGood s)
    {π : List Nat} (hπ : π ∈ groupLog cfgLog) :
    canonLog (groupLog cfgLog) (mapStLog π s) = canonLog (groupLog cfgLog) s := by
  have hGood_t : raftLogGood (mapStLog π s) := raftLogGood_mapStLog hπ hGood
  obtain ⟨hmem_s, hmin_s⟩ := canonLog_mem_images (s := s)
  obtain ⟨hmem_t, hmin_t⟩ := canonLog_mem_images (s := mapStLog π s)
  have hperm : List.Perm ((groupLog cfgLog).map (mapStLog · (mapStLog π s)))
      ((groupLog cfgLog).map (mapStLog · s)) := by
    have hmap_eq : (groupLog cfgLog).map (mapStLog · (mapStLog π s)) =
        ((groupLog cfgLog).map (permComp π)).map (mapStLog · s) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro σ hσ
      exact mapStLog_comp_good hπ hσ hGood
    rw [hmap_eq]
    exact List.Perm.map _ (permComp_perm hπ)
  have hms_mem_t : canonLog (groupLog cfgLog) s ∈
      (groupLog cfgLog).map (mapStLog · (mapStLog π s)) :=
    hperm.mem_iff.mpr hmem_s
  have hmt_mem_s : canonLog (groupLog cfgLog) (mapStLog π s) ∈
      (groupLog cfgLog).map (mapStLog · s) :=
    hperm.mem_iff.mp hmem_t
  rcases kltLog_trichotomy (canonLog (groupLog cfgLog) s)
      (canonLog (groupLog cfgLog) (mapStLog π s)) with h | h | h
  · rcases hmin_t _ hms_mem_t with h1 | h1
    · exact absurd h h1
    · exact h1.symm
  · exact (keyLog_inj h.2.2).symm
  · rcases hmin_s _ hmt_mem_s with h1 | h1
    · exact absurd h h1
    · exact h1


/-! ## `canonLogFast`: the fingerprint-first canonical representative

`canonLogFast` (in `Examples.RaftLogMachine`) picks the same least
image as `canonLog` on well-formed states, but decides most
candidates by their fingerprint pair alone and builds only
fingerprint-winning images. This section proves the fingerprints
equal the built images' `mkSt` sums and that the two folds agree. -/

/-- The renamed nodes' `mkSt` fold is definitionally
`fpNodesLog`. -/
theorem nodesHash_mapStLog (π : List Nat) (s : St) :
    (mapStLog π s).nodesHash = fpNodesLog π s := rfl

/-- A map injective on a nodup list's elements is nodup. -/
theorem nodup_map_on_log {α β : Type} (f : α → β) (l : List α) (hl : l.Nodup)
    (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hne, hxs⟩ := List.nodup_cons.1 hl
    simp only [List.map_cons, List.nodup_cons]
    constructor
    · intro hmem
      simp only [List.mem_map] at hmem
      obtain ⟨y, hy, hxy⟩ := hmem
      have hxy' : x = y := hinj x (List.mem_cons_self) y (List.mem_cons_of_mem x hy) hxy.symm
      exact hne (hxy' ▸ hy)
    · exact ih hxs (fun a ha b hb hab =>
        hinj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb) hab)

/-- On a well-formed state the renamed packet list is duplicate-free:
the sent list is canonical (hence nodup) and renaming is injective. -/
theorem nodup_map_sent {π : List Nat} (hπ : π ∈ groupLog cfgLog)
    {s : St} (hGood : raftLogGood s) :
    (s.sent.map (mapPacketLog π)).Nodup := by
  obtain ⟨-, -, -, -, hsent_canon, -, -, -, -, -, -, -, -⟩ := hGood
  have hnd : s.sent.Nodup := by
    rw [hsent_canon]
    exact nodup_sortPacketsLog s.sent
  exact nodup_map_on_log _ _ hnd (fun x _ y _ hxy =>
    mapPacketLog_injective hπ hxy)

/-- Sorting a duplicate-free packet list permutes it. -/
theorem sortPacketsLog_perm_of_nodup {l : List Packet} (hl : l.Nodup) :
    (sortPacketsLog l).Perm l := by
  have hnd : (l.mergeSort packetLeLog).Nodup :=
    (List.mergeSort_perm l packetLeLog).nodup_iff.2 hl
  have heq : sortPacketsLog (l.mergeSort packetLeLog) = l.mergeSort packetLeLog :=
    sortPacketsLog_of_nodup_pairwise hnd (pairwise_mergeSort_packetLeLog l)
  have hmem : sortPacketsLog l = sortPacketsLog (l.mergeSort packetLeLog) := by
    apply sortPacketsLog_eq_of_mem_iff
    intro x
    exact Iff.symm (List.mergeSort_perm l packetLeLog).mem_iff
  rw [hmem, heq]
  exact List.mergeSort_perm l packetLeLog

/-- The packet-hash sum is permutation-invariant, at any starting
accumulator. -/
theorem foldl_hash_perm {l₁ l₂ : List Packet} (h : l₁.Perm l₂) :
    ∀ init : UInt64, l₁.foldl (fun h p => h + hash p) init =
      l₂.foldl (fun h p => h + hash p) init := by
  induction h with
  | nil => intro init; rfl
  | cons a _ ih => intro init; exact ih (init + hash a)
  | @swap a b l =>
    intro init
    have key : ∀ x y z : UInt64, x + y + z = x + z + y := by
      intro x y z
      rw [UInt64.add_assoc, UInt64.add_comm y z, ← UInt64.add_assoc]
    show l.foldl (fun h p => h + hash p) (init + hash b + hash a) =
      l.foldl (fun h p => h + hash p) (init + hash a + hash b)
    exact congrArg (fun acc => l.foldl (fun h p => h + hash p) acc) (key init (hash b) (hash a))
  | trans _ _ ih1 ih2 => intro init; exact (ih1 init).trans (ih2 init)

/-- On a well-formed state, the `sentHash` fingerprint (the sum over
renamed packets in original order) is the built image's `sentHash`
(the sum over the sorted, deduplicated list). -/
theorem sentHash_mapStLog {π : List Nat} (hπ : π ∈ groupLog cfgLog)
    {s : St} (hGood : raftLogGood s) :
    (mapStLog π s).sentHash = fpSentLog π s := by
  have hperm := sortPacketsLog_perm_of_nodup (nodup_map_sent hπ hGood)
  show (sortPacketsLog (s.sent.map (mapPacketLog π))).foldl (fun h p => h + hash p) 0 =
    (s.sent.map (mapPacketLog π)).foldl (fun h p => h + hash p) 0
  exact foldl_hash_perm hperm 0

/-- The fingerprint pair of a renamed well-formed state is the built
image's hash pair. -/
theorem fpPairLog_mapStLog {π : List Nat} (hπ : π ∈ groupLog cfgLog)
    {s : St} (hGood : raftLogGood s) :
    fpPairLog π s = ((mapStLog π s).nodesHash, (mapStLog π s).sentHash) := by
  rw [Prod.mk.injEq]
  exact ⟨(nodesHash_mapStLog π s).symm, (sentHash_mapStLog hπ hGood).symm⟩


/-- The fast fold and the slow fold agree, step by step, once their
accumulators' fingerprints and images agree: a fingerprint loser is
kept by both folds, a fingerprint winner is taken by both, and on a
fingerprint tie both folds apply the same `keyLog` tie-break. -/
theorem canonLogFast_foldl_eq {s : St} (hGood : raftLogGood s) :
    ∀ (rest : List (List Nat)) (accF : (UInt64 × UInt64) × St) (accS : St),
      (∀ π ∈ rest, π ∈ groupLog cfgLog) →
      accF.1 = (accS.nodesHash, accS.sentHash) → accF.2 = accS →
      (rest.foldl (canonStepLogFast s) accF).2 =
        rest.foldl (fun b π => stepStLog b (mapStLog π s)) accS := by
  intro rest
  induction rest with
  | nil =>
    intro accF accS _ _ h2
    exact h2
  | cons π rest ih =>
    intro accF accS hall hacc1 hacc2
    have hπ : π ∈ groupLog cfgLog := hall π List.mem_cons_self
    have hall' : ∀ σ ∈ rest, σ ∈ groupLog cfgLog :=
      fun σ hσ => hall σ (List.mem_cons_of_mem π hσ)
    have hfp : fpPairLog π s =
        ((mapStLog π s).nodesHash, (mapStLog π s).sentHash) :=
      fpPairLog_mapStLog hπ hGood
    have hf1 : (fpPairLog π s).1 = (mapStLog π s).nodesHash :=
      congrArg Prod.fst hfp
    have hf2 : (fpPairLog π s).2 = (mapStLog π s).sentHash :=
      congrArg Prod.snd hfp
    have ha1 : accF.1.1 = accS.nodesHash := congrArg Prod.fst hacc1
    have ha2 : accF.1.2 = accS.sentHash := congrArg Prod.snd hacc1
    show (rest.foldl (canonStepLogFast s) (canonStepLogFast s accF π)).2 =
      rest.foldl (fun b π => stepStLog b (mapStLog π s)) (stepStLog accS (mapStLog π s))
    by_cases hlt : fpLtLog (fpPairLog π s) accF.1 = true
    · -- Fingerprint winner: both folds take the image.
      have hklt : kltLog (mapStLog π s) accS := by
        simp only [fpLtLog, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
          beq_iff_eq] at hlt
        rcases hlt with h | h
        · rw [hf1, ha1] at h
          exact Or.inl h
        · rw [hf1, hf2, ha1, ha2] at h
          exact Or.inr (Or.inl h)
      have hne : mapStLog π s ≠ accS := by
        intro heq
        rw [heq] at hklt
        exact kltLog_irrefl hklt
      have hstep : stepStLog accS (mapStLog π s) = mapStLog π s := by
        simp only [stepStLog, (ltStLog_eq_true_iff).mpr ⟨hklt, hne⟩, if_true]
      have hfast : canonStepLogFast s accF π =
          (fpPairLog π s, mapStLog π s) := by
        simp only [canonStepLogFast, hlt, if_true]
      rw [hfast, hstep]
      exact ih (fpPairLog π s, mapStLog π s) (mapStLog π s) hall' hfp rfl
    · have hltF : fpLtLog (fpPairLog π s) accF.1 = false := by
        cases h : fpLtLog (fpPairLog π s) accF.1 with
        | false => rfl
        | true => exact absurd h hlt
      by_cases heqB : ((fpPairLog π s).1 == accF.1.1 &&
          (fpPairLog π s).2 == accF.1.2) = true
      · -- Fingerprint tie: both folds apply the keyLog tie-break.
        have heq := heqB
        simp only [Bool.and_eq_true, beq_iff_eq] at heq
        have hnh : (mapStLog π s).nodesHash = accS.nodesHash := by
          rw [← hf1, ← ha1]; exact heq.1
        have hsh : (mapStLog π s).sentHash = accS.sentHash := by
          rw [← hf2, ← ha2]; exact heq.2
        have hltS : ltStLog (mapStLog π s) accS =
            (!(mapStLog π s == accS) && decide (keyLog (mapStLog π s) < keyLog accS)) := by
          simp [ltStLog, hnh, hsh]
        by_cases hkey : (!(mapStLog π s == accS) &&
            decide (keyLog (mapStLog π s) < keyLog accS)) = true
        · have hkeyF : (!(mapStLog π s == accS) &&
              decide (keyLog (mapStLog π s) < keyLog accS)) = true := hkey
          have hstep : stepStLog accS (mapStLog π s) = mapStLog π s := by
            simp only [stepStLog, hltS, hkeyF, if_true]
          have hfast : canonStepLogFast s accF π =
              (fpPairLog π s, mapStLog π s) := by
            have hkeyA : (!(mapStLog π s == accF.2) &&
                decide (keyLog (mapStLog π s) < keyLog accF.2)) = true := by
              rw [hacc2]; exact hkeyF
            simp only [canonStepLogFast, hltF, Bool.false_eq_true, if_false, heqB, if_true, hkeyA]
          rw [hfast, hstep]
          exact ih (fpPairLog π s, mapStLog π s) (mapStLog π s) hall' hfp rfl
        · have hkeyF : (!(mapStLog π s == accS) &&
              decide (keyLog (mapStLog π s) < keyLog accS)) = false := by
            cases h : (!(mapStLog π s == accS) &&
                decide (keyLog (mapStLog π s) < keyLog accS)) with
            | false => rfl
            | true => exact absurd h hkey
          have hstep : stepStLog accS (mapStLog π s) = accS := by
            simp only [stepStLog, hltS, hkeyF, Bool.false_eq_true, if_false]
          have hfast : canonStepLogFast s accF π = accF := by
            have hkeyA : (!(mapStLog π s == accF.2) &&
                decide (keyLog (mapStLog π s) < keyLog accF.2)) = false := by
              rw [hacc2]; exact hkeyF
            simp only [canonStepLogFast, hltF, Bool.false_eq_true, if_false, heqB, if_true, hkeyA, if_false]
          rw [hfast, hstep]
          exact ih accF accS hall' hacc1 hacc2
      · -- Fingerprint loser: both folds keep the incumbent.
        have heqF : ((fpPairLog π s).1 == accF.1.1 &&
            (fpPairLog π s).2 == accF.1.2) = false := by
          cases h : ((fpPairLog π s).1 == accF.1.1 &&
              (fpPairLog π s).2 == accF.1.2) with
          | false => rfl
          | true => exact absurd h heqB
        have hnotklt : ¬kltLog (mapStLog π s) accS := by
          intro hk
          simp only [kltLog] at hk
          rcases hk with h | h | h
          · have hcontra : fpLtLog (fpPairLog π s) accF.1 = true := by
              simp [fpLtLog, hf1, ha1, h]
            rw [hcontra] at hltF
            exact Bool.noConfusion hltF
          · have hcontra : fpLtLog (fpPairLog π s) accF.1 = true := by
              simp [fpLtLog, hf1, hf2, ha1, ha2, h]
            rw [hcontra] at hltF
            exact Bool.noConfusion hltF
          · have hcontra : ((fpPairLog π s).1 == accF.1.1 &&
                (fpPairLog π s).2 == accF.1.2) = true := by
              simp [hf1, hf2, ha1, ha2, h.1, h.2.1]
            rw [hcontra] at heqF
            exact Bool.noConfusion heqF
        have hstep : stepStLog accS (mapStLog π s) = accS := by
          have hltS : ltStLog (mapStLog π s) accS = false := by
            cases hcs : ltStLog (mapStLog π s) accS with
            | false => rfl
            | true =>
              exact absurd ((ltStLog_eq_true_iff).mp hcs).1 hnotklt
          simp only [stepStLog, hltS, Bool.false_eq_true, if_false]
        have hfast : canonStepLogFast s accF π = accF := by
          simp only [canonStepLogFast, hltF, Bool.false_eq_true, if_false, heqF]
        rw [hfast, hstep]
        exact ih accF accS hall' hacc1 hacc2

/-- `canonLogFast` is `canonLog` on well-formed states: both folds
start at the identity image and agree by
`canonLogFast_foldl_eq`. -/
theorem canonLogFast_eq {s : St} (hGood : raftLogGood s) :
    canonLogFast (groupLog cfgLog) s = canonLog (groupLog cfgLog) s := by
  obtain ⟨π0, rest, hgs⟩ : ∃ π0 rest, groupLog cfgLog = π0 :: rest :=
    ⟨[0, 1, 2], (groupLog cfgLog).tail, by rw [groupLog_cfgLog_eq]; rfl⟩
  have hπ0 : π0 ∈ groupLog cfgLog := by
    rw [hgs]; exact List.mem_cons_self
  have hrest : ∀ π ∈ rest, π ∈ groupLog cfgLog := by
    intro π hπ
    rw [hgs]
    exact List.mem_cons_of_mem π0 hπ
  have hmap : (π0 :: rest).map (mapStLog · s) =
      mapStLog π0 s :: (rest.map (mapStLog · s)) := rfl
  rw [hgs, canonLog_eq_fold hmap, List.foldl_map]
  exact canonLogFast_foldl_eq hGood rest _ _ hrest
    (fpPairLog_mapStLog hπ0 hGood) rfl

/-! ## The symmetry theorem and its end-to-end consequence -/

/-- The orbit relation on well-formed states: `t` is a renaming of `s`. -/
def raftOrbitRel (s t : St) : Prop :=
  raftLogGood s ∧ ∃ π ∈ groupLog cfgLog, t = mapStLog π s

def raftLog_isSymmetryOn :
    raftLog.IsSymmetryOn raftLogGood (canonLog (groupLog cfgLog)) where
  rel := raftOrbitRel
  good_rel := by
    rintro s t ⟨hGood, π, hπ, rfl⟩
    exact ⟨hGood, raftLogGood_mapStLog hπ hGood⟩
  rel_symm := by
    rintro s t ⟨hGood, π, hπ, rfl⟩
    obtain ⟨σ, hσ, hcomp⟩ := permComp_inv_exists hπ
    refine ⟨raftLogGood_mapStLog hπ hGood, σ, hσ, ?_⟩
    rw [mapStLog_comp_good hπ hσ hGood, hcomp]
    exact (mapStLog_id_good hGood).symm
  canon_rel := by
    intro s hGood
    refine ⟨hGood, ?_⟩
    obtain ⟨ρ, hρ, hρeq⟩ := List.mem_map.mp (canonLog_mem_images (s := s)).1
    exact ⟨ρ, hρ, hρeq.symm⟩
  canon_eq := by
    rintro s t ⟨hGood, π, hπ, rfl⟩
    exact (canonLog_eq_of_rel hGood hπ).symm
  inv_iff := by
    rintro s t ⟨hGood, π, hπ, rfl⟩
    rw [← raftLog.invariantsHold_eq_true, ← raftLog.invariantsHold_eq_true,
      mapStLog_invariantsHold hπ hGood]
  settled_eq := by
    rintro s t ⟨hGood, π, hπ, rfl⟩
    rfl
  sim := by
    rintro s t s' i ⟨hGood, π, hπ, rfl⟩ hi hstep
    have hstep' : stepLog cfgLog Examples.Raft.step s i = some s' := hstep
    have hGood' : raftLogGood s' := raftLogGood_step hGood hi hstep
    refine ⟨mapEvLog π i, mapEvLog_mem_inputsLog hπ hi, mapStLog π s', ?_,
      ⟨hGood', π, hπ, rfl⟩⟩
    have hcomm := stepLog_mapStLog_comm hπ hGood hi
    show stepLog cfgLog Examples.Raft.step (mapStLog π s) (mapEvLog π i) =
      some (mapStLog π s')
    rw [hcomm, hstep']
    rfl
  good_init := raftLogGood_init
  good_step := fun hGood hi hstep => raftLogGood_step hGood hi hstep

/-- `canonLogFast` is a symmetry on well-formed states too: it agrees
with `canonLog` there (`canonLogFast_eq`), and every other obligation
matches `raftLog_isSymmetryOn` without mentioning `canon`. This is
the proof `raftLog` names in `provedSymmetry`, for the
fingerprint-first `canon` the search actually uses. -/
def raftLog_isSymmetryOnFast :
    raftLog.IsSymmetryOn raftLogGood (canonLogFast (groupLog cfgLog)) :=
  raftLog_isSymmetryOn.of_canon_eq_on_good (m := raftLog) (fun s hs => canonLogFast_eq hs)

/-- The symmetry-reduced search's certificate, checked by
`decide` (compiler-trusted, as in `Examples.PaxosSymmetric`). -/
theorem raftLog_certified :
    raftLog.certifiedBy (canonLog (groupLog cfgLog)) = true := by
  native_decide

/-- End to end: from the symmetry-reduced search's certificate
(`certifiedBy`, as re-checked by `leanto check`), every reachable
state of the unreduced `raftLog` satisfies every invariant, with no
assumption beyond the certificate; in particular there is no
runtime-audit (`symAudit`) assumption and no key-injectivity
hypothesis. -/
theorem raftLog_allInvariants_of_certified
    (hcert : raftLog.certifiedBy (canonLog (groupLog cfgLog)) = true) :
    ∀ {s : St}, raftLog.Reachable s → raftLog.AllInvariants s :=
  fun hs => raftLog.invariant_of_certifiedBy_on
    raftLog_isSymmetryOn hcert hs

/-- Every reachable state of the unreduced `raftLog` satisfies every
invariant, from the checked certificate above and the symmetry proof
(`raftLog_isSymmetryOn`, unconditional: `keyLog_inj`). -/
theorem raftLog_allInvariants :
    ∀ {s : St}, raftLog.Reachable s → raftLog.AllInvariants s :=
  raftLog_allInvariants_of_certified raftLog_certified

end Examples.RaftLogSymmetry
