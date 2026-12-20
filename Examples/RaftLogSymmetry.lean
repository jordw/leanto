import Leanto
import Examples.RaftLogMachine
import Examples.RaftMachineFaithful

/-!
# Raft log symmetry on well-formed states

Proved symmetry for `raftLog` (`Examples.RaftLogMachine`): with
`raftLogGood` below, `canonLog (groupLog cfgLog)` is a
`Machine.IsSymmetryOn` for `raftLog`, conditional on the named lemma
`packetPrettyInj` (see its docstring: `Std.Format.be` is a private partial
definition, so pretty-printing injectivity on variable packet lists is not
kernel-provable).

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

end Examples.RaftLogSymmetry
