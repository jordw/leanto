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


/-! ## The node permutations of `cfgLog` -/

theorem groupLog_cfgLog_eq : groupLog cfgLog =
    [[0, 1, 2], [1, 0, 2], [1, 2, 0], [0, 2, 1], [2, 0, 1], [2, 1, 0]] := by
  native_decide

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
    native_decide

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
  rcases group_cases hπ with rfl | rfl | rfl | rfl | rfl | rfl <;> native_decide

theorem permComp_id_right {π : List Nat} (hπ : π ∈ groupLog cfgLog) :
    permComp π [0, 1, 2] = π := by
  rcases group_cases hπ with rfl | rfl | rfl | rfl | rfl | rfl <;> native_decide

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
    simp [renNode, hpeers] <;> native_decide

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
    simp [mapNodeLog, hpeers] <;> native_decide

end Examples.RaftLogSymmetry
