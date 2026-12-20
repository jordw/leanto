import Examples.RaftMachine
import Examples.CanonSim

/-!
# The canonical Raft machine against the explorer's

What is proved here about `Examples.RaftMachine` and what is not.

Proved (no `sorry`, core Lean only):

* `stepSt_isSome_iff`, `stepSt_of_enabled`: an input is enabled at a
  canonical state exactly when the explorer lists it at `toExplore` of that
  state, and then the machine's step is `ofExplore` of the explorer's own
  `step` on that state (plus the ghost `lapses`);
* `toExplore_ofExplore_beq_of_nodes`: `toExplore (ofExplore s) == s` under
  the explorer's `BEq`, given duplicate-free `sent` and `elections` with the
  maintained hash sum, and that the reconstructed nodes are `==` to `s`'s
  (everything but the nodes is proved; `canonElections_eq_of_mem_iff` and
  the sorted-canonical-form lemmas of `Examples.CanonSim` are what make the
  `sent`/`elections` halves work);
* `reachable_iff`: if at every explorer-reachable state the machine's step
  is `ofExplore` of the explorer's step and enabledness agrees
  (`Faithful`), the machine's reachable states are exactly `ofExplore` of
  the explorer's.

Not proved, only checked (`tests/machine/canon.sh`, on every reachable
state): the nodes. Blocked on

1. `nodeOfC (cnodeOf n) == n`, i.e. `peerMap n (mapOfPeers n.peers
   (peerMap n m)) = peerMap n m` for the AVL maps: needs lookup-after-insert
   lemmas for `Leanto.Map` (`Leanto/Small/Lib.lean` has only key-membership
   and sortedness lemmas), and that `peerMap` reads only `get?`;
2. the step congruence (`Examples.Raft.step` run on the rebuilt maps gives
   `peerMap`-equal nodes): needs a proof that the protocol reads the
   per-peer maps only through `get?`/`getD` and writes them only through
   `insert`;
3. well-formedness of reachable explorer states (`sentHash`/`nodesHash`
   the sums they are maintained as, `sent`/`elections` duplicate-free):
   proved for Paxos (`explReach_wf`), the same bookkeeping for Raft's
   `setNode` (with its `elections` ghost) is not done here;
4. `packetKey` injectivity (the Raft `msgKey` has a variable-length
   `flatMap` of entries in the middle of the key), needed for
   `ofExplore` respecting `==`;
5. `hlapse`/`henabled`/`hin` as for Paxos.
-/

namespace Examples.RaftMachine
open Leanto Examples.Raft Examples.Explore.Raft

deriving instance ReflBEq for Examples.Raft.Entry
deriving instance LawfulBEq for Examples.Raft.Entry
deriving instance ReflBEq for Examples.Raft.Msg
deriving instance LawfulBEq for Examples.Raft.Msg
deriving instance ReflBEq for Examples.Raft.Packet
deriving instance LawfulBEq for Examples.Raft.Packet
deriving instance ReflBEq for Ev
deriving instance LawfulBEq for Ev

/-- The explorer's model of the machine's bounds. -/
abbrev ExplReach := Examples.CanonSim.ExplReach (State.init cfg) (events cfg)
  (Examples.Explore.Raft.step Examples.Raft.step)

theorem stepSt_isSome_iff (c : St) (e : Ev) :
    (stepSt c e).isSome = true ↔ e ∈ events cfg (toExplore c) := by
  unfold stepSt
  by_cases h : (events cfg (toExplore c)).contains e = true
  · simpa [h] using List.contains_iff_mem.1 h
  · have : e ∉ events cfg (toExplore c) := fun hm => h (List.contains_iff_mem.2 hm)
    simp [h, this]

/-- An enabled input steps to `ofExplore` of the explorer's step on the
reconstructed state, with the ghost list of broken transition specs. -/
theorem stepSt_of_enabled (c : St) (e : Ev) (h : e ∈ events cfg (toExplore c)) :
    ∃ l, stepSt c e = some (ofExplore (Examples.Explore.Raft.step Examples.Raft.step (toExplore c) e) l) := by
  unfold stepSt
  have h' : (events cfg (toExplore c)).contains e = true := List.contains_iff_mem.2 h
  simp only [h', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  exact ⟨_, rfl⟩

theorem toExplore_ofExplore_timeouts (s : State) (l) : (toExplore (ofExplore s l)).timeouts = s.timeouts := rfl
theorem toExplore_ofExplore_heartbeats (s : State) (l) : (toExplore (ofExplore s l)).heartbeats = s.heartbeats := rfl
theorem toExplore_ofExplore_requests (s : State) (l) : (toExplore (ofExplore s l)).requests = s.requests := rfl
theorem toExplore_ofExplore_restarts (s : State) (l) : (toExplore (ofExplore s l)).restarts = s.restarts := rfl

/-! ## (a) The `sent` and `elections` halves of the round trip -/

theorem dedupList_eq {α : Type} [BEq α] (l : List α) : dedupList l = Examples.CanonSim.dedup l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [dedupList, Examples.CanonSim.dedup, ih]

theorem canonPackets_eq (ps : List Packet) : canonPackets ps = Examples.CanonSim.canonBy packetKey ps := by
  unfold canonPackets Examples.CanonSim.canonBy
  rw [dedupList_eq]

/-- The order `canonElections` sorts by. -/
def electionLe (a b : Nat × Nat) : Bool := a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)

theorem canonElections_eq (es : List (Nat × Nat)) :
    canonElections es = Examples.CanonSim.canonOn electionLe es := by
  unfold canonElections Examples.CanonSim.canonOn
  rw [dedupList_eq]; rfl

theorem canonPackets_mem {ps : List Packet} {x : Packet} : x ∈ canonPackets ps ↔ x ∈ ps := by
  rw [canonPackets_eq]; exact Examples.CanonSim.mem_canonBy _

theorem canonPackets_nodup (ps : List Packet) : (canonPackets ps).Nodup := by
  rw [canonPackets_eq]; exact Examples.CanonSim.nodup_canonBy _ _

theorem canonElections_mem {es : List (Nat × Nat)} {x : Nat × Nat} : x ∈ canonElections es ↔ x ∈ es := by
  rw [canonElections_eq]; exact Examples.CanonSim.mem_canonOn _

theorem canonElections_nodup (es : List (Nat × Nat)) : (canonElections es).Nodup := by
  rw [canonElections_eq]; exact Examples.CanonSim.nodup_dedup _

/-- Elections with the same members sort to the same list. -/
theorem canonElections_eq_of_mem_iff {es fs : List (Nat × Nat)} (h : ∀ x, x ∈ es ↔ x ∈ fs) :
    canonElections es = canonElections fs := by
  rw [canonElections_eq, canonElections_eq]
  refine Examples.CanonSim.canonOn_eq_of_mem_iff electionLe ?_ ?_ ?_ h
  · intro a b c h1 h2
    simp only [electionLe, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at *
    omega
  · intro a b
    simp only [electionLe, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
    omega
  · intro a b h1 h2
    simp only [electionLe, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h1 h2
    exact Prod.ext (by omega) (by omega)

/-- The sum of `hash` over a packet list, as `sentHash` is kept. -/
def hashSum (l : List Packet) : UInt64 := l.foldl (fun h p => h + hash p) 0

/-- The explorer's `BEq` on states, spelled out. -/
theorem state_beq_eq (s t : State) : (s == t) =
    (s.nodesHash == t.nodesHash && s.sentHash == t.sentHash && s.timeouts == t.timeouts &&
      s.heartbeats == t.heartbeats && s.requests == t.requests && s.restarts == t.restarts &&
      s.nodes == t.nodes && s.sent.length == t.sent.length && s.sent.all t.sent.contains &&
      s.elections.length == t.elections.length && s.elections.all t.elections.contains) := rfl

/-- Everything of `toExplore (ofExplore s) == s` except the nodes: given
that the reconstructed nodes (and their hash) are `==` to `s`'s, and that `s`
has duplicate-free `sent` and `elections` with the hash sum it is maintained
as, the explorer's `BEq` holds. The nodes are the part this file cannot
prove: see the module doc. -/
theorem toExplore_ofExplore_beq_of_nodes (s : State) (hsent : s.sent.Nodup) (hel : s.elections.Nodup)
    (hh : s.sentHash = hashSum s.sent)
    (hnodes : ((toExplore (ofExplore s)).nodes == s.nodes) = true)
    (hnh : (toExplore (ofExplore s)).nodesHash = s.nodesHash) : toExplore (ofExplore s) == s := by
  have hp : (canonPackets s.sent).Perm s.sent :=
    (List.perm_ext_iff_of_nodup (canonPackets_nodup _) hsent).2 fun x => canonPackets_mem
  have he : (canonElections s.elections).Perm s.elections :=
    (List.perm_ext_iff_of_nodup (canonElections_nodup _) hel).2 fun x => canonElections_mem
  have e2 : (toExplore (ofExplore s)).sentHash = s.sentHash := by
    show hashSum (canonPackets s.sent) = s.sentHash
    rw [hh]; exact Examples.CanonSim.foldl_add_perm hash hp
  have e5 : (toExplore (ofExplore s)).sent.all s.sent.contains = true := by
    simp only [List.all_eq_true, List.contains_iff_mem]
    intro x hx; exact canonPackets_mem.1 hx
  have e7 : (toExplore (ofExplore s)).elections.all s.elections.contains = true := by
    simp only [List.all_eq_true, List.contains_iff_mem]
    intro x hx; exact canonElections_mem.1 hx
  rw [state_beq_eq]
  have t1 : (toExplore (ofExplore s)).timeouts = s.timeouts := rfl
  have t2 : (toExplore (ofExplore s)).heartbeats = s.heartbeats := rfl
  have t3 : (toExplore (ofExplore s)).requests = s.requests := rfl
  have t4 : (toExplore (ofExplore s)).restarts = s.restarts := rfl
  have l1 : (toExplore (ofExplore s)).sent.length = s.sent.length := hp.length_eq
  have l2 : (toExplore (ofExplore s)).elections.length = s.elections.length := he.length_eq
  simp [hnh, e2, hnodes, e5, e7, l1, l2, t1, t2, t3, t4]

/-! ## Injectivity of `packetKey` -/

theorem toNat_inj (c d : Char) (h : c.toNat = d.toNat) : c = d := by
  first
    | exact Char.toNat_inj.1 h
    | exact Char.ext (UInt32.toNat_inj.1 h)

theorem map_toNat_inj : ∀ (a b : List Char), a.map Char.toNat = b.map Char.toNat → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
      simp only [List.map_cons, List.cons.injEq] at h
      rw [toNat_inj x y h.1, map_toNat_inj xs ys h.2]

theorem strKey_inj {s t : String} (h : strKey s = strKey t) : s = t := by
  unfold strKey at h
  simp only [List.cons.injEq] at h
  have hm : s.toList = t.toList := map_toNat_inj _ _ h.2
  first
    | exact String.toList_inj.1 hm
    | exact String.ext hm

theorem entryKey_inj {a b : Entry} (h : entryKey a = entryKey b) : a = b := by
  cases a; cases b
  simp only [entryKey, List.cons.injEq] at h
  obtain ⟨ht, hs⟩ := h
  rw [ht, strKey_inj hs]

theorem entryKey_length (e : Entry) : (entryKey e).length = e.cmd.toList.length + 2 := by
  simp [entryKey, strKey]

theorem flatMap_entryKey_inj : ∀ (l₁ l₂ : List Entry), l₁.length = l₂.length →
    l₁.flatMap entryKey = l₂.flatMap entryKey → l₁ = l₂
  | [], [], _, _ => rfl
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | e :: es, e' :: es', hlen, h => by
      simp only [List.flatMap_cons, List.length_cons] at hlen h
      have hlen2 : es.length = es'.length := by omega
      have hcmd : e.cmd.toList.length = e'.cmd.toList.length := by
        have htake : ∀ (a : Entry) (rest : List Nat),
            (entryKey a ++ rest).take 2 = [a.term, a.cmd.toList.length] := by
          intro a rest; simp [entryKey, strKey]
        have h2 := congrArg (List.take 2) h
        rw [htake, htake] at h2
        simp only [List.cons.injEq] at h2
        exact h2.2.1
      have hlen' : (entryKey e).length = (entryKey e').length := by
        simp [entryKey_length, hcmd]
      have hentry : entryKey e = entryKey e' := by
        have ht := congrArg (List.take (entryKey e).length) h
        rwa [List.take_left, hlen', List.take_left] at ht
      have hrest : es.flatMap entryKey = es'.flatMap entryKey := by
        have hd := congrArg (List.drop (entryKey e).length) h
        rwa [List.drop_left, hlen', List.drop_left] at hd
      rw [entryKey_inj hentry, flatMap_entryKey_inj es es' hlen2 hrest]

theorem appendEntriesKey_inj {t t' pi pi' pt pt' c c' : Nat} {es es' : Array Entry}
    (h : ([2, t, pi, pt, es.size] ++ es.toList.flatMap entryKey ++ [c]) =
      [2, t', pi', pt', es'.size] ++ es'.toList.flatMap entryKey ++ [c']) :
    t = t' ∧ pi = pi' ∧ pt = pt' ∧ c = c' ∧ es = es' := by
  rw [List.append_assoc, List.append_assoc] at h
  have htake5 : ∀ (pfx : List Nat) (rest : List Nat),
      pfx.length = 5 → (pfx ++ rest).take 5 = pfx := by
    intro pfx rest hl; rw [← hl]; exact List.take_left
  have hdrop5 : ∀ (pfx : List Nat) (rest : List Nat),
      pfx.length = 5 → (pfx ++ rest).drop 5 = rest := by
    intro pfx rest hl; rw [← hl]; exact List.drop_left
  have h5 := congrArg (List.take 5) h
  rw [htake5 _ _ rfl, htake5 _ _ rfl] at h5
  simp only [List.cons.injEq] at h5
  obtain ⟨-, ht, hpi, hpt, hsize, -⟩ := h5
  have hc : c = c' := by
    simpa using congrArg List.head? (congrArg List.reverse h)
  subst ht; subst hpi; subst hpt; subst hc
  have hflat : es.toList.flatMap entryKey = es'.toList.flatMap entryKey := by
    have hd := congrArg (List.drop 5) h
    rw [hdrop5 _ _ rfl, hdrop5 _ _ rfl] at hd
    have hlen : (es.toList.flatMap entryKey).length = (es'.toList.flatMap entryKey).length := by
      have hl := congrArg List.length hd
      simp only [List.length_append, List.length_singleton] at hl
      omega
    simpa [hlen] using congrArg (List.take (es.toList.flatMap entryKey).length) hd
  have hlist : es.toList = es'.toList := by
    apply flatMap_entryKey_inj
    · simp [hsize]
    · exact hflat
  exact ⟨rfl, rfl, rfl, rfl, Array.toList_inj.1 hlist⟩

theorem msgKey_inj {x y : Msg} (h : msgKey x = msgKey y) : x = y := by
  rcases x with ⟨a, b, c⟩ | ⟨a, b⟩ | ⟨a, b, c, d, e⟩ | ⟨a, b, c⟩ <;>
    rcases y with ⟨a', b', c'⟩ | ⟨a', b'⟩ | ⟨a', b', c', d', e'⟩ | ⟨a', b', c'⟩
  all_goals first
    | (exfalso; simp [msgKey] at h; done)
    | (simp only [msgKey, List.cons.injEq] at h; obtain ⟨-, rfl, rfl, rfl, -⟩ := h; rfl)
    | (simp only [msgKey, List.cons.injEq] at h; obtain ⟨-, rfl, hb, -⟩ := h
       cases b <;> cases b' <;> simp at hb ⊢; done)
    | (simp only [msgKey, List.cons.injEq] at h; obtain ⟨-, rfl, hb, rfl, -⟩ := h
       cases b <;> cases b' <;> simp at hb ⊢; done)
    | (simp only [msgKey] at h
       obtain ⟨ht, hpi, hpt, hc, hes⟩ := appendEntriesKey_inj h
       rw [ht, hpi, hpt, hc, hes])

theorem packetKey_inj {p q : Packet} (h : packetKey p = packetKey q) : p = q := by
  unfold packetKey at h
  simp only [List.cons.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  cases p; cases q
  simp_all
  exact msgKey_inj h3

/-! ## The per-peer maps: `mapOfPeers` lookups -/

theorem sorted_empty : ({} : Leanto.Map Nat Nat).Sorted := List.Pairwise.nil

theorem foldl_insertStep_sorted : ∀ (l : List (Nat × Option Nat)) (m : Leanto.Map Nat Nat),
    m.Sorted → (l.foldl (fun m pv => match pv.2 with
      | some v => m.insert pv.1 v | none => m) m).Sorted
  | [], _, h => h
  | (_, none) :: t, m, h => foldl_insertStep_sorted t m h
  | (_, some v) :: t, m, h => by
      simp only [List.foldl_cons]
      exact foldl_insertStep_sorted t _ (Leanto.Map.sorted_insert h _ v)

theorem get?_foldl_insertStep_not_mem : ∀ (l : List (Nat × Option Nat)) (m : Leanto.Map Nat Nat)
    (k : Nat), m.Sorted → (∀ p ∈ l, p.1 ≠ k) →
    (l.foldl (fun m pv => match pv.2 with
      | some v => m.insert pv.1 v | none => m) m).get? k = m.get? k
  | [], _, _, _, _ => rfl
  | (a, none) :: t, m, k, h, hall =>
      get?_foldl_insertStep_not_mem t m k h (fun p hp => hall p (List.mem_cons_of_mem _ hp))
  | (a, some v) :: t, m, k, h, hall => by
      have hak : a ≠ k := hall (a, some v) (by simp)
      have hne : k ≠ a := fun e => hak e.symm
      simp only [List.foldl_cons]
      rw [get?_foldl_insertStep_not_mem t _ k (Leanto.Map.sorted_insert h a v)
        (fun p hp => hall p (List.mem_cons_of_mem _ hp))]
      exact Leanto.Map.get?_insert_other h hne

theorem get?_foldl_insertStep_split (pre post : List (Nat × Option Nat)) (k : Nat)
    (v : Option Nat) (m : Leanto.Map Nat Nat) (h : m.Sorted)
    (hpre : ∀ p ∈ pre, p.1 ≠ k) (hpost : ∀ p ∈ post, p.1 ≠ k) :
    ((pre ++ (k, v) :: post).foldl (fun m pv => match pv.2 with
      | some w => m.insert pv.1 w | none => m) m).get? k =
    match v with | some w => some w | none => m.get? k := by
  rw [List.foldl_append]
  have hsorted := foldl_insertStep_sorted pre m h
  have hgetpre := get?_foldl_insertStep_not_mem pre m k h hpre
  cases v with
  | none =>
      simp only [List.foldl_cons]
      rw [get?_foldl_insertStep_not_mem post _ k hsorted hpost, hgetpre]
  | some w =>
      simp only [List.foldl_cons]
      rw [get?_foldl_insertStep_not_mem post _ k (Leanto.Map.sorted_insert hsorted k w) hpost,
        Leanto.Map.get?_insert_self hsorted]

theorem split_of_mem {l : List (Nat × Option Nat)} {k : Nat} {v : Option Nat}
    (hmem : (k, v) ∈ l) (hnd : (l.map Prod.fst).Nodup) :
    ∃ pre post, l = pre ++ (k, v) :: post ∧ (∀ p ∈ pre, p.1 ≠ k) ∧ ∀ p ∈ post, p.1 ≠ k := by
  induction l with
  | nil => simp at hmem
  | cons a t ih =>
      rcases List.mem_cons.1 hmem with h | h
      · refine ⟨[], t, by simp [← h], fun p hp => by simp at hp, fun p hp hpa => ?_⟩
        have h1 : a.1 ∉ t.map Prod.fst := (List.nodup_cons.1 hnd).1
        apply h1
        have hak : a.1 = k := congrArg Prod.fst h.symm
        rw [hak]
        exact List.mem_map.2 ⟨p, hp, hpa⟩
      · have hnd' : (t.map Prod.fst).Nodup := (List.nodup_cons.1 hnd).2
        obtain ⟨pre, post, hl, hpre, hpost⟩ := ih h hnd'
        refine ⟨a :: pre, post, by simp [hl], fun p hp hpa => ?_, hpost⟩
        rcases List.mem_cons.1 hp with hpa' | hp
        · subst hpa'
          have h1 : p.1 ∉ t.map Prod.fst := (List.nodup_cons.1 hnd).1
          apply h1
          have h3 : k ∈ t.map Prod.fst := List.mem_map.2 ⟨(k, v), h, rfl⟩
          rw [hpa]; exact h3
        · exact hpre p hp hpa

theorem mem_zip_map_get : ∀ (peers : List Nat) (f : Nat → Option Nat) (k : Nat),
    k ∈ peers → (k, f k) ∈ peers.zip (peers.map f)
  | [], _, _, hk => by simp at hk
  | p :: ps, f, k, hk => by
      rcases List.mem_cons.1 hk with rfl | hk
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_zip_map_get ps f k hk)

theorem get?_mapOfPeers_of_mem {peers : List Nat} {vals : List (Option Nat)} {k : Nat}
    {v : Option Nat} (hnd : peers.Nodup) (hlen : vals.length = peers.length)
    (hmem : (k, v) ∈ peers.zip vals) :
    (mapOfPeers peers vals).get? k = v := by
  have hndzip : ((peers.zip vals).map Prod.fst).Nodup := by
    rw [List.map_fst_zip (by omega)]
    exact hnd
  obtain ⟨pre, post, hl, hpre, hpost⟩ := split_of_mem hmem hndzip
  unfold mapOfPeers
  rw [hl]
  have h2 := get?_foldl_insertStep_split pre post k v {} sorted_empty hpre hpost
  cases v with
  | none => exact h2
  | some w => exact h2

theorem fst_mem_zip_aux : ∀ {l₁ : List Nat} {l₂ : List (Option Nat)} {p : Nat × Option Nat},
    p ∈ l₁.zip l₂ → p.1 ∈ l₁ := by
  intro l₁
  induction l₁ with
  | nil => intro l₂ p hp; simp at hp
  | cons a t ih =>
      intro l₂ p hp
      cases l₂ with
      | nil => simp at hp
      | cons b s =>
          rw [show (a :: t).zip (b :: s) = (a, b) :: t.zip s from rfl,
            List.mem_cons] at hp
          rcases hp with rfl | hp
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih hp)

theorem get?_mapOfPeers_of_not_mem {peers : List Nat} {vals : List (Option Nat)} {k : Nat}
    (hk : k ∉ peers) : (mapOfPeers peers vals).get? k = none := by
  have h := get?_foldl_insertStep_not_mem (peers.zip vals) {} k sorted_empty (by
    intro p hp hpa
    have h1 : p.1 ∈ peers := fst_mem_zip_aux hp
    exact hk (hpa ▸ h1))
  unfold mapOfPeers
  exact h

theorem get?_mapOfPeers_peerMap {n : Node} {m : Leanto.Map Nat Nat}
    (hnd : n.peers.Nodup) {k : Nat} (hk : k ∈ n.peers) :
    (mapOfPeers n.peers (peerMap n m)).get? k = m.get? k := by
  apply get?_mapOfPeers_of_mem hnd
  · simp [peerMap]
  · exact mem_zip_map_get n.peers (m.get? ·) k hk

theorem get?_mapOfPeers_peerMap_all {n : Node} {m : Leanto.Map Nat Nat}
    (hnd : n.peers.Nodup) (hsorted : m.Sorted)
    (hkeys : ∀ k ∈ m.keys, k ∈ n.peers) : ∀ k,
    (mapOfPeers n.peers (peerMap n m)).get? k = m.get? k := by
  intro k
  by_cases hk : k ∈ n.peers
  · exact get?_mapOfPeers_peerMap hnd hk
  · rw [get?_mapOfPeers_of_not_mem hk]
    exact ((Leanto.Map.get?_eq_none_iff hsorted).2
      (fun hkm => hk (hkeys k hkm))).symm

theorem peerMap_mapOfPeers {n : Node} {m : Leanto.Map Nat Nat} (hnd : n.peers.Nodup) :
    peerMap n (mapOfPeers n.peers (peerMap n m)) = peerMap n m := by
  unfold peerMap
  apply List.map_congr_left
  intro p hp
  exact get?_mapOfPeers_peerMap hnd hp

/-! ## Well-formed nodes and the step congruence -/

/-- The per-peer maps of a reachable node: sorted, and keyed only by peers
(the only keys the protocol ever inserts, plus a packet's source, which in
reachable states is a peer). -/
structure NodeWF (n : Node) : Prop where
  sortedNext : n.nextIndex.Sorted
  sortedMatch : n.matchIndex.Sorted
  keysNext : ∀ k ∈ n.nextIndex.keys, k ∈ n.peers
  keysMatch : ∀ k ∈ n.matchIndex.keys, k ∈ n.peers

/-- Two nodes agreeing on everything the protocol can read: every field
verbatim, and the per-peer maps at every key (the protocol reads maps only
through `get?`/`getD`). -/
structure NodeRel (a b : Node) : Prop where
  id : a.id = b.id
  peers : a.peers = b.peers
  currentTerm : a.currentTerm = b.currentTerm
  votedFor : a.votedFor = b.votedFor
  log : a.log = b.log
  role : a.role = b.role
  commitIndex : a.commitIndex = b.commitIndex
  leader : a.leader = b.leader
  heard : a.heard = b.heard
  votes : a.votes = b.votes
  nextEq : ∀ k, a.nextIndex.get? k = b.nextIndex.get? k
  matchEq : ∀ k, a.matchIndex.get? k = b.matchIndex.get? k

theorem NodeRel.getD_next {a b : Node} (h : NodeRel a b) (k d : Nat) :
    a.nextIndex.getD k d = b.nextIndex.getD k d := by simp [Leanto.Map.getD, h.nextEq k]

theorem NodeRel.getD_match {a b : Node} (h : NodeRel a b) (k d : Nat) :
    a.matchIndex.getD k d = b.matchIndex.getD k d := by simp [Leanto.Map.getD, h.matchEq k]

theorem NodeRel.lastIndex {a b : Node} (h : NodeRel a b) : a.lastIndex = b.lastIndex := by
  simp [Node.lastIndex, h.log]

theorem NodeRel.quorum {a b : Node} (h : NodeRel a b) : quorum a = quorum b := by
  simp only [Examples.Raft.quorum, h.peers]

theorem get?_insert_congr {m₁ m₂ : Leanto.Map Nat Nat} (h1 : m₁.Sorted) (h2 : m₂.Sorted)
    (h : ∀ k, m₁.get? k = m₂.get? k) (k v : Nat) : ∀ x,
    (m₁.insert k v).get? x = (m₂.insert k v).get? x := by
  intro x
  by_cases hx : x = k
  · subst hx; rw [Leanto.Map.get?_insert_self h1, Leanto.Map.get?_insert_self h2]
  · rw [Leanto.Map.get?_insert_other h1 hx, Leanto.Map.get?_insert_other h2 hx, h x]

theorem appendFor_eq {a b : Node} (h : NodeRel a b) (p : Nat) : appendFor a p = appendFor b p := by
  unfold appendFor send Node.lastIndex
  rw [h.log, h.currentTerm, h.commitIndex, h.id, h.getD_next]

theorem replicate_eq {a b : Node} (h : NodeRel a b) : replicate a = replicate b := by
  unfold replicate
  rw [h.peers]
  exact List.map_congr_left fun p _ => appendFor_eq h p

theorem advanceCommit_rel {a b : Node} (h : NodeRel a b) :
    NodeRel (advanceCommit a) (advanceCommit b) := by
  have hstored : (a.lastIndex :: a.peers.map (a.matchIndex.getD · 0)) =
      (b.lastIndex :: b.peers.map (b.matchIndex.getD · 0)) := by
    rw [h.lastIndex, h.peers]
    congr 1
    exact List.map_congr_left fun p _ => h.getD_match p 0
  unfold advanceCommit
  simp only [hstored, h.quorum, h.log, h.currentTerm, h.commitIndex]
  split
  · exact ⟨h.id, h.peers, rfl, h.votedFor, rfl, h.role, rfl, h.leader, h.heard,
      h.votes, h.nextEq, h.matchEq⟩
  · exact h

theorem becomeLeader_rel {a b : Node} (h : NodeRel a b) :
    NodeRel (becomeLeader a).1 (becomeLeader b).1 ∧ (becomeLeader a).2 = (becomeLeader b).2 := by
  have hr : NodeRel { a with role := Role.leader, leader := some a.id, nextIndex := a.peers.foldl (fun (m : Leanto.Map Nat Nat) p => m.insert p (a.lastIndex + 1)) {} , matchIndex := a.peers.foldl (fun (m : Leanto.Map Nat Nat) p => m.insert p 0) {} }
      { b with role := Role.leader, leader := some b.id, nextIndex := b.peers.foldl (fun (m : Leanto.Map Nat Nat) p => m.insert p (b.lastIndex + 1)) {}, matchIndex := b.peers.foldl (fun (m : Leanto.Map Nat Nat) p => m.insert p 0) {} } := by
    have hnext : a.peers.foldl (fun (m : Leanto.Map Nat Nat) p => m.insert p (a.lastIndex + 1)) {} =
        b.peers.foldl (fun (m : Leanto.Map Nat Nat) p => m.insert p (b.lastIndex + 1)) {} := by
      rw [h.peers, h.lastIndex]
    have hmatch : a.peers.foldl (fun (m : Leanto.Map Nat Nat) p => m.insert p 0) {} =
        b.peers.foldl (fun (m : Leanto.Map Nat Nat) p => m.insert p 0) {} := by rw [h.peers]
    refine ⟨h.id, h.peers, h.currentTerm, h.votedFor, h.log, rfl, h.commitIndex, ?_, h.heard,
      h.votes, fun k => by rw [hnext], fun k => by rw [hmatch]⟩
    exact congrArg some h.id
  exact ⟨advanceCommit_rel hr, replicate_eq hr⟩

theorem startElection_rel {a b : Node} (h : NodeRel a b) :
    NodeRel (startElection a).1 (startElection b).1 ∧
      (startElection a).2 = (startElection b).2 := by
  have hr : NodeRel { a with role := Role.candidate, currentTerm := a.currentTerm + 1, votedFor := some a.id, votes := [a.id], leader := none, heard := false }
      { b with role := Role.candidate, currentTerm := b.currentTerm + 1, votedFor := some b.id, votes := [b.id], leader := none, heard := false } := by
    refine ⟨h.id, h.peers, by rw [h.currentTerm], congrArg some h.id, h.log, rfl,
      h.commitIndex, rfl, rfl, by rw [h.id], h.nextEq, h.matchEq⟩
  have hq : quorum { a with role := Role.candidate, currentTerm := a.currentTerm + 1, votedFor := some a.id, votes := [a.id], leader := none, heard := false } =
      quorum { b with role := Role.candidate, currentTerm := b.currentTerm + 1, votedFor := some b.id, votes := [b.id], leader := none, heard := false } := hr.quorum
  unfold startElection
  dsimp only
  by_cases hc : [a.id].length ≥ quorum { a with role := Role.candidate, currentTerm := a.currentTerm + 1, votedFor := some a.id, votes := [a.id], leader := none, heard := false }
  · have hcb : [b.id].length ≥ quorum { b with role := Role.candidate, currentTerm := b.currentTerm + 1, votedFor := some b.id, votes := [b.id], leader := none, heard := false } := by
      rw [hq] at hc; simpa [h.id] using hc
    rw [if_pos hc, if_pos hcb]
    exact becomeLeader_rel hr
  · have hcb : ¬ [b.id].length ≥ quorum { b with role := Role.candidate, currentTerm := b.currentTerm + 1, votedFor := some b.id, votes := [b.id], leader := none, heard := false } := by
      rw [hq] at hc; simpa [h.id] using hc
    rw [if_neg hc, if_neg hcb]
    refine ⟨hr, ?_⟩
    rw [hr.peers]
    apply List.map_congr_left
    intro p _
    simp [send, h.id, h.currentTerm, h.lastIndex, h.log, Node.lastTerm, Node.lastIndex]

theorem observeTerm_rel {a b : Node} (h : NodeRel a b) (t : Term) :
    NodeRel (observeTerm a t) (observeTerm b t) := by
  unfold observeTerm
  by_cases hc : t > a.currentTerm
  · rw [if_pos hc, if_pos (by rw [h.currentTerm] at hc; exact hc)]
    exact ⟨h.id, h.peers, rfl, rfl, h.log, rfl, h.commitIndex, rfl, h.heard, rfl,
      h.nextEq, h.matchEq⟩
  · rw [if_neg hc, if_neg (by rw [h.currentTerm] at hc; exact hc)]
    exact h

theorem onRequestVote_rel {a b : Node} (h : NodeRel a b) (src : NodeId) (term : Term) (li : Index) (lt : Term) :
    NodeRel (onRequestVote a src term li lt).1 (onRequestVote b src term li lt).1 ∧
      (onRequestVote a src term li lt).2 = (onRequestVote b src term li lt).2 := by
  have hup : (lt > a.lastTerm || (lt == a.lastTerm && li ≥ a.lastIndex)) =
      (lt > b.lastTerm || (lt == b.lastTerm && li ≥ b.lastIndex)) := by
    have hlt : a.lastTerm = b.lastTerm := by simp [Node.lastTerm, Node.lastIndex, h.log]
    rw [hlt, h.lastIndex]
  cases hv : a.votedFor with
  | none =>
    have hvb : b.votedFor = none := by rw [← h.votedFor]; exact hv
    have hcast : (term == a.currentTerm && true &&
          (lt > a.lastTerm || (lt == a.lastTerm && li ≥ a.lastIndex))) =
        (term == b.currentTerm && true &&
          (lt > b.lastTerm || (lt == b.lastTerm && li ≥ b.lastIndex))) := by
      rw [h.currentTerm, hup]
    unfold onRequestVote
    dsimp only
    simp only [hv, hvb]
    by_cases hc : (term == a.currentTerm && true &&
        (lt > a.lastTerm || (lt == a.lastTerm && li ≥ a.lastIndex))) = true
    · have hcb : (term == b.currentTerm && true &&
          (lt > b.lastTerm || (lt == b.lastTerm && li ≥ b.lastIndex))) = true := by
        rw [← hcast]; exact hc
      rw [if_pos hc, if_pos hcb]
      refine ⟨⟨h.id, h.peers, h.currentTerm, rfl, h.log, h.role, h.commitIndex, h.leader, rfl,
        h.votes, h.nextEq, h.matchEq⟩, ?_⟩
      simp [send, h.id, h.currentTerm]
    · have hcb : ¬ (term == b.currentTerm && true &&
          (lt > b.lastTerm || (lt == b.lastTerm && li ≥ b.lastIndex))) = true := by
        rw [← hcast]; exact hc
      rw [if_neg hc, if_neg hcb]
      refine ⟨h, ?_⟩
      simp [send, h.id, h.currentTerm]
  | some v =>
    have hvb : b.votedFor = some v := by rw [← h.votedFor]; exact hv
    have hcast : (term == a.currentTerm && (v == src) &&
          (lt > a.lastTerm || (lt == a.lastTerm && li ≥ a.lastIndex))) =
        (term == b.currentTerm && (v == src) &&
          (lt > b.lastTerm || (lt == b.lastTerm && li ≥ b.lastIndex))) := by
      rw [h.currentTerm, hup]
    unfold onRequestVote
    dsimp only
    simp only [hv, hvb]
    by_cases hc : (term == a.currentTerm && (v == src) &&
        (lt > a.lastTerm || (lt == a.lastTerm && li ≥ a.lastIndex))) = true
    · have hcb : (term == b.currentTerm && (v == src) &&
          (lt > b.lastTerm || (lt == b.lastTerm && li ≥ b.lastIndex))) = true := by
        rw [← hcast]; exact hc
      rw [if_pos hc, if_pos hcb]
      refine ⟨⟨h.id, h.peers, h.currentTerm, rfl, h.log, h.role, h.commitIndex, h.leader, rfl,
        h.votes, h.nextEq, h.matchEq⟩, ?_⟩
      simp [send, h.id, h.currentTerm]
    · have hcb : ¬ (term == b.currentTerm && (v == src) &&
          (lt > b.lastTerm || (lt == b.lastTerm && li ≥ b.lastIndex))) = true := by
        rw [← hcast]; exact hc
      rw [if_neg hc, if_neg hcb]
      refine ⟨h, ?_⟩
      simp [send, h.id, h.currentTerm]

theorem onVote_rel {a b : Node} (h : NodeRel a b) (src : NodeId) (term : Term) (g : Bool) :
    NodeRel (onVote a src term g).1 (onVote b src term g).1 ∧
      (onVote a src term g).2 = (onVote b src term g).2 := by
  have hcond : (a.role == Role.candidate && term == a.currentTerm && g && !a.votes.contains src) =
      (b.role == Role.candidate && term == b.currentTerm && g && !b.votes.contains src) := by
    rw [h.role, h.currentTerm, h.votes]
  unfold onVote
  by_cases hc : (a.role == Role.candidate && term == a.currentTerm && g &&
      !a.votes.contains src) = true
  · have hcb : (b.role == Role.candidate && term == b.currentTerm && g && !b.votes.contains src) = true := by
      rw [← hcond]; exact hc
    rw [if_pos hc, if_pos hcb]
    dsimp only
    have hr : NodeRel { a with votes := src :: a.votes } { b with votes := src :: b.votes } :=
      ⟨h.id, h.peers, h.currentTerm, h.votedFor, h.log, h.role, h.commitIndex, h.leader,
        h.heard, by rw [h.votes], h.nextEq, h.matchEq⟩
    by_cases hc2 : (src :: a.votes).length ≥ quorum { a with votes := src :: a.votes }
    · have hcb2 : (src :: b.votes).length ≥ quorum { b with votes := src :: b.votes } := by
        rw [hr.quorum] at hc2; simpa [h.votes] using hc2
      rw [if_pos hc2, if_pos hcb2]
      exact becomeLeader_rel hr
    · have hcb2 : ¬ (src :: b.votes).length ≥ quorum { b with votes := src :: b.votes } := by
        rw [hr.quorum] at hc2; simpa [h.votes] using hc2
      rw [if_neg hc2, if_neg hcb2]
      exact ⟨hr, rfl⟩
  · have hcb : ¬ (b.role == Role.candidate && term == b.currentTerm && g && !b.votes.contains src) = true := by
      rw [← hcond]; exact hc
    rw [if_neg hc, if_neg hcb]
    exact ⟨h, rfl⟩

theorem onAppendEntries_rel {a b : Node} (h : NodeRel a b) (src : NodeId) (term : Term) (prevIndex : Index) (prevTerm : Term)
    (entries : Array Entry) (commit : Index) :
    NodeRel (onAppendEntries a src term prevIndex prevTerm entries commit).1
        (onAppendEntries b src term prevIndex prevTerm entries commit).1 ∧
      (onAppendEntries a src term prevIndex prevTerm entries commit).2 =
        (onAppendEntries b src term prevIndex prevTerm entries commit).2 := by
  unfold onAppendEntries
  by_cases hc : term < a.currentTerm
  · have hcb : term < b.currentTerm := by rw [← h.currentTerm]; exact hc
    rw [if_pos hc, if_pos hcb]
    refine ⟨h, ?_⟩
    simp [send, h.id, h.currentTerm]
  · have hcb : ¬ term < b.currentTerm := by rw [← h.currentTerm]; exact hc
    rw [if_neg hc, if_neg hcb]
    have hr1 : NodeRel { a with role := Role.follower, leader := some src, heard := true }
        { b with role := Role.follower, leader := some src, heard := true } :=
      ⟨h.id, h.peers, h.currentTerm, h.votedFor, h.log, rfl, h.commitIndex, rfl, rfl,
        h.votes, h.nextEq, h.matchEq⟩
    dsimp only
    by_cases hc2 : prevIndex > ({ a with role := Role.follower, leader := some src, heard := true }.lastIndex) || termAt ({ a with role := Role.follower, leader := some src, heard := true }.log) prevIndex != prevTerm
    · have hcb2 : (prevIndex > ({ b with role := Role.follower, leader := some src, heard := true }.lastIndex) || termAt ({ b with role := Role.follower, leader := some src, heard := true }.log) prevIndex != prevTerm) = true := by
        have hlast : ({ a with role := Role.follower, leader := some src, heard := true }.lastIndex) =
            ({ b with role := Role.follower, leader := some src, heard := true }.lastIndex) := by
          simp [Node.lastIndex, h.log]
        have hlog : termAt ({ a with role := Role.follower, leader := some src, heard := true }.log) prevIndex =
            termAt ({ b with role := Role.follower, leader := some src, heard := true }.log) prevIndex := by
          show termAt a.log prevIndex = termAt b.log prevIndex
          rw [h.log]
        rw [hlast, hlog] at hc2; exact hc2
      rw [if_pos hc2, if_pos hcb2]
      refine ⟨hr1, ?_⟩
      simp [send, hr1.id, hr1.currentTerm, hr1.lastIndex, h.id, h.currentTerm, h.log, Node.lastIndex]
    · have hcb2 : ¬ (prevIndex > ({ b with role := Role.follower, leader := some src, heard := true }.lastIndex) || termAt ({ b with role := Role.follower, leader := some src, heard := true }.log) prevIndex != prevTerm) = true := by
        have hlast : ({ a with role := Role.follower, leader := some src, heard := true }.lastIndex) =
            ({ b with role := Role.follower, leader := some src, heard := true }.lastIndex) := by
          simp [Node.lastIndex, h.log]
        have hlog : termAt ({ a with role := Role.follower, leader := some src, heard := true }.log) prevIndex =
            termAt ({ b with role := Role.follower, leader := some src, heard := true }.log) prevIndex := by
          show termAt a.log prevIndex = termAt b.log prevIndex
          rw [h.log]
        rw [hlast, hlog] at hc2; exact hc2
      rw [if_neg hc2, if_neg hcb2]
      have hr2 : NodeRel {{ a with role := Role.follower, leader := some src, heard := true } with log := mergeEntries a.log prevIndex entries, commitIndex := max a.commitIndex (min commit (prevIndex + entries.size)) }
          {{ b with role := Role.follower, leader := some src, heard := true } with log := mergeEntries b.log prevIndex entries, commitIndex := max b.commitIndex (min commit (prevIndex + entries.size)) } :=
        ⟨hr1.id, hr1.peers, hr1.currentTerm, hr1.votedFor, by rw [h.log], hr1.role, by
          rw [h.commitIndex], hr1.leader, hr1.heard, hr1.votes, hr1.nextEq, hr1.matchEq⟩
      refine ⟨hr2, ?_⟩
      simp [send, h.id, h.currentTerm]

theorem onAppendReply_rel {a b : Node} (h : NodeRel a b) (ha : NodeWF a) (hb : NodeWF b)
    (src : NodeId) (term : Term) (index : Index) (success : Bool) :
    NodeRel (onAppendReply a src term success index).1 (onAppendReply b src term success index).1 ∧
      (onAppendReply a src term success index).2 = (onAppendReply b src term success index).2 := by
  have hcond : (a.role != Role.leader || term != a.currentTerm) =
      (b.role != Role.leader || term != b.currentTerm) := by rw [h.role, h.currentTerm]
  unfold onAppendReply
  by_cases hc : (a.role != Role.leader || term != a.currentTerm) = true
  · have hcb : (b.role != Role.leader || term != b.currentTerm) = true := by
      rw [← hcond]; exact hc
    rw [if_pos hc, if_pos hcb]
    exact ⟨h, rfl⟩
  · have hcb : ¬ (b.role != Role.leader || term != b.currentTerm) = true := by
      rw [← hcond]; exact hc
    rw [if_neg hc, if_neg hcb]
    by_cases hs : success = true
    · rw [if_pos hs, if_pos hs]
      have hvm : max (a.matchIndex.getD src 0) index = max (b.matchIndex.getD src 0) index := by
        rw [h.getD_match]
      have hvn : max (a.nextIndex.getD src 1) (index + 1) =
          max (b.nextIndex.getD src 1) (index + 1) := by rw [h.getD_next]
      have hr : NodeRel { a with matchIndex := a.matchIndex.insert src (max (a.matchIndex.getD src 0) index), nextIndex := a.nextIndex.insert src (max (a.nextIndex.getD src 1) (index + 1)) }
          { b with matchIndex := b.matchIndex.insert src (max (b.matchIndex.getD src 0) index), nextIndex := b.nextIndex.insert src (max (b.nextIndex.getD src 1) (index + 1)) } := by
        refine ⟨h.id, h.peers, h.currentTerm, h.votedFor, h.log, h.role, h.commitIndex, h.leader,
          h.heard, h.votes, ?_, ?_⟩
        · intro k; rw [hvn]; exact get?_insert_congr ha.sortedNext hb.sortedNext h.nextEq src _ k
        · intro k; rw [hvm]; exact get?_insert_congr ha.sortedMatch hb.sortedMatch h.matchEq src _ k
      exact ⟨advanceCommit_rel hr, rfl⟩
    · rw [if_neg hs, if_neg hs]
      have hvn : max 1 (min (a.nextIndex.getD src 1 - 1) (index + 1)) =
          max 1 (min (b.nextIndex.getD src 1 - 1) (index + 1)) := by rw [h.getD_next]
      have hr : NodeRel { a with nextIndex := a.nextIndex.insert src (max 1 (min (a.nextIndex.getD src 1 - 1) (index + 1))) }
          { b with nextIndex := b.nextIndex.insert src (max 1 (min (b.nextIndex.getD src 1 - 1) (index + 1))) } := by
        refine ⟨h.id, h.peers, h.currentTerm, h.votedFor, h.log, h.role, h.commitIndex, h.leader,
          h.heard, h.votes, ?_, h.matchEq⟩
        intro k; rw [hvn]; exact get?_insert_congr ha.sortedNext hb.sortedNext h.nextEq src _ k
      exact ⟨hr, by simp [appendFor_eq hr]⟩

theorem NodeWF_observeTerm {n : Node} (h : NodeWF n) (t : Term) : NodeWF (observeTerm n t) := by
  unfold observeTerm
  split
  · exact ⟨h.sortedNext, h.sortedMatch, h.keysNext, h.keysMatch⟩
  · exact h

theorem step_rel {a b : Node} (h : NodeRel a b) (ha : NodeWF a) (hb : NodeWF b) (e : Event) :
    NodeRel (Examples.Raft.step a e).1 (Examples.Raft.step b e).1 ∧
      (Examples.Raft.step a e).2 = (Examples.Raft.step b e).2 := by
  cases e with
  | electionTimeout =>
      simp only [Examples.Raft.step]
      by_cases hc : (a.role == Role.leader) = true
      · have hcb : (b.role == Role.leader) = true := by rw [← h.role]; exact hc
        rw [if_pos hc, if_pos hcb]
        exact ⟨h, rfl⟩
      · have hcb : ¬ (b.role == Role.leader) = true := by rw [← h.role]; exact hc
        rw [if_neg hc, if_neg hcb]
        by_cases hc2 : a.heard = true
        · have hcb2 : b.heard = true := by rw [← h.heard]; exact hc2
          rw [if_pos hc2, if_pos hcb2]
          refine ⟨⟨h.id, h.peers, h.currentTerm, h.votedFor, h.log, h.role, h.commitIndex,
            h.leader, rfl, h.votes, h.nextEq, h.matchEq⟩, rfl⟩
        · have hcb2 : ¬ b.heard = true := by rw [← h.heard]; exact hc2
          rw [if_neg hc2, if_neg hcb2]
          exact startElection_rel h
  | heartbeat =>
      simp only [Examples.Raft.step]
      by_cases hc : (a.role == Role.leader) = true
      · have hcb : (b.role == Role.leader) = true := by rw [← h.role]; exact hc
        rw [if_pos hc, if_pos hcb]
        exact ⟨h, replicate_eq h⟩
      · have hcb : ¬ (b.role == Role.leader) = true := by rw [← h.role]; exact hc
        rw [if_neg hc, if_neg hcb]
        exact ⟨h, rfl⟩
  | clientRequest cmd =>
      simp only [Examples.Raft.step]
      by_cases hc : (a.role != Role.leader) = true
      · have hcb : (b.role != Role.leader) = true := by rw [← h.role]; exact hc
        rw [if_pos hc, if_pos hcb]
        exact ⟨h, rfl⟩
      · have hcb : ¬ (b.role != Role.leader) = true := by rw [← h.role]; exact hc
        rw [if_neg hc, if_neg hcb]
        have hr : NodeRel { a with log := a.log.push { term := a.currentTerm, cmd } }
            { b with log := b.log.push { term := b.currentTerm, cmd } } :=
          ⟨h.id, h.peers, h.currentTerm, h.votedFor, by rw [h.log, h.currentTerm], h.role,
            h.commitIndex, h.leader, h.heard, h.votes, h.nextEq, h.matchEq⟩
        exact ⟨advanceCommit_rel hr, replicate_eq (advanceCommit_rel hr)⟩
  | recv p =>
      obtain ⟨src, dst, msg⟩ := p
      have hobs := observeTerm_rel h msg.term
      simp only [Examples.Raft.step]
      cases msg with
      | requestVote t li lt => exact onRequestVote_rel hobs src t li lt
      | vote t g => exact onVote_rel hobs src t g
      | appendEntries t pi pt es c => exact onAppendEntries_rel hobs src t pi pt es c
      | appendReply t s i => exact onAppendReply_rel hobs (NodeWF_observeTerm ha _) (NodeWF_observeTerm hb _) src t i s

/-- The machine simulates the explorer's model: the three one-step
facts of `Examples.CanonSim.reachable_iff`, at explorer-reachable states. -/
structure Faithful : Prop where
  hin : ∀ s, ExplReach s → ∀ e ∈ events cfg s, e ∈ raftElection.inputs
  hfwd : ∀ s, ExplReach s → ∀ e ∈ events cfg s,
    raftElection.step (ofExplore s) e = some (ofExplore (Examples.Explore.Raft.step Examples.Raft.step s e))
  hback : ∀ s, ExplReach s → ∀ e ∈ raftElection.inputs,
    (raftElection.step (ofExplore s) e).isSome = true → e ∈ events cfg s

theorem reachable_iff (h : Faithful) (m : St) :
    raftElection.Reachable m ↔ ∃ s, ExplReach s ∧ ofExplore s = m :=
  Examples.CanonSim.reachable_iff _ _ _ raftElection ofExplore rfl h.hin h.hfwd h.hback m

end Examples.RaftMachine
