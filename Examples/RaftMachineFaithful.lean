import Examples.RaftMachine
import Examples.CanonSim

/-!
# The canonical Raft machine against the explorer's

What is proved here about `Examples.RaftMachine` and what is not.

Proved (no `sorry`, no `native_decide`; core Lean only):

* (a) `explReach_wf`, `toExplore_ofExplore_beq_of_reach`: every state the
  explorer reaches is well-formed (`WF`: `sent`/`elections` without
  duplicates, `sentHash`/`nodesHash` the sums they are maintained as, node
  shape and per-peer maps keyed by exactly the peers, packet bounds; by
  induction over the explorer's step, `init_wf`, `apply_wf`), and for a
  well-formed `s`, `toExplore (ofExplore s) == s` under the explorer's
  own `BEq` (the nodes via `peerMap_mapOfPeers`, on top of the
  lookup-after-insert lemmas for `Leanto.Map` in `Leanto/Small/Lib.lean`);
* (a) `ofExplore_congr`: `s == t → ofExplore s l = ofExplore t l` for
  states with duplicate-free `sent` and `elections` (uses that
  `packetKey` is injective, `packetKey_inj`, so sorting by it and
  deduplicating gives one list per set of packets);
* (b) `stepSt_isSome_iff`, `stepSt_of_enabled`, `stepSt_ofExplore`: an
  input is enabled at a canonical state exactly when the explorer lists
  it at `toExplore` of it, and then the machine's step is `ofExplore` of
  the explorer's own `step` on the original `s` (plus the ghost
  `lapses`), by `step_congr`: the protocol reads the per-peer maps only
  through `getD` and writes them only through `insert`, so `NodeRel`
  (equal at every key) is preserved by `Raft.step`;
* (c) `reachable_iff`, `faithful_of_residual`, `electionSafe_ofExplore`:
  given `Residual`, the machine's reachable states are exactly
  `ofExplore` of the explorer's reachable states, and the one invariant
  with an explorer counterpart, election safety, agrees.

Not proved, only checked (`tests/machine/canon.sh`, on every reachable
state): the three fields of `Residual`:

* `hin`: the machine's input list covers every event the explorer lists;
* `henabled`: the machine enables exactly the explorer's events at the
  reconstructed state;
* `hlapse`: no step of `Examples.Raft.step` breaks a transition spec, so
  the ghost `lapses` stay empty (the `transitionSpecsHold` invariant the
  `native_decide` certificate establishes).
-/

namespace Examples.RaftMachine
open Leanto Examples.Raft Examples.Explore.Raft

deriving instance ReflBEq for Examples.Raft.Role
deriving instance LawfulBEq for Examples.Raft.Role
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

/-! ## Preservation: the protocol keeps well-formed nodes well-formed -/

theorem mem_peers_explicit {i x : Nat} :
    x ∈ (List.range 3).filter (· != i) ↔ x < 3 ∧ x ≠ i := by simp

theorem sorted_foldl_insert_peers : ∀ (l : List Nat) (m : Leanto.Map Nat Nat) (v : Nat),
    m.Sorted → (l.foldl (fun m p => m.insert p v) m).Sorted
  | [], _, _, h => h
  | p :: t, m, v, h => by
      simp only [List.foldl_cons]
      exact sorted_foldl_insert_peers t _ v (Leanto.Map.sorted_insert h p v)

theorem keys_subset_foldl_insert : ∀ (l : List Nat) (m : Leanto.Map Nat Nat) (v : Nat)
    (P : List Nat), (∀ k ∈ m.keys, k ∈ P) → (∀ p ∈ l, p ∈ P) →
    ∀ k ∈ (l.foldl (fun m p => m.insert p v) m).keys, k ∈ P
  | [], _, _, _, hm, _, k, hk => hm k hk
  | p :: t, m, v, P, hm, hl, k, hk => by
      simp only [List.foldl_cons] at hk
      refine keys_subset_foldl_insert t _ v P ?_ (fun q hq => hl q (List.mem_cons_of_mem _ hq)) k hk
      intro j hj
      rw [Leanto.Map.mem_insert] at hj
      rcases hj with rfl | hj
      · exact hl j List.mem_cons_self
      · exact hm j hj

theorem appendFor_bounds {n : Node} {p : Nat} (hid : n.id < 3) (hp : p < 3) (hne : p ≠ n.id) :
    (appendFor n p).src < 3 ∧ (appendFor n p).dst < 3 ∧ (appendFor n p).src ≠ (appendFor n p).dst :=
  ⟨hid, hp, fun e => hne e.symm⟩

theorem replicate_bounds {n : Node} (hid : n.id < 3)
    (hpeers : n.peers = (List.range 3).filter (· != n.id)) :
    ∀ q ∈ replicate n, q.src < 3 ∧ q.dst < 3 ∧ q.src ≠ q.dst := by
  intro q hq
  simp only [replicate, List.mem_map] at hq
  obtain ⟨p, hp, rfl⟩ := hq
  rw [hpeers] at hp
  obtain ⟨hp3, hpne⟩ := mem_peers_explicit.1 hp
  exact appendFor_bounds hid hp3 hpne

theorem advanceCommit_preserves {n : Node} (h : NodeWF n) :
    NodeWF (advanceCommit n) ∧ (advanceCommit n).id = n.id ∧ (advanceCommit n).peers = n.peers := by
  unfold advanceCommit
  dsimp only
  split
  · exact ⟨⟨h.sortedNext, h.sortedMatch, h.keysNext, h.keysMatch⟩, rfl, rfl⟩
  · exact ⟨h, rfl, rfl⟩

theorem becomeLeader_preserves {n : Node} (h : NodeWF n) (hid : n.id < 3)
    (hpeers : n.peers = (List.range 3).filter (· != n.id)) :
    NodeWF (becomeLeader n).1 ∧ (becomeLeader n).1.id = n.id ∧ (becomeLeader n).1.peers = n.peers ∧
      ∀ q ∈ (becomeLeader n).2, q.src < 3 ∧ q.dst < 3 ∧ q.src ≠ q.dst := by
  have hr : NodeWF { n with role := Role.leader, leader := some n.id, nextIndex := n.peers.foldl (fun (m : Leanto.Map Nat Nat) p => m.insert p (n.lastIndex + 1)) {}, matchIndex := n.peers.foldl (fun (m : Leanto.Map Nat Nat) p => m.insert p 0) {} } :=
    ⟨sorted_foldl_insert_peers _ _ _ sorted_empty,
     sorted_foldl_insert_peers _ _ _ sorted_empty,
     keys_subset_foldl_insert _ _ _ _ (fun k hk => (List.not_mem_nil hk).elim) (fun p hp => hp),
     keys_subset_foldl_insert _ _ _ _ (fun k hk => (List.not_mem_nil hk).elim) (fun p hp => hp)⟩
  obtain ⟨h1, h2, h3⟩ := advanceCommit_preserves hr
  exact ⟨h1, h2, h3, replicate_bounds hid hpeers⟩

theorem startElection_preserves {n : Node} (h : NodeWF n) (hid : n.id < 3)
    (hpeers : n.peers = (List.range 3).filter (· != n.id)) :
    NodeWF (startElection n).1 ∧ (startElection n).1.id = n.id ∧ (startElection n).1.peers = n.peers ∧
      ∀ q ∈ (startElection n).2, q.src < 3 ∧ q.dst < 3 ∧ q.src ≠ q.dst := by
  have hr : NodeWF { n with role := Role.candidate, currentTerm := n.currentTerm + 1, votedFor := some n.id, votes := [n.id], leader := none, heard := false } :=
    ⟨h.sortedNext, h.sortedMatch, h.keysNext, h.keysMatch⟩
  unfold startElection
  dsimp only
  by_cases hc : [n.id].length ≥ quorum { n with role := Role.candidate, currentTerm := n.currentTerm + 1, votedFor := some n.id, votes := [n.id], leader := none, heard := false }
  · rw [if_pos hc]
    exact becomeLeader_preserves hr hid hpeers
  · rw [if_neg hc]
    refine ⟨hr, rfl, rfl, ?_⟩
    intro q hq
    simp only [List.mem_map] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    have hp2 : p ∈ n.peers := hp
    rw [hpeers] at hp2
    have hp' : p ∈ (List.range 3).filter (· != n.id) := hp2
    obtain ⟨hp3, hpne⟩ := mem_peers_explicit.1 hp'
    exact ⟨hid, hp3, fun e => hpne e.symm⟩

theorem observeTerm_preserves {n : Node} (h : NodeWF n) (t : Term) :
    NodeWF (observeTerm n t) ∧ (observeTerm n t).id = n.id ∧ (observeTerm n t).peers = n.peers := by
  have h1 := NodeWF_observeTerm h t
  have hid : (observeTerm n t).id = n.id := by unfold observeTerm; split <;> rfl
  have hpeers : (observeTerm n t).peers = n.peers := by unfold observeTerm; split <;> rfl
  exact ⟨h1, hid, hpeers⟩

theorem onRequestVote_preserves {n : Node} (h : NodeWF n) (hid : n.id < 3)
    {src : NodeId} (hsrc1 : src < 3) (hsrc2 : src ≠ n.id) (term : Term) (li : Index) (lt : Term) :
    NodeWF (onRequestVote n src term li lt).1 ∧ (onRequestVote n src term li lt).1.id = n.id ∧
      (onRequestVote n src term li lt).1.peers = n.peers ∧
      ∀ q ∈ (onRequestVote n src term li lt).2, q.src < 3 ∧ q.dst < 3 ∧ q.src ≠ q.dst := by
  cases hv : n.votedFor <;> unfold onRequestVote <;> dsimp only <;> simp only [hv] <;> split <;>
    refine ⟨⟨h.sortedNext, h.sortedMatch, h.keysNext, h.keysMatch⟩, rfl, rfl, ?_⟩ <;>
    · intro q hq
      simp at hq
      subst hq
      exact ⟨hid, hsrc1, fun e => hsrc2 e.symm⟩

theorem onVote_preserves {n : Node} (h : NodeWF n) (hid : n.id < 3)
    (hpeers : n.peers = (List.range 3).filter (· != n.id)) (src : NodeId) (term : Term) (g : Bool) :
    NodeWF (onVote n src term g).1 ∧ (onVote n src term g).1.id = n.id ∧
      (onVote n src term g).1.peers = n.peers ∧
      ∀ q ∈ (onVote n src term g).2, q.src < 3 ∧ q.dst < 3 ∧ q.src ≠ q.dst := by
  unfold onVote
  by_cases hc : (n.role == Role.candidate && term == n.currentTerm && g && !n.votes.contains src) = true
  · rw [if_pos hc]
    dsimp only
    have hr : NodeWF { n with votes := src :: n.votes } :=
      ⟨h.sortedNext, h.sortedMatch, h.keysNext, h.keysMatch⟩
    by_cases hc2 : (src :: n.votes).length ≥ quorum { n with votes := src :: n.votes }
    · rw [if_pos hc2]
      exact becomeLeader_preserves hr hid hpeers
    · rw [if_neg hc2]
      exact ⟨hr, rfl, rfl, by simp⟩
  · rw [if_neg hc]
    exact ⟨h, rfl, rfl, by simp⟩

theorem onAppendEntries_preserves {n : Node} (h : NodeWF n) (hid : n.id < 3)
    {src : NodeId} (hsrc1 : src < 3) (hsrc2 : src ≠ n.id)
    (term : Term) (prevIndex : Index) (prevTerm : Term) (entries : Array Entry) (commit : Index) :
    NodeWF (onAppendEntries n src term prevIndex prevTerm entries commit).1 ∧
      (onAppendEntries n src term prevIndex prevTerm entries commit).1.id = n.id ∧
      (onAppendEntries n src term prevIndex prevTerm entries commit).1.peers = n.peers ∧
      ∀ q ∈ (onAppendEntries n src term prevIndex prevTerm entries commit).2,
        q.src < 3 ∧ q.dst < 3 ∧ q.src ≠ q.dst := by
  unfold onAppendEntries
  by_cases hc : term < n.currentTerm
  · rw [if_pos hc]
    refine ⟨h, rfl, rfl, ?_⟩
    intro q hq
    simp at hq
    subst hq
    exact ⟨hid, hsrc1, fun e => hsrc2 e.symm⟩
  · rw [if_neg hc]
    have hr1 : NodeWF { n with role := Role.follower, leader := some src, heard := true } :=
      ⟨h.sortedNext, h.sortedMatch, h.keysNext, h.keysMatch⟩
    dsimp only
    by_cases hc2 : prevIndex > ({ n with role := Role.follower, leader := some src, heard := true }.lastIndex) || termAt ({ n with role := Role.follower, leader := some src, heard := true }.log) prevIndex != prevTerm
    · rw [if_pos hc2]
      refine ⟨hr1, rfl, rfl, ?_⟩
      intro q hq
      simp at hq
      subst hq
      exact ⟨hid, hsrc1, fun e => hsrc2 e.symm⟩
    · rw [if_neg hc2]
      have hr2 : NodeWF {{ n with role := Role.follower, leader := some src, heard := true } with log := mergeEntries n.log prevIndex entries, commitIndex := max n.commitIndex (min commit (prevIndex + entries.size)) } :=
        ⟨hr1.sortedNext, hr1.sortedMatch, hr1.keysNext, hr1.keysMatch⟩
      refine ⟨hr2, rfl, rfl, ?_⟩
      intro q hq
      simp at hq
      subst hq
      exact ⟨hid, hsrc1, fun e => hsrc2 e.symm⟩

theorem onAppendReply_preserves {n : Node} (h : NodeWF n) (hid : n.id < 3)
    (hpeers : n.peers = (List.range 3).filter (· != n.id))
    {src : NodeId} (hsrc1 : src < 3) (hsrc2 : src ≠ n.id) (hsrcm : src ∈ n.peers)
    (term : Term) (index : Index) (success : Bool) :
    NodeWF (onAppendReply n src term success index).1 ∧
      (onAppendReply n src term success index).1.id = n.id ∧
      (onAppendReply n src term success index).1.peers = n.peers ∧
      ∀ q ∈ (onAppendReply n src term success index).2, q.src < 3 ∧ q.dst < 3 ∧ q.src ≠ q.dst := by
  unfold onAppendReply
  by_cases hc : (n.role != Role.leader || term != n.currentTerm) = true
  · rw [if_pos hc]
    exact ⟨h, rfl, rfl, by simp⟩
  · rw [if_neg hc]
    by_cases hs : success = true
    · rw [if_pos hs]
      have hr : NodeWF { n with matchIndex := n.matchIndex.insert src (max (n.matchIndex.getD src 0) index), nextIndex := n.nextIndex.insert src (max (n.nextIndex.getD src 1) (index + 1)) } :=
        ⟨Leanto.Map.sorted_insert h.sortedNext _ _,
         Leanto.Map.sorted_insert h.sortedMatch _ _,
         fun k hk => by
           rw [Leanto.Map.mem_insert] at hk
           rcases hk with rfl | hk
           · exact hsrcm
           · exact h.keysNext k hk,
         fun k hk => by
           rw [Leanto.Map.mem_insert] at hk
           rcases hk with rfl | hk
           · exact hsrcm
           · exact h.keysMatch k hk⟩
      obtain ⟨h1, h2, h3⟩ := advanceCommit_preserves hr
      exact ⟨h1, h2, h3, by simp⟩
    · rw [if_neg hs]
      have hr : NodeWF { n with nextIndex := n.nextIndex.insert src (max 1 (min (n.nextIndex.getD src 1 - 1) (index + 1))) } :=
        ⟨Leanto.Map.sorted_insert h.sortedNext _ _,
         h.sortedMatch,
         fun k hk => by
           rw [Leanto.Map.mem_insert] at hk
           rcases hk with rfl | hk
           · exact hsrcm
           · exact h.keysNext k hk,
         h.keysMatch⟩
      refine ⟨hr, rfl, rfl, ?_⟩
      intro q hq
      simp at hq
      subst hq
      exact appendFor_bounds hid hsrc1 hsrc2

theorem step_preserves {n : Node} (h : NodeWF n) (hid : n.id < 3)
    (hpeers : n.peers = (List.range 3).filter (· != n.id)) {e : Event}
    (hev : ∀ p : Packet, e = Event.recv p → p.src < 3 ∧ p.src ≠ n.id ∧ p.src ∈ n.peers) :
    NodeWF (Examples.Raft.step n e).1 ∧ (Examples.Raft.step n e).1.id = n.id ∧
      (Examples.Raft.step n e).1.peers = n.peers ∧
      ∀ q ∈ (Examples.Raft.step n e).2, q.src < 3 ∧ q.dst < 3 ∧ q.src ≠ q.dst := by
  cases e with
  | electionTimeout =>
      simp only [Examples.Raft.step]
      by_cases hc : (n.role == Role.leader) = true
      · rw [if_pos hc]
        exact ⟨h, rfl, rfl, by simp⟩
      · rw [if_neg hc]
        by_cases hc2 : n.heard = true
        · rw [if_pos hc2]
          exact ⟨⟨h.sortedNext, h.sortedMatch, h.keysNext, h.keysMatch⟩, rfl, rfl, by simp⟩
        · rw [if_neg hc2]
          exact startElection_preserves h hid hpeers
  | heartbeat =>
      simp only [Examples.Raft.step]
      by_cases hc : (n.role == Role.leader) = true
      · rw [if_pos hc]
        exact ⟨h, rfl, rfl, replicate_bounds hid hpeers⟩
      · rw [if_neg hc]
        exact ⟨h, rfl, rfl, by simp⟩
  | clientRequest cmd =>
      simp only [Examples.Raft.step]
      by_cases hc : (n.role != Role.leader) = true
      · rw [if_pos hc]
        exact ⟨h, rfl, rfl, by simp⟩
      · rw [if_neg hc]
        dsimp only
        have hr : NodeWF { n with log := n.log.push { term := n.currentTerm, cmd } } :=
          ⟨h.sortedNext, h.sortedMatch, h.keysNext, h.keysMatch⟩
        obtain ⟨h1, h2, h3⟩ := advanceCommit_preserves hr
        exact ⟨h1, h2, h3, replicate_bounds (by rw [h2]; exact hid) (by rw [h3, h2]; exact hpeers)⟩
  | recv p =>
      obtain ⟨src, dst, msg⟩ := p
      obtain ⟨h1, h2, h3⟩ := hev { src := src, dst := dst, msg := msg } rfl
      obtain ⟨_, hid_obs, hpeers_obs⟩ := observeTerm_preserves h msg.term
      simp only [Examples.Raft.step]
      cases msg with
      | requestVote t li lt =>
          obtain ⟨hWF, hid2, hpeers2, hpack⟩ := onRequestVote_preserves (NodeWF_observeTerm h _)
            (by rw [hid_obs]; exact hid) h1 (by rw [hid_obs]; exact h2) t li lt
          exact ⟨hWF, hid2.trans hid_obs, hpeers2.trans hpeers_obs, hpack⟩
      | vote t g =>
          obtain ⟨hWF, hid2, hpeers2, hpack⟩ := onVote_preserves (NodeWF_observeTerm h _)
            (by rw [hid_obs]; exact hid)
            (by rw [hpeers_obs, hid_obs]; exact hpeers) src t g
          exact ⟨hWF, hid2.trans hid_obs, hpeers2.trans hpeers_obs, hpack⟩
      | appendEntries t pi pt es c =>
          obtain ⟨hWF, hid2, hpeers2, hpack⟩ := onAppendEntries_preserves (NodeWF_observeTerm h _)
            (by rw [hid_obs]; exact hid) h1 (by rw [hid_obs]; exact h2) t pi pt es c
          exact ⟨hWF, hid2.trans hid_obs, hpeers2.trans hpeers_obs, hpack⟩
      | appendReply t s i =>
          obtain ⟨hWF, hid2, hpeers2, hpack⟩ := onAppendReply_preserves (NodeWF_observeTerm h _)
            (by rw [hid_obs]; exact hid)
            (by rw [hpeers_obs, hid_obs]; exact hpeers)
            h1 (by rw [hid_obs]; exact h2) (by rw [hpeers_obs]; exact h3) t i s
          exact ⟨hWF, hid2.trans hid_obs, hpeers2.trans hpeers_obs, hpack⟩

/-! ## Well-formedness of explorer-reachable states -/

/-- Well-formed explorer states: what `State.init` and `State.send`/`apply`
maintain (as for Paxos, plus Raft's `elections` ghost, the node shape in a
3-node cluster, and the bounds on sent packets). -/
structure WF (s : State) : Prop where
  nodupSent : s.sent.Nodup
  nodupElections : s.elections.Nodup
  sentHashEq : s.sentHash = hashSum s.sent
  nodesHashEq : s.nodesHash = (s.nodes.toList.zipIdx).foldl (fun h p => h + nodeHash p.2 p.1) 0
  nodesWF : ∀ i n, s.nodes[i]? = some n → n.id = i ∧
    n.peers = (List.range cfg.nodes).filter (· != i) ∧ NodeWF n
  nodesLen : s.nodes.size = cfg.nodes
  packetsWF : ∀ p ∈ s.sent, p.src < 3 ∧ p.dst < 3 ∧ p.src ≠ p.dst

theorem hashSum_cons (p : Packet) (l : List Packet) : hashSum (p :: l) = hash p + hashSum l := by
  unfold hashSum
  simp only [List.foldl_cons, Examples.CanonSim.foldl_add_shift hash (0 + hash p)]
  simp

theorem send_wf (s : State) (p : Packet) (hp : p.src < 3 ∧ p.dst < 3 ∧ p.src ≠ p.dst) (h : WF s) :
    WF (s.send p) := by
  unfold State.send
  by_cases hm : p ∈ s.sent
  · simp only [List.contains_iff_mem, hm, decide_true, ↓reduceIte]
    exact h
  · simp only [List.contains_iff_mem, hm, decide_false, ↓reduceIte]
    refine ⟨List.nodup_cons.2 ⟨hm, h.nodupSent⟩, h.nodupElections, ?_, h.nodesHashEq,
      h.nodesWF, h.nodesLen, ?_⟩
    · show s.sentHash + hash p = hashSum (p :: s.sent)
      rw [hashSum_cons, h.sentHashEq, UInt64.add_comm]
    · intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact hp
      · exact h.packetsWF q hq

theorem foldl_send_wf : ∀ (out : List Packet) (s : State),
    (∀ p ∈ out, p.src < 3 ∧ p.dst < 3 ∧ p.src ≠ p.dst) → WF s → WF (out.foldl State.send s)
  | [], _, _, h => h
  | p :: t, s, hb, h => by
      simp only [List.foldl_cons]
      exact foldl_send_wf t _ (fun q hq => hb q (List.mem_cons_of_mem _ hq))
        (send_wf s p (hb p (by simp)) h)

theorem foldl_send_nodes : ∀ (out : List Packet) (s : State),
    (out.foldl State.send s).nodes = s.nodes ∧ (out.foldl State.send s).nodesHash = s.nodesHash ∧
      (out.foldl State.send s).timeouts = s.timeouts ∧ (out.foldl State.send s).elections = s.elections ∧
      (out.foldl State.send s).heartbeats = s.heartbeats ∧ (out.foldl State.send s).requests = s.requests ∧
      (out.foldl State.send s).restarts = s.restarts ∧ (out.foldl State.send s).nodes.size = s.nodes.size
  | [], _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | p :: t, s => by
      simp only [List.foldl_cons]
      have h1 := foldl_send_nodes t (s.send p)
      have h2 : (s.send p).nodes = s.nodes ∧ (s.send p).nodesHash = s.nodesHash ∧
          (s.send p).timeouts = s.timeouts ∧ (s.send p).elections = s.elections ∧
          (s.send p).heartbeats = s.heartbeats ∧ (s.send p).requests = s.requests ∧
          (s.send p).restarts = s.restarts ∧ (s.send p).nodes.size = s.nodes.size := by
        unfold State.send; split <;> simp
      exact ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1,
        h1.2.2.2.1.trans h2.2.2.2.1, h1.2.2.2.2.1.trans h2.2.2.2.2.1,
        h1.2.2.2.2.2.1.trans h2.2.2.2.2.2.1, h1.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.1,
        h1.2.2.2.2.2.2.2.trans h2.2.2.2.2.2.2.2⟩

theorem foldl_plus_shift (a : UInt64) (l : List UInt64) :
    l.foldl (fun h x => h + x) a = a + l.foldl (fun h x => h + x) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih (a + x), ih (0 + x)]
    simp [UInt64.add_assoc]

/-- The sum `mkSt` takes over a node list, from index `k`, by recursion. -/
def nsum : Nat → List Node → UInt64
  | _, [] => 0
  | k, a :: t => nodeHash k a + nsum (k + 1) t

theorem nsum_eq (k : Nat) (l : List Node) :
    (l.zipIdx k).foldl (fun h p => h + nodeHash p.2 p.1) 0 = nsum k l := by
  induction l generalizing k with
  | nil => simp [nsum]
  | cons a t ih =>
    rw [List.zipIdx_cons, List.foldl_cons]
    have := Examples.CanonSim.foldl_add_shift (fun p : Node × Nat => nodeHash p.2 p.1)
      (0 + nodeHash k a) (t.zipIdx (k + 1))
    rw [this, ih (k + 1)]
    simp [nsum, UInt64.zero_add]

theorem nsum_set (l : List Node) (k i : Nat) (hi : i < l.length) (n' : Node) :
    nsum k (l.set i n') = nsum k l - nodeHash (k + i) l[i] + nodeHash (k + i) n' := by
  induction l generalizing k i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero => simp only [List.set_cons_zero, nsum, Nat.add_zero, List.getElem_cons_zero]; grind
    | succ i =>
      have hi' : i < t.length := by simpa using hi
      have hk : k + 1 + i = k + (i + 1) := by omega
      simp only [List.set_cons_succ, nsum, List.getElem_cons_succ]
      rw [ih (k + 1) i hi', hk]
      grind

theorem nsum_range (g : Nat → Node) (m k : Nat) :
    nsum k ((List.range' k m).map g) = ((List.range' k m).map fun i => nodeHash i (g i)).foldl (· + ·) 0 := by
  induction m generalizing k with
  | zero => simp [nsum]
  | succ m ih =>
    rw [List.range'_succ]
    simp only [List.map_cons, nsum, List.foldl_cons, ih (k + 1)]
    rw [foldl_plus_shift (0 + nodeHash k (g k))]
    simp [UInt64.zero_add]

theorem zipIdx_eq_zip_range' : ∀ (l : List Node) (k : Nat),
    l.zipIdx k = l.zip (List.range' k l.length)
  | [], _ => rfl
  | a :: t, k => by
      simp only [List.zipIdx_cons, List.length_cons, List.range'_succ,
        zipIdx_eq_zip_range' t (k + 1)]
      rfl

theorem setNode_wf (s : State) (h : WF s) {i : Nat} {n n' : Node} (hn : s.nodes[i]? = some n)
    (hn' : n'.id = i ∧ n'.peers = (List.range cfg.nodes).filter (· != i) ∧ NodeWF n') :
    WF (s.setNode i n n') := by
  have hnWF_nodes : ∀ j m, (s.nodes.set! i n')[j]? = some m → m.id = j ∧
      m.peers = (List.range cfg.nodes).filter (· != j) ∧ NodeWF m := by
    intro j m hm
    obtain ⟨hi, hget⟩ := Array.getElem?_eq_some_iff.1 hn
    have hset : (s.nodes.set! i n').toList = s.nodes.toList.set i n' := by
      simp [Array.set!_eq_setIfInBounds]
    have hlen : i < s.nodes.toList.length := by simpa using hi
    have h2 : (s.nodes.toList.set i n')[j]? = some m := by
      rw [← hset, Array.getElem?_toList]; exact hm
    rw [List.getElem?_set] at h2
    by_cases hji : j = i
    · subst hji
      simp [hlen] at h2
      have hmn : m = n' := h2.2.symm
      subst hmn
      exact hn'
    · have hne : i ≠ j := fun e => hji e.symm
      simp [hne] at h2
      have hm2 : s.nodes[j]? = some m := h2
      exact h.nodesWF j m hm2
  have hnodesHash : s.nodesHash - nodeHash i n + nodeHash i n' =
      ((s.nodes.set! i n').toList.zipIdx).foldl (fun h p => h + nodeHash p.2 p.1) 0 := by
    obtain ⟨hi, hget⟩ := Array.getElem?_eq_some_iff.1 hn
    have hws : s.nodesHash = nsum 0 s.nodes.toList := by rw [h.nodesHashEq, nsum_eq]
    have hset : (s.nodes.set! i n').toList = s.nodes.toList.set i n' := by
      simp [Array.set!_eq_setIfInBounds]
    have hlen : i < s.nodes.toList.length := by simpa using hi
    have hnn : s.nodes.toList[i] = n := by simpa using hget
    rw [nsum_eq 0, hset, nsum_set _ 0 i hlen, hws]
    simp [hnn]
  have hnodesLen : (s.nodes.set! i n').size = cfg.nodes := by
    have := h.nodesLen
    simpa using this
  unfold State.setNode
  by_cases hc : (n'.role == Role.leader && (n.role != Role.leader || n.currentTerm != n'.currentTerm) &&
      !s.elections.contains (n'.currentTerm, i)) = true
  · rw [if_pos hc]
    have hc3 : s.elections.contains (n'.currentTerm, i) = false := by
      have h2 := (Bool.and_eq_true _ _).mp hc |>.2
      simpa using h2
    refine ⟨h.nodupSent, ?_, h.sentHashEq, hnodesHash, hnWF_nodes, hnodesLen, h.packetsWF⟩
    refine List.nodup_cons.2 ⟨?_, h.nodupElections⟩
    intro hm
    rw [List.contains_iff_mem.2 hm] at hc3
    cases hc3
  · rw [if_neg hc]
    exact ⟨h.nodupSent, h.nodupElections, h.sentHashEq, hnodesHash, hnWF_nodes, hnodesLen,
      h.packetsWF⟩

theorem mem_forIn_subset {α : Type} (p : Packet)
    (f : α → List Ev → Id (ForInStep (List Ev)))
    (hf : ∀ (a : α) (evs : List Ev),
      Ev.deliver p ∈ (match f a evs with | .yield b => b | .done b => b) → Ev.deliver p ∈ evs)
    (l : List α) (evs : List Ev) :
    Ev.deliver p ∈ Id.run (forIn l evs f) → Ev.deliver p ∈ evs := by
  induction l generalizing evs with
  | nil => intro h; simpa using h
  | cons a l ih =>
      intro h
      rw [List.forIn_cons] at h
      cases hr : f a evs with
      | yield b =>
          simp [hr] at h
          apply hf a evs
          rw [hr]
          exact ih _ h
      | done b =>
          simp [hr] at h
          apply hf a evs
          rw [hr]
          exact h

/-- The explorer only lists deliveries of packets already sent. -/
theorem mem_events_deliver {s : State} {p : Packet}
    (h : Ev.deliver p ∈ events cfg s) : p ∈ s.sent := by
  simp [events] at h
  rcases h with h | h
  · have key : Ev.deliver p ∈ ([] : List Ev) := by
      refine mem_forIn_subset p _ ?_ _ _ h
      intro a evs hx
      simp only [Pure.pure] at hx
      by_cases h1 : s.restarts < cfg.restarts <;>
        by_cases h2 : (s.nodes[a]!.role == Role.leader) = true <;>
        by_cases h3 : s.requests < cfg.requests <;>
        by_cases h4 : s.heartbeats < cfg.heartbeats <;>
        by_cases h5 : s.timeouts < cfg.timeouts <;>
        simp_all
    simp at key
  · exact h

theorem apply_wf (s : State) (h : WF s) (i : Nat) (e : Event)
    (hev : ∀ p : Packet, e = Event.recv p → p.dst = i ∧ p.src < 3 ∧ p.src ≠ i) :
    WF (s.apply Examples.Raft.step i e) := by
  unfold State.apply
  cases hn : s.nodes[i]? with
  | none => exact h
  | some n =>
      obtain ⟨hid_eq, hpeers_eq, hnWF⟩ := h.nodesWF i n hn
      have hi3 : i < 3 := by
        have h3 : cfg.nodes = 3 := rfl
        have hlen := h.nodesLen
        have hi : i < s.nodes.size := (Array.getElem?_eq_some_iff.1 hn).1
        omega
      have hpeers3 : n.peers = (List.range 3).filter (· != n.id) := by
        simp [hpeers_eq, hid_eq, cfg]
      have hev' : ∀ p : Packet, e = Event.recv p →
          p.src < 3 ∧ p.src ≠ n.id ∧ p.src ∈ n.peers := by
        intro p hp
        obtain ⟨hdst, hsrc1, hsrc2⟩ := hev p hp
        refine ⟨hsrc1, by rw [hid_eq]; exact hsrc2, ?_⟩
        rw [hpeers_eq]
        exact mem_peers_explicit.2 ⟨hsrc1, hsrc2⟩
      cases hstep : Examples.Raft.step n e with
      | mk n' out =>
        obtain ⟨hWF', hid', hpeers', hpack⟩ :=
          step_preserves hnWF (by rw [hid_eq]; exact hi3) hpeers3 hev'
        have hWF'' : NodeWF n' := by simpa [hstep] using hWF'
        have hid'' : n'.id = i := by simpa [hstep] using hid'.trans hid_eq
        have hpeers'' : n'.peers = (List.range cfg.nodes).filter (· != i) := by
          simpa [hstep] using hpeers'.trans hpeers_eq
        have hset : WF (s.setNode i n n') :=
          setNode_wf s h hn ⟨hid'', hpeers'', hWF''⟩
        simp only [hn, hstep]
        exact foldl_send_wf out (s.setNode i n n') (fun q hq => hpack q (by rw [hstep]; exact hq)) hset

theorem step_wf (s : State) (e : Ev) (h : WF s) (he : e ∈ events cfg s) :
    WF (Examples.Explore.Raft.step Examples.Raft.step s e) := by
  cases e with
  | timeout i =>
      have h2 := apply_wf s h i .electionTimeout (by simp)
      exact ⟨h2.nodupSent, h2.nodupElections, h2.sentHashEq, h2.nodesHashEq, h2.nodesWF,
        h2.nodesLen, h2.packetsWF⟩
  | heartbeat i =>
      have h2 := apply_wf s h i .heartbeat (by simp)
      exact ⟨h2.nodupSent, h2.nodupElections, h2.sentHashEq, h2.nodesHashEq, h2.nodesWF,
        h2.nodesLen, h2.packetsWF⟩
  | request i cmd =>
      have h2 := apply_wf s h i (.clientRequest cmd) (by simp)
      exact ⟨h2.nodupSent, h2.nodupElections, h2.sentHashEq, h2.nodesHashEq, h2.nodesWF,
        h2.nodesLen, h2.packetsWF⟩
  | restart i =>
      cases hn : s.nodes[i]? with
      | none =>
          simp only [Examples.Explore.Raft.step, hn]
          exact ⟨h.nodupSent, h.nodupElections, h.sentHashEq, h.nodesHashEq, h.nodesWF,
            h.nodesLen, h.packetsWF⟩
      | some n =>
          obtain ⟨hid_eq, hpeers_eq, _⟩ := h.nodesWF i n hn
          have hr : NodeWF n.restart :=
            ⟨sorted_empty, sorted_empty,
             fun k hk => (List.not_mem_nil hk).elim,
             fun k hk => (List.not_mem_nil hk).elim⟩
          have h2 := setNode_wf (n' := n.restart) s h hn ⟨hid_eq, hpeers_eq, hr⟩
          simp only [Examples.Explore.Raft.step, hn]
          exact ⟨h2.nodupSent, h2.nodupElections, h2.sentHashEq, h2.nodesHashEq, h2.nodesWF,
            h2.nodesLen, h2.packetsWF⟩
  | deliver p =>
      have hp := mem_events_deliver he
      obtain ⟨h1, h2, h3⟩ := h.packetsWF p hp
      exact apply_wf s h p.dst (.recv p) (fun q hq => by
        injection hq with hqq
        subst hqq
        exact ⟨rfl, h1, h3⟩)

theorem init_wf : WF (State.init cfg) := by
  refine ⟨by simp [State.init], by simp [State.init], by simp [State.init, hashSum], ?_, ?_,
    by simp [State.init], by simp [State.init]⟩
  · simp only [State.init, List.toList_toArray]
    rw [nsum_eq 0, ← nsum_eq 0, zipIdx_eq_zip_range' _ 0]
    simp only [List.length_map, List.length_range, ← List.range_eq_range']
  · intro i n hn
    simp [State.init] at hn
    obtain ⟨hi, hhi, hn_eq⟩ := hn
    have hi_eq : hi = i := by
      obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 hhi
      rw [List.getElem_range] at h2
      exact h2.symm
    subst hi_eq
    subst hn_eq
    refine ⟨rfl, rfl, sorted_empty, sorted_empty, fun k hk => (List.not_mem_nil hk).elim,
      fun k hk => (List.not_mem_nil hk).elim⟩

theorem explReach_wf {s : State} (h : ExplReach s) : WF s := by
  induction h with
  | init => exact init_wf
  | step _ he ih => exact step_wf _ _ ih he

/-! ## The conversion round trip -/

theorem peers_nodup_of_wf {s : State} (h : WF s) {n : Node} (hn : n ∈ s.nodes.toList) :
    n.peers.Nodup := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hn
  have hn2 : s.nodes[i]? = some n := by rwa [Array.getElem?_toList] at hi
  obtain ⟨-, hpeers, -⟩ := h.nodesWF i n hn2
  rw [hpeers]
  exact List.Nodup.sublist List.filter_sublist List.nodup_range

theorem hash_rebuilt {n : Node} (hnd : n.peers.Nodup) :
    hash (nodeOfC (cnodeOf n)) = hash n := by
  show hash (n.id, n.currentTerm, n.votedFor, n.log, n.role, n.commitIndex, n.leader, n.heard,
      n.votes, peerMap n (mapOfPeers n.peers (peerMap n n.nextIndex)),
      peerMap n (mapOfPeers n.peers (peerMap n n.matchIndex))) =
    hash (n.id, n.currentTerm, n.votedFor, n.log, n.role, n.commitIndex, n.leader, n.heard,
      n.votes, peerMap n n.nextIndex, peerMap n n.matchIndex)
  rw [peerMap_mapOfPeers hnd, peerMap_mapOfPeers hnd]

theorem node_beq_rebuilt {n : Node} (hnd : n.peers.Nodup) :
    ((nodeOfC (cnodeOf n)) == n) = true := by
  show ((nodeOfC (cnodeOf n)).id == n.id && (nodeOfC (cnodeOf n)).currentTerm == n.currentTerm &&
    (nodeOfC (cnodeOf n)).votedFor == n.votedFor && (nodeOfC (cnodeOf n)).log == n.log &&
    (nodeOfC (cnodeOf n)).role == n.role && (nodeOfC (cnodeOf n)).commitIndex == n.commitIndex &&
    (nodeOfC (cnodeOf n)).leader == n.leader && (nodeOfC (cnodeOf n)).heard == n.heard &&
    (nodeOfC (cnodeOf n)).votes == n.votes && (nodeOfC (cnodeOf n)).peers == n.peers &&
    peerMap (nodeOfC (cnodeOf n)) (nodeOfC (cnodeOf n)).nextIndex == peerMap n n.nextIndex &&
    peerMap (nodeOfC (cnodeOf n)) (nodeOfC (cnodeOf n)).matchIndex ==
      peerMap n n.matchIndex) = true
  simp only [Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, ?_⟩, ?_⟩
  · show peerMap n (mapOfPeers n.peers (peerMap n n.nextIndex)) = peerMap n n.nextIndex
    exact peerMap_mapOfPeers hnd
  · show peerMap n (mapOfPeers n.peers (peerMap n n.matchIndex)) = peerMap n n.matchIndex
    exact peerMap_mapOfPeers hnd

theorem list_beq_map_rebuilt : ∀ (l : List Node), (∀ n ∈ l, n.peers.Nodup) →
    ((l.map (fun n => nodeOfC (cnodeOf n))) == l) = true
  | [], _ => rfl
  | a :: t, h => by
      show ((nodeOfC (cnodeOf a) == a) && ((t.map (fun n => nodeOfC (cnodeOf n))) == t)) = true
      rw [node_beq_rebuilt (h a (by simp)), list_beq_map_rebuilt t (fun n hn => h n (List.mem_cons_of_mem _ hn))]
      rfl

theorem nodes_beq_rebuilt (s : State) (h : WF s) :
    ((toExplore (ofExplore s)).nodes == s.nodes) = true := by
  have h1 : (toExplore (ofExplore s)).nodes.toList == s.nodes.toList := by
    show ((s.nodes.toList.map cnodeOf).map nodeOfC) == s.nodes.toList
    rw [List.map_map]
    exact list_beq_map_rebuilt s.nodes.toList (fun n hn => peers_nodup_of_wf h hn)
  rwa [← Leanto.Small.AsOp.arrEq] at h1

theorem foldl_nodeHash_map_rebuilt : ∀ (l : List Node) (k : Nat),
    (∀ n ∈ l, n.peers.Nodup) →
    (((l.map (fun n => nodeOfC (cnodeOf n))).zipIdx k).foldl
      (fun h p => h + nodeHash p.2 p.1) 0) =
    ((l.zipIdx k).foldl (fun h p => h + nodeHash p.2 p.1) 0)
  | [], _, _ => rfl
  | a :: t, k, h => by
      have hh : nodeHash k (nodeOfC (cnodeOf a)) = nodeHash k a := by
        unfold nodeHash
        rw [hash_rebuilt (h a (by simp))]
      simp only [List.map_cons, List.zipIdx_cons, List.foldl_cons, hh]
      rw [Examples.CanonSim.foldl_add_shift (fun p : Node × Nat => nodeHash p.2 p.1)
          (0 + nodeHash k a) ((t.map (fun n => nodeOfC (cnodeOf n))).zipIdx (k + 1)),
        Examples.CanonSim.foldl_add_shift (fun p : Node × Nat => nodeHash p.2 p.1)
          (0 + nodeHash k a) (t.zipIdx (k + 1)),
        foldl_nodeHash_map_rebuilt t (k + 1) (fun n hn => h n (List.mem_cons_of_mem _ hn))]

theorem nodesHash_rebuilt (s : State) (h : WF s) :
    (toExplore (ofExplore s)).nodesHash = s.nodesHash := by
  rw [h.nodesHashEq]
  show (((s.nodes.toList.map cnodeOf).map nodeOfC).zipIdx).foldl
      (fun h p => h + nodeHash p.2 p.1) 0 =
    ((s.nodes.toList.zipIdx).foldl (fun h p => h + nodeHash p.2 p.1) 0)
  rw [List.map_map]
  exact foldl_nodeHash_map_rebuilt s.nodes.toList 0 (fun n hn => peers_nodup_of_wf h hn)

/-- The strongest form of (a) for this machine: on every well-formed
state, `toExplore (ofExplore s) == s` under the explorer's own `BEq`. -/
theorem toExplore_ofExplore_beq (s : State) (h : WF s) : toExplore (ofExplore s) == s :=
  toExplore_ofExplore_beq_of_nodes s h.nodupSent h.nodupElections h.sentHashEq
    (nodes_beq_rebuilt s h) (nodesHash_rebuilt s h)

theorem toExplore_ofExplore_beq_of_reach {s : State} (h : ExplReach s) :
    toExplore (ofExplore s) == s := toExplore_ofExplore_beq s (explReach_wf h)

/-! ## (a) `ofExplore` respects the explorer's `BEq` -/

theorem mem_iff_of_length_all {α : Type} [BEq α] [LawfulBEq α] {l₁ l₂ : List α}
    (hnd : l₁.Nodup) (hlen : l₁.length = l₂.length)
    (hsub : ∀ x ∈ l₁, x ∈ l₂) : ∀ x, x ∈ l₁ ↔ x ∈ l₂ := by
  intro x
  refine ⟨hsub x, fun hx => ?_⟩
  refine Classical.byContradiction fun hn => ?_
  have hnd2 : (x :: l₁).Nodup := List.nodup_cons.2 ⟨hn, hnd⟩
  have hss : (x :: l₁) ⊆ l₂ := by
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hx
    · exact hsub y hy
  have := hnd2.length_le_of_subset hss
  simp only [List.length_cons] at this
  omega

theorem cnodeOf_eq_of_node_beq {a b : Node} (h : (a == b) = true) : cnodeOf a = cnodeOf b := by
  have h2 : (a.id == b.id && a.currentTerm == b.currentTerm && a.votedFor == b.votedFor &&
      a.log == b.log && a.role == b.role && a.commitIndex == b.commitIndex &&
      a.leader == b.leader && a.heard == b.heard && a.votes == b.votes && a.peers == b.peers &&
      peerMap a a.nextIndex == peerMap b b.nextIndex &&
      peerMap a a.matchIndex == peerMap b b.matchIndex) = true := h
  simp only [Bool.and_eq_true] at h2
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hid, hterm⟩, hvoted⟩, hlog⟩, hrole⟩, hcommit⟩, hleader⟩, hheard⟩,
    hvotes⟩, hpeers⟩, hnext⟩, hmatch⟩ := h2
  have hlog' : a.log = b.log := by
    have hlog2 : a.log.toList = b.log.toList := beq_iff_eq.1 (by rw [← Leanto.Small.AsOp.arrEq]; exact hlog)
    have this := hlog2
    exact Array.toList_inj.1 this
  simp only [cnodeOf, beq_iff_eq.1 hid, beq_iff_eq.1 hterm, beq_iff_eq.1 hvoted, hlog',
    beq_iff_eq.1 hrole, beq_iff_eq.1 hcommit, beq_iff_eq.1 hleader, beq_iff_eq.1 hheard,
    beq_iff_eq.1 hvotes, beq_iff_eq.1 hpeers, beq_iff_eq.1 hnext, beq_iff_eq.1 hmatch]

theorem map_cnodeOf_eq_of_beq : ∀ {l₁ l₂ : List Node}, (l₁ == l₂) = true →
    l₁.map cnodeOf = l₂.map cnodeOf
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: t, b :: u, h => by
      have h2 : ((a == b) && (t == u)) = true := by
        show ((a :: t) == (b :: u)) = true
        exact h
      simp only [Bool.and_eq_true] at h2
      obtain ⟨h2a, h2t⟩ := h2
      simp only [List.map_cons, cnodeOf_eq_of_node_beq h2a, map_cnodeOf_eq_of_beq h2t]

theorem ofExplore_congr (s t : State) (hs : s.sent.Nodup) (ht : t.sent.Nodup)
    (hes : s.elections.Nodup) (het : t.elections.Nodup) (h : s == t) (l : List String) :
    ofExplore s l = ofExplore t l := by
  rw [state_beq_eq] at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, htimeouts⟩, hheartbeats⟩, hrequests⟩, hrestarts⟩, hnodes⟩,
    hlensent⟩, hsubsent⟩, lenele⟩, hsubele⟩ := h
  have hmem1 : ∀ x, x ∈ s.sent ↔ x ∈ t.sent := mem_iff_of_length_all hs hlensent hsubsent
  have hmem2 : ∀ x, x ∈ s.elections ↔ x ∈ t.elections := mem_iff_of_length_all hes lenele hsubele
  have hc1 : canonPackets s.sent = canonPackets t.sent := by
    rw [canonPackets_eq, canonPackets_eq]
    exact Examples.CanonSim.canonBy_eq_of_mem_iff packetKey (fun a b => packetKey_inj) hmem1
  have hc2 : canonElections s.elections = canonElections t.elections :=
    canonElections_eq_of_mem_iff hmem2
  have hnodesMap : s.nodes.toList.map cnodeOf = t.nodes.toList.map cnodeOf := by
    have h2 : (s.nodes.toList == t.nodes.toList) = true := by
      rw [← Leanto.Small.AsOp.arrEq]; exact hnodes
    exact map_cnodeOf_eq_of_beq h2
  simp only [ofExplore, hc1, hc2, hnodesMap, htimeouts, hheartbeats, hrequests, hrestarts]

/-! ## The rebuilt node is related to the original -/

theorem rel_rebuilt {n : Node} (h : NodeWF n) (hnd : n.peers.Nodup) :
    NodeRel (nodeOfC (cnodeOf n)) n :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    get?_mapOfPeers_peerMap_all hnd h.sortedNext h.keysNext,
    get?_mapOfPeers_peerMap_all hnd h.sortedMatch h.keysMatch⟩

theorem keys_subset_foldl_insertStep : ∀ (l : List (Nat × Option Nat))
    (m : Leanto.Map Nat Nat) (P : List Nat),
    (∀ k ∈ m.keys, k ∈ P) → (∀ p ∈ l, p.1 ∈ P) →
    ∀ k ∈ (l.foldl (fun m pv => match pv.2 with
      | some v => m.insert pv.1 v | none => m) m).keys, k ∈ P
  | [], _, _, hm, _, k, hk => hm k hk
  | (_, none) :: t, m, P, hm, hl, k, hk =>
      keys_subset_foldl_insertStep t m P hm (fun p hp => hl p (List.mem_cons_of_mem _ hp)) k hk
  | (a, some v) :: t, m, P, hm, hl, k, hk => by
      simp only [List.foldl_cons] at hk
      refine keys_subset_foldl_insertStep t _ P ?_
        (fun p hp => hl p (List.mem_cons_of_mem _ hp)) k hk
      intro j hj
      rw [Leanto.Map.mem_insert] at hj
      rcases hj with rfl | hj
      · exact hl (j, some v) List.mem_cons_self
      · exact hm j hj

theorem NodeWF_rebuilt {n : Node} (h : NodeWF n) : NodeWF (nodeOfC (cnodeOf n)) :=
  ⟨foldl_insertStep_sorted _ _ sorted_empty,
   foldl_insertStep_sorted _ _ sorted_empty,
   keys_subset_foldl_insertStep _ _ _ (fun k hk => (List.not_mem_nil hk).elim)
     (fun p hp => fst_mem_zip_aux hp),
   keys_subset_foldl_insertStep _ _ _ (fun k hk => (List.not_mem_nil hk).elim)
     (fun p hp => fst_mem_zip_aux hp)⟩

theorem cnodeOf_rebuilt {n : Node} (hnd : n.peers.Nodup) :
    cnodeOf (nodeOfC (cnodeOf n)) = cnodeOf n := by
  simp only [cnodeOf, nodeOfC]
  congr 1
  · show peerMap n (mapOfPeers n.peers (peerMap n n.nextIndex)) = peerMap n n.nextIndex
    exact peerMap_mapOfPeers hnd
  · show peerMap n (mapOfPeers n.peers (peerMap n n.matchIndex)) = peerMap n n.matchIndex
    exact peerMap_mapOfPeers hnd

theorem cnodeOf_eq_of_rel {a b : Node} (h : NodeRel a b) : cnodeOf a = cnodeOf b := by
  simp only [cnodeOf, h.id, h.peers, h.currentTerm, h.votedFor, h.log, h.role, h.commitIndex,
    h.leader, h.heard, h.votes]
  congr 1
  · unfold peerMap
    rw [h.peers]
    exact List.map_congr_left fun k _ => h.nextEq k
  · unfold peerMap
    rw [h.peers]
    exact List.map_congr_left fun k _ => h.matchEq k

/-- Two explorer states with the same node canonical forms, the same sets
of sent packets and elections, and the same counters have the same
canonical state. -/
theorem ofExplore_eq_of {s t : State} (hlen : s.nodes.size = t.nodes.size)
    (hcnode : ∀ (j : Nat) (a b : Node), s.nodes[j]? = some a → t.nodes[j]? = some b → cnodeOf a = cnodeOf b)
    (hmem : ∀ x, x ∈ s.sent ↔ x ∈ t.sent)
    (hemem : ∀ x, x ∈ s.elections ↔ x ∈ t.elections)
    (htime : s.timeouts = t.timeouts) (hbeat : s.heartbeats = t.heartbeats)
    (hreq : s.requests = t.requests) (hrest : s.restarts = t.restarts)
    (l : List String) : ofExplore s l = ofExplore t l := by
  have hnodesMap : s.nodes.toList.map cnodeOf = t.nodes.toList.map cnodeOf := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i h1 h2
      simp only [List.getElem_map]
      have h1' : i < s.nodes.toList.length := by simpa using h1
      have h2' : i < t.nodes.toList.length := by simpa using h2
      apply hcnode i
      · rw [← Array.getElem?_toList]
        exact List.getElem?_eq_getElem h1'
      · rw [← Array.getElem?_toList]
        exact List.getElem?_eq_getElem h2'
  have hc1 : canonPackets s.sent = canonPackets t.sent := by
    rw [canonPackets_eq, canonPackets_eq]
    exact Examples.CanonSim.canonBy_eq_of_mem_iff packetKey (fun a b => packetKey_inj) hmem
  have hc2 : canonElections s.elections = canonElections t.elections :=
    canonElections_eq_of_mem_iff hemem
  simp only [ofExplore, hc1, hc2, hnodesMap, htime, hbeat, hreq, hrest]

/-! ## The explorer's step does not depend on map shapes -/

theorem mem_send {s : State} {p x : Packet} : x ∈ (s.send p).sent ↔ x ∈ s.sent ∨ x = p := by
  unfold State.send
  by_cases hm : p ∈ s.sent
  · simp only [List.contains_iff_mem, hm, decide_true, ↓reduceIte]
    constructor
    · exact .inl
    · rintro (h | rfl) <;> assumption
  · simp [List.contains_iff_mem, hm, or_comm]

theorem mem_foldl_send (out : List Packet) (s : State) (x : Packet) :
    x ∈ (out.foldl State.send s).sent ↔ x ∈ s.sent ∨ x ∈ out := by
  induction out generalizing s with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons, ih, mem_send, List.mem_cons]
    grind

theorem setNode_rel {s t : State} {i : Nat} {a b a' b' : Node}
    (hrel : NodeRel a b) (hrel' : NodeRel a' b')
    (hcnode : ∀ (j : Nat), j ≠ i → ∀ (x y : Node), s.nodes[j]? = some x → t.nodes[j]? = some y →
      cnodeOf x = cnodeOf y)
    (hemem : ∀ x, x ∈ s.elections ↔ x ∈ t.elections) :
    (∀ (j : Nat) (x y : Node), (s.setNode i a a').nodes[j]? = some x →
      (t.setNode i b b').nodes[j]? = some y → cnodeOf x = cnodeOf y) ∧
    (∀ x, x ∈ (s.setNode i a a').elections ↔ x ∈ (t.setNode i b b').elections) := by
  have hset_s : (s.nodes.set! i a').toList = s.nodes.toList.set i a' := by
    simp [Array.set!_eq_setIfInBounds]
  have hset_t : (t.nodes.set! i b').toList = t.nodes.toList.set i b' := by
    simp [Array.set!_eq_setIfInBounds]
  have hcont : s.elections.contains (a'.currentTerm, i) =
      t.elections.contains (b'.currentTerm, i) := by
    rw [hrel'.currentTerm]
    by_cases hm : (b'.currentTerm, i) ∈ s.elections
    · rw [List.contains_iff_mem.2 hm, List.contains_iff_mem.2 ((hemem _).1 hm)]
    · have hm2 : (b'.currentTerm, i) ∉ t.elections := fun hmt => hm ((hemem _).2 hmt)
      simp [List.contains_iff_mem, hm, hm2]
  have hcond : (a'.role == Role.leader && (a.role != Role.leader || a.currentTerm != a'.currentTerm) &&
        !s.elections.contains (a'.currentTerm, i)) =
      (b'.role == Role.leader && (b.role != Role.leader || b.currentTerm != b'.currentTerm) &&
        !t.elections.contains (b'.currentTerm, i)) := by
    rw [hcont, hrel'.role, hrel.role, hrel.currentTerm, hrel'.currentTerm]
  constructor
  · intro j x y hx hy
    have hx2 : (s.nodes.toList.set i a')[j]? = some x := by
      have h1 : (s.setNode i a a').nodes.toList = s.nodes.toList.set i a' := by
        unfold State.setNode; dsimp only; split <;> exact hset_s
      rw [← h1, Array.getElem?_toList]
      exact hx
    have hy2 : (t.nodes.toList.set i b')[j]? = some y := by
      have h1 : (t.setNode i b b').nodes.toList = t.nodes.toList.set i b' := by
        unfold State.setNode; dsimp only; split <;> exact hset_t
      rw [← h1, Array.getElem?_toList]
      exact hy
    rw [List.getElem?_set] at hx2 hy2
    by_cases hji : j = i
    · subst hji
      by_cases hlt : j < s.nodes.toList.length
      · by_cases hlt2 : j < t.nodes.toList.length
        · simp only [eq_self_iff_true, hlt, hlt2, ↓reduceIte, Option.some.injEq] at hx2 hy2
          rw [← hx2, ← hy2]
          exact cnodeOf_eq_of_rel hrel'
        · simp only [eq_self_iff_true, hlt2, ↓reduceIte] at hy2
          cases hy2
      · simp only [eq_self_iff_true, hlt, ↓reduceIte] at hx2
        cases hx2
    · have hij : i ≠ j := fun e => hji e.symm
      simp only [hij, ↓reduceIte] at hx2 hy2
      have hx3 : s.nodes[j]? = some x := by
        rw [← Array.getElem?_toList]; exact hx2
      have hy3 : t.nodes[j]? = some y := by
        rw [← Array.getElem?_toList]; exact hy2
      exact hcnode j hji x y hx3 hy3
  · intro x
    unfold State.setNode
    dsimp only
    by_cases hc : (a'.role == Role.leader && (a.role != Role.leader ||
        a.currentTerm != a'.currentTerm) && !s.elections.contains (a'.currentTerm, i)) = true
    · rw [if_pos hc, if_pos (by rw [← hcond]; exact hc)]
      simp only [List.mem_cons]
      constructor
      · rintro (rfl | h)
        · exact Or.inl (by rw [hrel'.currentTerm])
        · exact Or.inr ((hemem x).1 h)
      · rintro (rfl | h)
        · exact Or.inl (by rw [hrel'.currentTerm])
        · exact Or.inr ((hemem x).2 h)
    · rw [if_neg hc, if_neg (by rw [← hcond]; exact hc)]
      exact hemem x

theorem apply_rel {s t : State} (hlen : s.nodes.size = t.nodes.size)
    (hnode : ∀ (i : Nat) (a b : Node), s.nodes[i]? = some a → t.nodes[i]? = some b →
      NodeRel a b ∧ NodeWF a ∧ NodeWF b ∧ cnodeOf a = cnodeOf b)
    (hmem : ∀ x, x ∈ s.sent ↔ x ∈ t.sent)
    (hemem : ∀ x, x ∈ s.elections ↔ x ∈ t.elections)
    (htime : s.timeouts = t.timeouts) (hbeat : s.heartbeats = t.heartbeats)
    (hreq : s.requests = t.requests) (hrest : s.restarts = t.restarts)
    (i : Nat) (e : Event) :
    (∀ (j : Nat) (x y : Node), (s.apply Examples.Raft.step i e).nodes[j]? = some x →
      (t.apply Examples.Raft.step i e).nodes[j]? = some y → cnodeOf x = cnodeOf y) ∧
    (∀ x, x ∈ (s.apply Examples.Raft.step i e).sent ↔ x ∈ (t.apply Examples.Raft.step i e).sent) ∧
    (∀ x, x ∈ (s.apply Examples.Raft.step i e).elections ↔
      x ∈ (t.apply Examples.Raft.step i e).elections) ∧
    (s.apply Examples.Raft.step i e).timeouts = (t.apply Examples.Raft.step i e).timeouts ∧
    (s.apply Examples.Raft.step i e).heartbeats = (t.apply Examples.Raft.step i e).heartbeats ∧
    (s.apply Examples.Raft.step i e).requests = (t.apply Examples.Raft.step i e).requests ∧
    (s.apply Examples.Raft.step i e).restarts = (t.apply Examples.Raft.step i e).restarts ∧
    (s.apply Examples.Raft.step i e).nodes.size = (t.apply Examples.Raft.step i e).nodes.size := by
  unfold State.apply
  cases hs : s.nodes[i]? with
  | none =>
    cases ht : t.nodes[i]? with
    | none =>
      simp only [hs, ht]
      exact ⟨fun j x y hx hy => (hnode j x y hx hy).2.2.2, hmem, hemem, htime, hbeat, hreq,
        hrest, hlen⟩
    | some b =>
      have hi_t : i < t.nodes.size := (Array.getElem?_eq_some_iff.1 ht).1
      have hle : s.nodes.size ≤ i := Array.getElem?_eq_none_iff.1 hs
      exfalso; omega
  | some a =>
    cases ht : t.nodes[i]? with
    | none =>
      have hi_s : i < s.nodes.size := (Array.getElem?_eq_some_iff.1 hs).1
      have hle : t.nodes.size ≤ i := Array.getElem?_eq_none_iff.1 ht
      exfalso; omega
    | some b =>
      obtain ⟨hrel, haWF, hbWF, -⟩ := hnode i a b hs ht
      cases hstep_a : Examples.Raft.step a e with
      | mk a' outa =>
        cases hstep_b : Examples.Raft.step b e with
        | mk b' outb =>
          have hrel' : NodeRel a' b' := by
            simpa [hstep_a, hstep_b] using (step_rel hrel haWF hbWF e).1
          have hpack : outa = outb := by
            simpa [hstep_a, hstep_b] using (step_rel hrel haWF hbWF e).2
          have hset := setNode_rel (i := i) hrel hrel'
            (fun j _ x y hx hy => (hnode j x y hx hy).2.2.2) hemem
          have hfold_s := foldl_send_nodes outa (s.setNode i a a')
          have hfold_t := foldl_send_nodes outb (t.setNode i b b')
          have hsent_s : (s.setNode i a a').sent = s.sent := by
            unfold State.setNode; dsimp only; split <;> rfl
          have hsent_t : (t.setNode i b b').sent = t.sent := by
            unfold State.setNode; dsimp only; split <;> rfl
          have htime_s : (s.setNode i a a').timeouts = s.timeouts := by
            unfold State.setNode; dsimp only; split <;> rfl
          have htime_t : (t.setNode i b b').timeouts = t.timeouts := by
            unfold State.setNode; dsimp only; split <;> rfl
          have hbeat_s : (s.setNode i a a').heartbeats = s.heartbeats := by
            unfold State.setNode; dsimp only; split <;> rfl
          have hbeat_t : (t.setNode i b b').heartbeats = t.heartbeats := by
            unfold State.setNode; dsimp only; split <;> rfl
          have hreq_s : (s.setNode i a a').requests = s.requests := by
            unfold State.setNode; dsimp only; split <;> rfl
          have hreq_t : (t.setNode i b b').requests = t.requests := by
            unfold State.setNode; dsimp only; split <;> rfl
          have hrest_s : (s.setNode i a a').restarts = s.restarts := by
            unfold State.setNode; dsimp only; split <;> rfl
          have hrest_t : (t.setNode i b b').restarts = t.restarts := by
            unfold State.setNode; dsimp only; split <;> rfl
          have hsize_s : (s.setNode i a a').nodes.size = s.nodes.size := by
            unfold State.setNode; dsimp only; split <;> simp
          have hsize_t : (t.setNode i b b').nodes.size = t.nodes.size := by
            unfold State.setNode; dsimp only; split <;> simp
          simp only [hs, ht, hstep_a, hstep_b]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro j x y hx hy
            rw [hfold_s.1] at hx
            rw [hfold_t.1] at hy
            exact hset.1 j x y hx hy
          · intro x
            rw [mem_foldl_send, mem_foldl_send, hsent_s, hsent_t, hmem x, hpack]
          · intro x
            rw [hfold_s.2.2.2.1, hfold_t.2.2.2.1]
            exact hset.2 x
          · rw [hfold_s.2.2.1, hfold_t.2.2.1, htime_s, htime_t]
            exact htime
          · rw [hfold_s.2.2.2.2.1, hfold_t.2.2.2.2.1, hbeat_s, hbeat_t]
            exact hbeat
          · rw [hfold_s.2.2.2.2.2.1, hfold_t.2.2.2.2.2.1, hreq_s, hreq_t]
            exact hreq
          · rw [hfold_s.2.2.2.2.2.2.1, hfold_t.2.2.2.2.2.2.1, hrest_s, hrest_t]
            exact hrest
          · rw [hfold_s.2.2.2.2.2.2.2, hfold_t.2.2.2.2.2.2.2, hsize_s, hsize_t]
            exact hlen

theorem step_congr {s t : State} (hlen : s.nodes.size = t.nodes.size)
    (hnode : ∀ (i : Nat) (a b : Node), s.nodes[i]? = some a → t.nodes[i]? = some b →
      NodeRel a b ∧ NodeWF a ∧ NodeWF b ∧ cnodeOf a = cnodeOf b)
    (hmem : ∀ x, x ∈ s.sent ↔ x ∈ t.sent)
    (hemem : ∀ x, x ∈ s.elections ↔ x ∈ t.elections)
    (htime : s.timeouts = t.timeouts) (hbeat : s.heartbeats = t.heartbeats)
    (hreq : s.requests = t.requests) (hrest : s.restarts = t.restarts)
    (e : Ev) (l : List String) :
    ofExplore (Examples.Explore.Raft.step Examples.Raft.step s e) l =
      ofExplore (Examples.Explore.Raft.step Examples.Raft.step t e) l := by
  cases e with
  | timeout i =>
      have h := apply_rel hlen hnode hmem hemem htime hbeat hreq hrest i .electionTimeout
      exact ofExplore_eq_of (s := Examples.Explore.Raft.step Examples.Raft.step s (.timeout i))
        (t := Examples.Explore.Raft.step Examples.Raft.step t (.timeout i))
        h.2.2.2.2.2.2.2 h.1 h.2.1 h.2.2.1 (by show s.timeouts + 1 = t.timeouts + 1; rw [htime]) h.2.2.2.2.1
        h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 l
  | heartbeat i =>
      have h := apply_rel hlen hnode hmem hemem htime hbeat hreq hrest i .heartbeat
      exact ofExplore_eq_of (s := Examples.Explore.Raft.step Examples.Raft.step s (.heartbeat i))
        (t := Examples.Explore.Raft.step Examples.Raft.step t (.heartbeat i))
        h.2.2.2.2.2.2.2 h.1 h.2.1 h.2.2.1 h.2.2.2.1 (by show s.heartbeats + 1 = t.heartbeats + 1; rw [hbeat])
        h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 l
  | request i cmd =>
      have h := apply_rel hlen hnode hmem hemem htime hbeat hreq hrest i (.clientRequest cmd)
      exact ofExplore_eq_of (s := Examples.Explore.Raft.step Examples.Raft.step s (.request i cmd))
        (t := Examples.Explore.Raft.step Examples.Raft.step t (.request i cmd))
        h.2.2.2.2.2.2.2 h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
        (by show s.requests + 1 = t.requests + 1; rw [hreq]) h.2.2.2.2.2.2.1 l
  | restart i =>
      cases hs : s.nodes[i]? with
      | none =>
        cases ht : t.nodes[i]? with
        | none =>
          simp only [Examples.Explore.Raft.step, hs, ht]
          exact ofExplore_eq_of hlen (fun j x y hx hy => (hnode j x y hx hy).2.2.2) hmem hemem
            htime hbeat hreq hrest l
        | some b =>
          have hi_t : i < t.nodes.size := (Array.getElem?_eq_some_iff.1 ht).1
          have hi_s : i < s.nodes.size := hlen ▸ hi_t
          have hle : s.nodes.size ≤ i := Array.getElem?_eq_none_iff.1 hs
          exact absurd hi_s (fun h => Nat.not_succ_le_self _ (Nat.le_trans h hle))
      | some a =>
        cases ht : t.nodes[i]? with
        | none =>
          have hi_s : i < s.nodes.size := (Array.getElem?_eq_some_iff.1 hs).1
          have hi_t : i < t.nodes.size := hlen.symm ▸ hi_s
          have hle : t.nodes.size ≤ i := Array.getElem?_eq_none_iff.1 ht
          exact absurd hi_t (fun h => Nat.not_succ_le_self _ (Nat.le_trans h hle))
        | some b =>
          obtain ⟨hrel, -, -, -⟩ := hnode i a b hs ht
          have hrel' : NodeRel a.restart b.restart :=
            ⟨hrel.id, hrel.peers, hrel.currentTerm, hrel.votedFor, hrel.log, rfl, rfl, rfl, rfl,
              rfl, fun k => rfl, fun k => rfl⟩
          have hset := setNode_rel (i := i) hrel hrel'
            (fun j _ x y hx hy => (hnode j x y hx hy).2.2.2) hemem
          have hsize_s : (s.setNode i a a.restart).nodes.size = s.nodes.size := by
            unfold State.setNode; dsimp only; split <;> simp
          have hsize_t : (t.setNode i b b.restart).nodes.size = t.nodes.size := by
            unfold State.setNode; dsimp only; split <;> simp
          simp only [Examples.Explore.Raft.step, hs, ht]
          exact ofExplore_eq_of (s := { s.setNode i a a.restart with restarts := s.restarts + 1 })
            (t := { t.setNode i b b.restart with restarts := t.restarts + 1 }) (by
            show (s.setNode i a a.restart).nodes.size = (t.setNode i b b.restart).nodes.size
            rw [hsize_s, hsize_t]; exact hlen) hset.1 hmem hset.2
            htime hbeat hreq (by show s.restarts + 1 = t.restarts + 1; rw [hrest]) l
  | deliver p =>
      have h := apply_rel hlen hnode hmem hemem htime hbeat hreq hrest p.dst (.recv p)
      exact ofExplore_eq_of h.2.2.2.2.2.2.2 h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
        h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 l

/-! ## The machine's step is the explorer's step on the original state -/

theorem stepSt_ofExplore (s : State) (hs : WF s) (e : Ev)
    (hen : e ∈ events cfg (toExplore (ofExplore s))) :
    ∃ l, stepSt (ofExplore s) e =
      some (ofExplore (Examples.Explore.Raft.step Examples.Raft.step s e) l) := by
  obtain ⟨l, hl⟩ := stepSt_of_enabled (ofExplore s) e hen
  refine ⟨l, hl.trans ?_⟩
  congr 1
  apply step_congr
  · simp [toExplore, ofExplore, mkSt]
  · intro i a b ha hb
    have hab : a = nodeOfC (cnodeOf b) := by
      have h1 : (toExplore (ofExplore s)).nodes.toList[i]? = some a := by
        rw [Array.getElem?_toList]; exact ha
      have h2 : s.nodes.toList[i]? = some b := by
        rw [Array.getElem?_toList]; exact hb
      simp only [toExplore, ofExplore, mkSt, Array.toArray_toList, List.map_map, List.getElem?_map,
        h2, Option.map_some] at h1
      exact (Option.some.inj h1).symm
    obtain ⟨-, -, hbWF⟩ := hs.nodesWF i b hb
    have hnd : b.peers.Nodup := peers_nodup_of_wf hs
      (List.mem_iff_getElem?.2 ⟨i, by rw [Array.getElem?_toList]; exact hb⟩)
    rw [hab]
    refine ⟨?_, NodeWF_rebuilt hbWF, hbWF, ?_⟩
    · exact rel_rebuilt hbWF hnd
    · exact cnodeOf_rebuilt hnd
  · intro x; exact canonPackets_mem
  · intro x; exact canonElections_mem
  · rfl
  · rfl
  · rfl
  · rfl

/-- What `Faithful` still needs once the step congruence above is used: the
three facts that are about the protocol or the explorer's `events` loop, and
so are only checked (`tests/machine/canon.sh`), not proved here:

* `hin`: the machine's input list covers every event the explorer lists
  (the alphabet is complete for the bounds);
* `henabled`: the machine's step is enabled at `toExplore (ofExplore s)`
  exactly on the explorer's events at `s`;
* `hlapse`: no step of `Examples.Raft.step` breaks a transition spec, so
  the ghost `lapses` stay empty. -/
structure Residual : Prop where
  hin : ∀ s, ExplReach s → ∀ e ∈ events cfg s, e ∈ raftElection.inputs
  henabled : ∀ s, ExplReach s → ∀ e,
    e ∈ events cfg (toExplore (ofExplore s)) ↔ e ∈ events cfg s
  hlapse : ∀ s, ExplReach s → ∀ e ∈ events cfg s, ∀ l,
    stepSt (ofExplore s) e = some (ofExplore (Examples.Explore.Raft.step Examples.Raft.step s e) l) →
      l = []

/-- The one invariant with an explorer counterpart agrees on every state. -/
theorem electionSafe_ofExplore (s : State) : electionSafe (ofExplore s) = electionSafety s := by
  have hm : ∀ x, x ∈ canonElections s.elections ↔ x ∈ s.elections := fun x => canonElections_mem
  have hall : ∀ (a : Nat × Nat), (canonElections s.elections).all (fun b => a.1 != b.1 || a.2 == b.2) =
      s.elections.all (fun b => a.1 != b.1 || a.2 == b.2) := by
    intro a
    by_cases h1 : (canonElections s.elections).all (fun b => a.1 != b.1 || a.2 == b.2) = true
    · have h2 : s.elections.all (fun b => a.1 != b.1 || a.2 == b.2) = true := by
        rw [List.all_eq_true] at h1 ⊢
        exact fun b hb => h1 b ((hm b).2 hb)
      rw [h1, h2]
    · have h2 : ¬ s.elections.all (fun b => a.1 != b.1 || a.2 == b.2) = true := by
        rw [List.all_eq_true] at h1 ⊢
        intro hs2
        apply h1
        intro b hb
        exact hs2 b ((hm b).1 hb)
      simp [h1, h2]
  show (canonElections s.elections).all
      (fun a => (canonElections s.elections).all (fun b => a.1 != b.1 || a.2 == b.2)) =
    s.elections.all (fun a => s.elections.all (fun b => a.1 != b.1 || a.2 == b.2))
  by_cases h1 : (canonElections s.elections).all
      (fun a => (canonElections s.elections).all (fun b => a.1 != b.1 || a.2 == b.2)) = true
  · have h2 : s.elections.all (fun a => s.elections.all (fun b => a.1 != b.1 || a.2 == b.2)) =
        true := by
      rw [List.all_eq_true] at h1 ⊢
      intro a ha
      rw [← hall a]
      exact h1 a ((hm a).2 ha)
    rw [h1, h2]
  · have h2 : ¬ s.elections.all (fun a => s.elections.all (fun b => a.1 != b.1 || a.2 == b.2)) =
        true := by
      rw [List.all_eq_true] at h1 ⊢
      intro hs2
      apply h1
      intro a ha
      rw [hall a]
      exact hs2 a ((hm a).1 ha)
    simp [h1, h2]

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

theorem faithful_of_residual (r : Residual) : Faithful where
  hin := r.hin
  hfwd s hs e he := by
    obtain ⟨l, hl⟩ := stepSt_ofExplore s (explReach_wf hs) e ((r.henabled s hs e).2 he)
    rw [show l = [] from r.hlapse s hs e he l hl] at hl
    exact hl
  hback s hs e _ hsome := (r.henabled s hs e).1 ((stepSt_isSome_iff _ e).1 hsome)


end Examples.RaftMachine
