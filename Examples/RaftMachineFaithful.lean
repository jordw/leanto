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
