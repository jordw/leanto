import Examples.PaxosMachine
import Examples.CanonSim

/-!
# The canonical Paxos machine against the explorer's

What is proved here about `Examples.PaxosMachine` and what is not.

Proved (no `sorry`, no `native_decide`; core Lean only):

* (a) `explReach_wf`, `toExplore_ofExplore_beq_of_reach`: every state the
  explorer reaches is well-formed (`WF`: `sent` without duplicates,
  `sentHash` and `nodesHash` the sums they are maintained as; by induction
  over the explorer's step, `init_wf`, `apply_wf`), and for a well-formed
  `s`, `toExplore (ofExplore s) == s` under the explorer's own `BEq`
  (`toExplore_ofExplore_beq`);
* (a) `ofExplore_congr`: `s == t → ofExplore s l = ofExplore t l` for
  states with duplicate-free `sent` (uses that `packetKey` is injective,
  `packetKey_inj`, so sorting by it and deduplicating gives one list per
  set of packets: `Examples.CanonSim.canonBy_eq_of_mem_iff`);
* (b) `stepSt_isSome_iff`, `stepSt_of_enabled`, `stepSt_ofExplore`: an
  input is enabled at a canonical state exactly when the explorer's
  `enabled` says so at `toExplore` of it, and then the machine's step is
  `ofExplore` of the explorer's own `step` on the original `s` (plus the
  ghost `lapses`), by `step_congr`: the explorer's step does not depend on
  the order of `sent`;
* (c) `reachable_iff`, `faithful_of_residual`, `agreementInv_ofExplore`:
  given `Residual`, the machine's reachable states are exactly `ofExplore`
  of the explorer's reachable states, and the one invariant with an
  explorer counterpart, `agreement`, agrees.

Not proved, only checked (`tests/machine/canon.sh`, on every reachable
state): the three fields of `Residual`:

* `hin`: the machine's input list covers every event the explorer lists;
* `henabled`: the machine's direct `enabled` predicate is the explorer's
  `events` list (a `for`/`mut` do-block; unfolding it is the blocker);
* `hlapse`: no step of `Examples.Paxos.step` breaks a transition spec, so
  the ghost `lapses` stay empty (this is what the `native_decide`
  certificate's `transitionSpecsHold` establishes).
-/

namespace Examples.PaxosMachine
open Leanto Examples.Paxos Examples.Explore.Paxos
open Examples.CanonSim (foldl_add_shift)

deriving instance ReflBEq for Ballot
deriving instance LawfulBEq for Ballot
deriving instance ReflBEq for Phase
deriving instance LawfulBEq for Phase
deriving instance ReflBEq for Examples.Paxos.Msg
deriving instance LawfulBEq for Examples.Paxos.Msg
deriving instance ReflBEq for Examples.Paxos.Packet
deriving instance LawfulBEq for Examples.Paxos.Packet
deriving instance ReflBEq for Examples.Paxos.Node
deriving instance LawfulBEq for Examples.Paxos.Node
deriving instance ReflBEq for Ev
deriving instance LawfulBEq for Ev

abbrev ExplReach := Examples.CanonSim.ExplReach (State.init cfg) (events cfg)
  (Examples.Explore.Paxos.step Examples.Paxos.step)

/-! ## (b) The step commutes -/

theorem stepSt_isSome_iff (c : St) (e : Ev) :
    (stepSt cfg Examples.Paxos.step c e).isSome = true ↔ enabled cfg (toExplore c) e = true := by
  unfold stepSt
  by_cases h : enabled cfg (toExplore c) e = true <;> simp [h]

theorem stepSt_of_enabled (c : St) (e : Ev) (h : enabled cfg (toExplore c) e = true) :
    ∃ l, stepSt cfg Examples.Paxos.step c e =
      some (ofExplore (Examples.Explore.Paxos.step Examples.Paxos.step (toExplore c) e) l) := by
  unfold stepSt
  simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  exact ⟨_, rfl⟩

/-! ## (a) The conversion round trip -/

/-- The sum of `hash` over a list, as `sentHash` is kept. -/
def hashSum (l : List Packet) : UInt64 := l.foldl (fun h p => h + hash p) 0

theorem hashSum_perm {l₁ l₂ : List Packet} (h : l₁.Perm l₂) : hashSum l₁ = hashSum l₂ :=
  Examples.CanonSim.foldl_add_perm hash h

theorem canonPackets_eq (ps : List Packet) : canonPackets ps = Examples.CanonSim.canonBy packetKey ps := by
  have : ∀ l : List Packet, dedupList l = Examples.CanonSim.dedup l := by
    intro l; induction l with
    | nil => rfl
    | cons x xs ih => simp only [dedupList, Examples.CanonSim.dedup, ih]
  unfold canonPackets Examples.CanonSim.canonBy
  rw [this]

theorem canonPackets_mem {ps : List Packet} {x : Packet} : x ∈ canonPackets ps ↔ x ∈ ps := by
  rw [canonPackets_eq]; exact Examples.CanonSim.mem_canonBy _

theorem canonPackets_nodup (ps : List Packet) : (canonPackets ps).Nodup := by
  rw [canonPackets_eq]; exact Examples.CanonSim.nodup_canonBy _ _

/-- Well-formed explorer states: what `State.init` and `State.send`/`apply`
maintain. -/
structure WF (s : State) : Prop where
  nodup : s.sent.Nodup
  sentHash : s.sentHash = hashSum s.sent
  nodesHash : s.nodesHash = (s.nodes.toList.zipIdx).foldl (fun h p => h + nodeHash p.2 p.1) 0

theorem state_beq_eq (s t : State) : (s == t) =
    (s.nodesHash == t.nodesHash && s.sentHash == t.sentHash && s.timeouts == t.timeouts &&
      s.nodes == t.nodes && s.sent.length == t.sent.length && s.sent.all t.sent.contains) := rfl

theorem toExplore_ofExplore_beq (s : State) (h : WF s) : toExplore (ofExplore s) == s := by
  have hperm : (canonPackets s.sent).Perm s.sent :=
    (List.perm_ext_iff_of_nodup (canonPackets_nodup _) h.nodup).2 fun x => canonPackets_mem
  have e1 : (toExplore (ofExplore s)).nodesHash = s.nodesHash := h.nodesHash.symm
  have e2 : (toExplore (ofExplore s)).sentHash = s.sentHash := by
    have := hashSum_perm hperm
    show hashSum (canonPackets s.sent) = s.sentHash
    rw [this]; exact h.sentHash.symm
  have e3 : ((toExplore (ofExplore s)).nodes == s.nodes) = true := by
    show (s.nodes.toList.toArray == s.nodes) = true
    rw [Array.toArray_toList]; exact beq_self_eq_true _
  have e4 : (toExplore (ofExplore s)).sent.length = s.sent.length := hperm.length_eq
  have e5 : (toExplore (ofExplore s)).sent.all s.sent.contains = true := by
    simp only [List.all_eq_true, List.contains_iff_mem]
    intro x hx; exact canonPackets_mem.1 hx
  rw [state_beq_eq]
  simp [e1, e2, e3, e4, e5]
  rfl

/-! ## (a) `ofExplore` respects the explorer's `BEq` -/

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

theorem ballotKey_inj {a b : Ballot} (h : ballotKey a = ballotKey b) : a = b := by
  cases a; cases b; simp_all [ballotKey]

theorem ballotKey_append {a b : Ballot} {l l' : List Nat} :
    ballotKey a ++ l = ballotKey b ++ l' ↔ a = b ∧ l = l' := by
  cases a; cases b; simp [ballotKey]; grind

theorem acceptedKey_inj {a b : Option (Ballot × Value)} (h : acceptedKey a = acceptedKey b) : a = b := by
  rcases a with _ | ⟨b1, v1⟩ <;> rcases b with _ | ⟨b2, v2⟩
  · rfl
  · simp [acceptedKey] at h
  · simp [acceptedKey] at h
  · simp only [acceptedKey, List.cons_append, List.cons.injEq, true_and] at h
    obtain ⟨hb, hv⟩ := ballotKey_append.1 h
    rw [hb, strKey_inj hv]

theorem msgKey_inj {x y : Msg} (h : msgKey x = msgKey y) : x = y := by
  rcases x with b | ⟨b, acc⟩ | ⟨b, p⟩ | ⟨b, v⟩ | b | v <;>
  rcases y with b' | ⟨b', acc'⟩ | ⟨b', p'⟩ | ⟨b', v'⟩ | b' | v'
  all_goals first
    | (exfalso; simp [msgKey] at h; done)
    | (simp only [msgKey, List.singleton_append, List.cons_append, List.append_assoc, List.cons.injEq,
        eq_self, true_and] at h
       first
         | (rw [ballotKey_inj h]; done)
         | (rw [strKey_inj h]; done)
         | (obtain ⟨h1, h2⟩ := ballotKey_append.1 h; rw [h1, acceptedKey_inj h2]; done)
         | (obtain ⟨h1, h2⟩ := ballotKey_append.1 h; rw [h1, ballotKey_inj h2]; done)
         | (obtain ⟨h1, h2⟩ := ballotKey_append.1 h; rw [h1, strKey_inj h2]; done))

theorem packetKey_inj {p q : Packet} (h : packetKey p = packetKey q) : p = q := by
  unfold packetKey at h
  simp only [List.cons.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  cases p; cases q
  simp_all
  exact msgKey_inj h3

theorem ofExplore_congr (s t : State) (hs : s.sent.Nodup) (ht : t.sent.Nodup) (h : s == t)
    (l : List String) : ofExplore s l = ofExplore t l := by
  rw [state_beq_eq] at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨⟨-, -⟩, htimeouts⟩, hnodes⟩, hlen⟩, hsub⟩ := h
  have hts : ∀ x ∈ t.sent, x ∈ s.sent := by
    intro x hx
    refine Classical.byContradiction fun hn => ?_
    have hnd : (x :: s.sent).Nodup := List.nodup_cons.2 ⟨hn, hs⟩
    have hss : (x :: s.sent) ⊆ t.sent := by
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hx
      · exact hsub y hy
    have := hnd.length_le_of_subset hss
    simp only [List.length_cons] at this
    omega
  have hc : canonPackets s.sent = canonPackets t.sent := by
    rw [canonPackets_eq, canonPackets_eq]
    exact Examples.CanonSim.canonBy_eq_of_mem_iff packetKey (fun a b => packetKey_inj)
      fun x => ⟨hsub x, hts x⟩
  simp only [ofExplore, hc, hnodes, htimeouts]

theorem hashSum_cons (p : Packet) (l : List Packet) : hashSum (p :: l) = hash p + hashSum l := by
  unfold hashSum
  simp only [List.foldl_cons, foldl_add_shift hash (0 + hash p)]
  simp

/-- `State.send` keeps the `sent` half of `WF`. -/
theorem send_wf (s : State) (p : Packet) (h1 : s.sent.Nodup) (h2 : s.sentHash = hashSum s.sent) :
    (s.send p).sent.Nodup ∧ (s.send p).sentHash = hashSum (s.send p).sent := by
  unfold State.send
  by_cases hm : p ∈ s.sent
  · simp [hm, h1, h2]
  · have hn := hm
    simp only [hm, ↓reduceIte, hashSum_cons, h2, List.contains_iff_mem]
    exact ⟨List.nodup_cons.2 ⟨hn, h1⟩, UInt64.add_comm _ _⟩

theorem foldl_send_wf (out : List Packet) (s : State) (h1 : s.sent.Nodup)
    (h2 : s.sentHash = hashSum s.sent) :
    (out.foldl State.send s).sent.Nodup ∧ (out.foldl State.send s).sentHash = hashSum (out.foldl State.send s).sent := by
  induction out generalizing s with
  | nil => exact ⟨h1, h2⟩
  | cons x xs ih =>
    have := send_wf s x h1 h2
    exact ih _ this.1 this.2

/-! ## (c) The machine simulates the explorer -/

/-- The machine simulates the explorer's model: the three one-step
facts of `Examples.CanonSim.reachable_iff`, at explorer-reachable states. -/
structure Faithful : Prop where
  hin : ∀ s, ExplReach s → ∀ e ∈ events cfg s, e ∈ paxosAgreement.inputs
  hfwd : ∀ s, ExplReach s → ∀ e ∈ events cfg s,
    paxosAgreement.step (ofExplore s) e =
      some (ofExplore (Examples.Explore.Paxos.step Examples.Paxos.step s e))
  hback : ∀ s, ExplReach s → ∀ e ∈ paxosAgreement.inputs,
    (paxosAgreement.step (ofExplore s) e).isSome = true → e ∈ events cfg s

theorem reachable_iff (h : Faithful) (m : St) :
    paxosAgreement.Reachable m ↔ ∃ s, ExplReach s ∧ ofExplore s = m :=
  Examples.CanonSim.reachable_iff _ _ _ paxosAgreement ofExplore rfl h.hin h.hfwd h.hback m

/-- The one invariant with an explorer counterpart agrees on every state. -/
theorem agreementInv_ofExplore (s : State) : agreementInv (ofExplore s) = agreement s := by
  simp only [agreementInv, agreement, toExplore, ofExplore, mkSt, Array.toArray_toList]

/-! ## `WF` holds on every explorer-reachable state -/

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
    have := foldl_add_shift (fun p : Node × Nat => nodeHash p.2 p.1) (0 + nodeHash k a) (t.zipIdx (k + 1))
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

theorem init_wf (c : Examples.Explore.Paxos.Config) : WF (State.init c) := by
  refine ⟨by simp [State.init], by simp [State.init, hashSum], ?_⟩
  have key := nsum_range (fun i => Node.init i (List.range c.nodes)) c.nodes 0
  rw [← List.range_eq_range'] at key
  simp only [State.init, List.toList_toArray]
  rw [nsum_eq 0]
  exact key.symm


theorem foldl_send_nodes (out : List Packet) (s : State) :
    (out.foldl State.send s).nodes = s.nodes ∧ (out.foldl State.send s).nodesHash = s.nodesHash ∧
      (out.foldl State.send s).timeouts = s.timeouts := by
  induction out generalizing s with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons x xs ih =>
    have h := ih (s.send x)
    have hs : (s.send x).nodes = s.nodes ∧ (s.send x).nodesHash = s.nodesHash ∧
        (s.send x).timeouts = s.timeouts := by
      unfold State.send; split <;> simp
    exact ⟨h.1.trans hs.1, h.2.1.trans hs.2.1, h.2.2.trans hs.2.2⟩

theorem apply_wf (stepFn : Node → Event → Node × List Packet) (s : State) (i : NodeId) (e : Event)
    (h : WF s) : WF (s.apply stepFn i e) := by
  unfold State.apply
  split
  · rename_i n hn
    split
    rename_i n' out hst
    obtain ⟨hi, hnn⟩ := Array.getElem?_eq_some_iff.1 hn
    obtain ⟨s0, hs0⟩ : ∃ s0 : State, s0 = { s with nodes := s.nodes.set! i n', nodesHash := s.nodesHash - nodeHash i n + nodeHash i n' } := ⟨_, rfl⟩
    rw [← hs0]
    have hsend := foldl_send_wf out s0 (by rw [hs0]; exact h.nodup) (by rw [hs0]; exact h.sentHash)
    have hnodes := foldl_send_nodes out s0
    refine ⟨hsend.1, hsend.2, ?_⟩
    rw [hnodes.2.1, hnodes.1, hs0]
    dsimp only
    have hws : s.nodesHash = nsum 0 s.nodes.toList := by rw [h.nodesHash, nsum_eq]
    have hset : (s.nodes.set! i n').toList = s.nodes.toList.set i n' := by
      simp [Array.set!_eq_setIfInBounds]
    have hlen : i < s.nodes.toList.length := by simpa using hi
    rw [nsum_eq 0, hset, nsum_set _ 0 i hlen, hws]
    simp [hnn]
  · exact h

theorem step_wf (stepFn : Node → Event → Node × List Packet) (s : State) (e : Ev) (h : WF s) :
    WF (Examples.Explore.Paxos.step stepFn s e) := by
  cases e with
  | propose i => exact apply_wf _ _ _ _ h
  | timeout i =>
    have := apply_wf stepFn s i .timeout h
    exact ⟨this.nodup, this.sentHash, this.nodesHash⟩
  | deliver p => exact apply_wf _ _ _ _ h

theorem explReach_wf {s : State} (h : ExplReach s) : WF s := by
  induction h with
  | init => exact init_wf cfg
  | step _ _ ih => exact step_wf _ _ _ ih

/-- The strongest form of (a) for this machine: on every state the explorer
reaches, `toExplore (ofExplore s) == s` under the explorer's own `BEq`. -/
theorem toExplore_ofExplore_beq_of_reach {s : State} (h : ExplReach s) :
    toExplore (ofExplore s) == s := toExplore_ofExplore_beq s (explReach_wf h)

/-! ## The explorer's step does not depend on the order of `sent` -/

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

/-- Two explorer states with the same nodes, timeouts and set of sent
packets have the same canonical state (no `WF` needed). -/
theorem ofExplore_eq_of (s t : State) (hn : s.nodes = t.nodes) (hm : ∀ x, x ∈ s.sent ↔ x ∈ t.sent)
    (ht : s.timeouts = t.timeouts) (l : List String) : ofExplore s l = ofExplore t l := by
  have hc : canonPackets s.sent = canonPackets t.sent := by
    rw [canonPackets_eq, canonPackets_eq]
    exact Examples.CanonSim.canonBy_eq_of_mem_iff packetKey (fun a b => packetKey_inj) hm
  simp only [ofExplore, hc, hn, ht]

theorem step_congr (stepFn : Node → Event → Node × List Packet) (s t : State)
    (hn : s.nodes = t.nodes) (hm : ∀ x, x ∈ s.sent ↔ x ∈ t.sent) (ht : s.timeouts = t.timeouts)
    (e : Ev) (l : List String) :
    ofExplore (Examples.Explore.Paxos.step stepFn s e) l =
      ofExplore (Examples.Explore.Paxos.step stepFn t e) l := by
  have key : ∀ (i : NodeId) (ev : Event),
      (s.apply stepFn i ev).nodes = (t.apply stepFn i ev).nodes ∧
      (∀ x, x ∈ (s.apply stepFn i ev).sent ↔ x ∈ (t.apply stepFn i ev).sent) ∧
      (s.apply stepFn i ev).timeouts = (t.apply stepFn i ev).timeouts := by
    intro i ev
    unfold State.apply
    rw [hn]
    split
    · rename_i n hn'
      split
      rename_i n' out hst
      have h1 := foldl_send_nodes out { s with nodes := t.nodes.set! i n', nodesHash := s.nodesHash - nodeHash i n + nodeHash i n' }
      have h2 := foldl_send_nodes out { t with nodes := t.nodes.set! i n', nodesHash := t.nodesHash - nodeHash i n + nodeHash i n' }
      refine ⟨h1.1.trans h2.1.symm, fun x => ?_, h1.2.2.trans (ht.trans h2.2.2.symm)⟩
      rw [mem_foldl_send, mem_foldl_send]
      show (x ∈ s.sent ∨ x ∈ out) ↔ (x ∈ t.sent ∨ x ∈ out)
      rw [hm x]
    · exact ⟨hn, hm, ht⟩
  cases e with
  | propose i =>
    obtain ⟨a, b, c⟩ := key i (.propose (ownValue i))
    exact ofExplore_eq_of _ _ a b c l
  | timeout i =>
    obtain ⟨a, b, c⟩ := key i .timeout
    exact ofExplore_eq_of (Examples.Explore.Paxos.step stepFn s (.timeout i)) (Examples.Explore.Paxos.step stepFn t (.timeout i)) a b (by show s.timeouts + 1 = t.timeouts + 1; omega) l
  | deliver p =>
    obtain ⟨a, b, c⟩ := key p.dst (.recv p)
    exact ofExplore_eq_of _ _ a b c l

theorem stepSt_ofExplore (s : State) (e : Ev) (hen : enabled cfg (toExplore (ofExplore s)) e = true) :
    ∃ l, stepSt cfg Examples.Paxos.step (ofExplore s) e =
      some (ofExplore (Examples.Explore.Paxos.step Examples.Paxos.step s e) l) := by
  obtain ⟨l, hl⟩ := stepSt_of_enabled (ofExplore s) e hen
  refine ⟨l, hl.trans ?_⟩
  congr 1
  exact step_congr Examples.Paxos.step (toExplore (ofExplore s)) s (by simp [toExplore, ofExplore, mkSt])
    (fun x => canonPackets_mem) rfl e l

/-- What `Faithful` still needs once the step congruence above is used: the
three facts that are about the protocol or the explorer's `events` loop, and
so are only checked (`tests/machine/canon.sh`), not proved here:

* `hin`: the machine's input list covers every event the explorer lists
  (the alphabet is complete for the bounds);
* `henabled`: the machine's direct `enabled` predicate says the same as
  the explorer's `events` list (a `for`/`mut` do-block);
* `hlapse`: no step of the protocol breaks a transition spec (the ghost
  `lapses` stay empty; this is the `transitionSpecsHold` invariant, which
  the `native_decide` certificate establishes). -/
structure Residual : Prop where
  hin : ∀ s, ExplReach s → ∀ e ∈ events cfg s, e ∈ paxosAgreement.inputs
  henabled : ∀ s, ExplReach s → ∀ e, enabled cfg (toExplore (ofExplore s)) e = true ↔ e ∈ events cfg s
  hlapse : ∀ s, ExplReach s → ∀ e ∈ events cfg s, ∀ l,
    stepSt cfg Examples.Paxos.step (ofExplore s) e = some (ofExplore (Examples.Explore.Paxos.step Examples.Paxos.step s e) l) → l = []

theorem faithful_of_residual (r : Residual) : Faithful where
  hin := r.hin
  hfwd s hs e he := by
    obtain ⟨l, hl⟩ := stepSt_ofExplore s e ((r.henabled s hs e).2 he)
    rw [show l = [] from r.hlapse s hs e he l hl] at hl
    exact hl
  hback s hs e _ hsome := (r.henabled s hs e).1 ((stepSt_isSome_iff _ e).1 hsome)

end Examples.PaxosMachine
