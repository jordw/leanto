import proposals.RaftTransitions

/-! # Proofs: the proposed Raft transition specs (`proposals/RaftTransitions.lean`) -/

namespace Examples.Raft.ProofTrans
open Examples.Raft

theorem advanceCommit_cases (n : Node) :
    advanceCommit n = n ∨ ∃ i, advanceCommit n = { n with commitIndex := i } ∧ n.commitIndex < i := by
  unfold advanceCommit
  dsimp only
  split
  · rename_i h
    right
    refine ⟨_, rfl, ?_⟩
    simp at h; exact h.1
  · left; rfl

theorem advanceCommit_fields (n : Node) :
    (advanceCommit n).currentTerm = n.currentTerm ∧ (advanceCommit n).votedFor = n.votedFor ∧
    (advanceCommit n).role = n.role ∧ (advanceCommit n).log = n.log ∧
    (advanceCommit n).votes = n.votes ∧ (advanceCommit n).peers = n.peers ∧
    n.commitIndex ≤ (advanceCommit n).commitIndex := by
  rcases advanceCommit_cases n with h | ⟨i, h, hi⟩
  · rw [h]; simp
  · rw [h]; refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩; exact Nat.le_of_lt hi

theorem becomeLeader_fields (n : Node) :
    (becomeLeader n).1.currentTerm = n.currentTerm ∧ (becomeLeader n).1.votedFor = n.votedFor ∧
    (becomeLeader n).1.role = .leader ∧ (becomeLeader n).1.log = n.log ∧
    (becomeLeader n).1.votes = n.votes ∧ (becomeLeader n).1.peers = n.peers ∧
    n.commitIndex ≤ (becomeLeader n).1.commitIndex := by
  unfold becomeLeader
  have := advanceCommit_fields { n with
    role := .leader, leader := some n.id
    nextIndex := n.peers.foldl (fun m p => m.insert p (n.lastIndex + 1)) {}
    matchIndex := n.peers.foldl (fun m p => m.insert p 0) {} }
  simpa using this

theorem observeTerm_cases (n : Node) (t : Term) :
    observeTerm n t = n ∨ (n.currentTerm < t ∧
      observeTerm n t = { n with currentTerm := t, votedFor := none, role := .follower, leader := none, votes := [] }) := by
  unfold observeTerm
  split
  · right; exact ⟨by assumption, rfl⟩
  · left; rfl

theorem onRequestVote_cases (m : Node) (src : NodeId) (t : Term) (li : Index) (lt : Term) :
    (onRequestVote m src t li lt = (m, [send m src (.vote m.currentTerm false)])) ∨
    (onRequestVote m src t li lt = ({ m with votedFor := some src, heard := true },
        [send m src (.vote m.currentTerm true)]) ∧ t = m.currentTerm ∧
      (m.votedFor = none ∨ m.votedFor = some src) ∧
      (lt > m.lastTerm ∨ (lt = m.lastTerm ∧ li ≥ m.lastIndex))) := by
  unfold onRequestVote
  dsimp only
  rcases hv : m.votedFor with _ | v
  · simp only [hv]
    split
    · rename_i h
      right
      simp only [Bool.and_true, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at h
      obtain ⟨h1, h3⟩ := h
      refine ⟨rfl, h1, Or.inl trivial, ?_⟩
      rcases h3 with h3 | h3
      · left; exact h3
      · right; simp at h3; exact ⟨h3.1, h3.2⟩
    · left; rfl
  · simp only [hv]
    split
    · rename_i h
      right
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      refine ⟨rfl, h1, Or.inr (by rw [h2]), ?_⟩
      rcases h3 with h3 | h3
      · left; exact h3
      · right; simp at h3; exact ⟨h3.1, h3.2⟩
    · left; rfl

/-! ## What every handler promises -/

/-- Term, vote and commit index only move forward. -/
def Mono (m m' : Node) : Prop :=
  m.currentTerm ≤ m'.currentTerm ∧
  (m'.currentTerm = m.currentTerm → ∀ c, m.votedFor = some c → m'.votedFor = some c) ∧
  m.commitIndex ≤ m'.commitIndex

theorem Mono.refl (m : Node) : Mono m m := ⟨Nat.le_refl _, fun _ _ h => h, Nat.le_refl _⟩

theorem Mono.trans {a b c : Node} (h1 : Mono a b) (h2 : Mono b c) : Mono a c :=
  ⟨Nat.le_trans h1.1 h2.1,
   fun e v hv =>
     have hb : b.currentTerm = a.currentTerm := Nat.le_antisymm (e ▸ h2.1) h1.1
     h2.2.1 (e.trans hb.symm) v (h1.2.1 hb v hv),
   Nat.le_trans h1.2.2 h2.2.2⟩

/-- Leaders only append; a node that becomes leader had a quorum. -/
def Keep (m m' : Node) : Prop :=
  (m.role = .leader → m'.role = .leader → m.log.toList <+: m'.log.toList) ∧
  (m.role ≠ .leader → m'.role = .leader → quorum m' ≤ m'.votes.length)

theorem Mono.of_eq {m m' : Node} (h : m' = m) : Mono m m' := h ▸ Mono.refl m
theorem Keep.of_eq {m m' : Node} (h : m' = m) : Keep m m' :=
  h ▸ ⟨fun _ _ => List.prefix_refl _, fun h1 h2 => absurd h2 h1⟩

theorem Mono.of_fields {m m' : Node} (h1 : m'.currentTerm = m.currentTerm) (h2 : m'.votedFor = m.votedFor)
    (h3 : m.commitIndex ≤ m'.commitIndex) : Mono m m' :=
  ⟨h1 ▸ Nat.le_refl _, fun _ c hc => by rw [h2]; exact hc, h3⟩

theorem observeTerm_mono (n : Node) (t : Term) : Mono n (observeTerm n t) := by
  rcases observeTerm_cases n t with h | ⟨hlt, h⟩
  · exact Mono.of_eq h
  · rw [h]; exact ⟨Nat.le_of_lt hlt, fun e => absurd e (Nat.ne_of_gt hlt), Nat.le_refl _⟩

theorem becomeLeader_mono (n : Node) : Mono n (becomeLeader n).1 := by
  obtain ⟨a, b, -, -, -, -, d⟩ := becomeLeader_fields n
  exact Mono.of_fields a b d

theorem becomeLeader_quorum (n : Node) : quorum (becomeLeader n).1 = quorum n ∧ (becomeLeader n).1.votes = n.votes := by
  obtain ⟨-, -, -, -, e, f, -⟩ := becomeLeader_fields n
  exact ⟨by simp [quorum, f], e⟩

/-- What the four message handlers promise about the node they return. -/
def Good (m : Node) (r : Node × List Packet) : Prop :=
  Mono m r.1 ∧ Keep m r.1 ∧ (m.role = .follower → r.1.role ≠ .leader)

def NoVote (r : Node × List Packet) : Prop := ∀ q ∈ r.2, ∀ t b, q.msg ≠ .vote t b

theorem fol_ne_leader {a : Role} (h : a = .follower) (h2 : a = .leader) : False := by
  rw [h] at h2; cases h2

theorem good_requestVote (m : Node) (src : NodeId) (t : Term) (li : Index) (lt : Term) :
    Good m (onRequestVote m src t li lt) := by
  rcases onRequestVote_cases m src t li lt with h | ⟨h, ht, hfree, -⟩ <;> rw [h]
  · exact ⟨Mono.refl m, Keep.of_eq rfl, fun h1 h2 => fol_ne_leader h1 h2⟩
  · refine ⟨⟨Nat.le_refl _, fun _ c hc => ?_, Nat.le_refl _⟩,
      ⟨fun _ _ => List.prefix_refl _, fun h1 h2 => absurd h2 h1⟩, fun h1 h2 => fol_ne_leader h1 h2⟩
    show some src = some c
    rcases hfree with hf | hf
    · rw [hf] at hc; cases hc
    · rw [hf] at hc; exact hc

theorem good_vote (m : Node) (src : NodeId) (t : Term) (g : Bool) :
    Good m (onVote m src t g) ∧ NoVote (onVote m src t g) := by
  unfold onVote
  split
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    have hrole : m.role = Role.candidate := by
      have h := hc.1.1.1
      revert h; generalize m.role = r; cases r <;> first | (intro; rfl) | (intro h; exact absurd h (by decide))
    dsimp only
    split
    · rename_i hq
      refine ⟨⟨?_, ⟨?_, ?_⟩, ?_⟩, ?_⟩
      · exact Mono.trans (b := { m with votes := src :: m.votes }) (Mono.of_fields rfl rfl (Nat.le_refl _)) (becomeLeader_mono _)
      · intro h1 h2; rw [hrole] at h1; cases h1
      · intro h1 h2
        have := becomeLeader_quorum { m with votes := src :: m.votes }
        rw [this.1, this.2]; exact hq
      · intro h1 h2; rw [hrole] at h1; cases h1
      · intro q hq' t b; simp only [becomeLeader, replicate, List.mem_map] at hq'
        obtain ⟨p, -, rfl⟩ := hq'; simp [appendFor, send]
    · exact ⟨⟨Mono.of_fields rfl rfl (Nat.le_refl _), ⟨fun _ _ => List.prefix_refl _, fun h1 h2 => absurd h2 h1⟩,
        fun h1 h2 => by rw [hrole] at h1; cases h1⟩, fun q hq => by simp at hq⟩
  · exact ⟨⟨Mono.refl m, Keep.of_eq rfl, fun h1 h2 => fol_ne_leader h1 h2⟩, fun q hq => by simp at hq⟩

theorem good_appendEntries (m : Node) (src : NodeId) (t : Term) (pi : Index) (pt : Term)
    (es : Array Entry) (c : Index) :
    Good m (onAppendEntries m src t pi pt es c) ∧ NoVote (onAppendEntries m src t pi pt es c) := by
  unfold onAppendEntries
  split
  · exact ⟨⟨Mono.refl m, Keep.of_eq rfl, fun h1 h2 => fol_ne_leader h1 h2⟩,
      fun q hq t b => by simp at hq; subst hq; simp [send]⟩
  · dsimp only
    split
    · exact ⟨⟨Mono.of_fields rfl rfl (Nat.le_refl _), ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩,
        fun _ h => (nomatch h)⟩, fun q hq t b => by simp at hq; subst hq; simp [send]⟩
    · exact ⟨⟨Mono.of_fields rfl rfl (Nat.le_max_left _ _), ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩,
        fun _ h => (nomatch h)⟩, fun q hq t b => by simp at hq; subst hq; simp [send]⟩

theorem good_appendReply (m : Node) (src : NodeId) (t : Term) (ok : Bool) (i : Index) :
    Good m (onAppendReply m src t ok i) ∧ NoVote (onAppendReply m src t ok i) := by
  unfold onAppendReply
  split
  · exact ⟨⟨Mono.refl m, Keep.of_eq rfl, fun h1 h2 => fol_ne_leader h1 h2⟩, fun q hq => by simp at hq⟩
  · rename_i hc
    have hl : m.role = .leader := by
      revert hc; generalize m.role = r; cases r <;> first | (intro _; rfl) | (intro h; exact absurd (by rw [Bool.or_eq_true]; exact Or.inl rfl) h)
    split
    · obtain ⟨a, b, c, d, e, f, g⟩ := advanceCommit_fields { m with
        matchIndex := m.matchIndex.insert src (max (m.matchIndex.getD src 0) i)
        nextIndex := m.nextIndex.insert src (max (m.nextIndex.getD src 1) (i + 1)) }
      refine ⟨⟨Mono.of_fields a b g, ⟨fun _ _ => ?_, fun h1 _ => absurd hl h1⟩, fun h1 _ => ?_⟩, fun q hq => by simp at hq⟩
      · simp only [d]; exact List.prefix_refl _
      · rw [hl] at h1; cases h1
    · refine ⟨⟨Mono.of_fields rfl rfl (Nat.le_refl _), ⟨fun _ _ => List.prefix_refl _, fun h1 _ => absurd hl h1⟩,
        fun h1 _ => ?_⟩, fun q hq t b => ?_⟩
      · rw [hl] at h1; cases h1
      · simp at hq; subst hq; simp [appendFor, send]

theorem compose (n : Node) (t : Term) (r : Node × List Packet) (G : Good (observeTerm n t) r) :
    Mono n r.1 ∧ Keep n r.1 := by
  refine ⟨(observeTerm_mono n t).trans G.1, ?_, ?_⟩
  · intro h1 h2
    rcases observeTerm_cases n t with h | ⟨hlt, h⟩
    · rw [h] at G; exact G.2.1.1 h1 h2
    · rw [h] at G; exact absurd h2 (G.2.2 rfl)
  · intro h1 h2
    rcases observeTerm_cases n t with h | ⟨hlt, h⟩
    · rw [h] at G; exact G.2.1.2 h1 h2
    · rw [h] at G; exact G.2.1.2 (fun e => nomatch e) h2

theorem election_aux (n n1 : Node) (l : List Packet) (hn : n.role ≠ .leader)
    (hterm : n1.currentTerm = n.currentTerm + 1) (hcommit : n1.commitIndex = n.commitIndex)
    (hrole : n1.role = .candidate) (hvotes : n1.votes = [n.id]) (hpeers : n1.peers = n.peers) :
    Mono n (if n1.votes.length ≥ quorum n1 then becomeLeader n1 else (n1, l)).1 ∧
    Keep n (if n1.votes.length ≥ quorum n1 then becomeLeader n1 else (n1, l)).1 := by
  have hm : Mono n n1 :=
    ⟨hterm ▸ Nat.le_succ _, fun e => absurd (hterm ▸ e) (Nat.ne_of_gt (Nat.lt_succ_self _)), hcommit ▸ Nat.le_refl _⟩
  split
  · rename_i hq
    have := becomeLeader_quorum n1
    exact ⟨hm.trans (becomeLeader_mono n1), ⟨fun h => absurd h hn, fun _ _ => by rw [this.1, this.2]; exact hq⟩⟩
  · exact ⟨hm, ⟨fun h => absurd h hn, fun _ h => by rw [hrole] at h; cases h⟩⟩

theorem step_mono_keep (n : Node) (e : Event) : Mono n (step n e).1 ∧ Keep n (step n e).1 := by
  cases e with
  | electionTimeout =>
    simp only [step]
    split
    · exact ⟨Mono.refl n, Keep.of_eq rfl⟩
    · rename_i hl
      split
      · exact ⟨Mono.of_fields rfl rfl (Nat.le_refl _), ⟨fun _ _ => List.prefix_refl _, fun h1 h2 => absurd h2 h1⟩⟩
      · have hn : n.role ≠ .leader := by
          intro h; rw [h] at hl; exact hl rfl
        unfold startElection
        dsimp only
        exact election_aux n _ _ hn rfl rfl rfl rfl rfl
  | heartbeat =>
    simp only [step]; split <;> exact ⟨Mono.refl n, Keep.of_eq rfl⟩
  | clientRequest cmd =>
    simp only [step]
    split
    · exact ⟨Mono.refl n, Keep.of_eq rfl⟩
    · rename_i hl
      have hl' : n.role = .leader := by
        revert hl; generalize n.role = r; cases r <;> first | (intro _; rfl) | (intro h; exact absurd (by decide) h)
      obtain ⟨a, b, c, d, e, f, g⟩ := advanceCommit_fields { n with log := n.log.push { term := n.currentTerm, cmd } }
      refine ⟨Mono.of_fields a b (Nat.le_trans (Nat.le_refl _) g), ⟨fun _ _ => ?_, fun h1 _ => absurd hl' h1⟩⟩
      simp only [d, Array.toList_push]
      exact List.prefix_append _ _
  | recv p =>
    obtain ⟨src, dst, msg⟩ := p
    simp only [step]
    cases msg with
    | requestVote t li lt => exact compose n _ _ (good_requestVote _ _ _ _ _)
    | vote t g => exact compose n _ _ (good_vote _ _ _ _).1
    | appendEntries t pi pt es c => exact compose n _ _ (good_appendEntries _ _ _ _ _ _ _).1
    | appendReply t s i => exact compose n _ _ (good_appendReply _ _ _ _ _).1

theorem observeTerm_log (n : Node) (t : Term) : (observeTerm n t).log = n.log := by
  rcases observeTerm_cases n t with h | ⟨-, h⟩ <;> rw [h]

theorem noVote_recv (n : Node) (src dst : NodeId) (msg : Msg) (hm : ∀ t li lt, msg ≠ .requestVote t li lt)
    (q : Packet) (hq : q ∈ (step n (.recv { src, dst, msg })).2) (t : Term) (b : Bool) : q.msg ≠ .vote t b := by
  cases msg with
  | requestVote t' li lt => exact absurd rfl (hm t' li lt)
  | vote t' g => exact good_vote _ _ _ _ |>.2 q hq t b
  | appendEntries t' pi pt es c => exact (good_appendEntries _ _ _ _ _ _ _).2 q hq t b
  | appendReply t' s i => exact (good_appendReply _ _ _ _ _).2 q hq t b

theorem grant_cases (n : Node) (src dst : NodeId) (t li lt : Nat) (q : Packet) (t' : Term)
    (hq : q ∈ (step n (.recv { src, dst, msg := .requestVote t li lt })).2) (hm : q.msg = .vote t' true) :
    (step n (.recv { src, dst, msg := .requestVote t li lt })).1 =
      { observeTerm n t with votedFor := some src, heard := true } ∧
    q = send (observeTerm n t) src (.vote (observeTerm n t).currentTerm true) ∧
    t = (observeTerm n t).currentTerm ∧
    (lt > (observeTerm n t).lastTerm ∨ (lt = (observeTerm n t).lastTerm ∧ li ≥ (observeTerm n t).lastIndex)) := by
  have e : step n (.recv { src, dst, msg := .requestVote t li lt }) = onRequestVote (observeTerm n t) src t li lt := rfl
  rw [e] at hq ⊢
  rcases onRequestVote_cases (observeTerm n t) src t li lt with h | ⟨h, ht, -, hu⟩
  · rw [h] at hq; simp at hq; subst hq; simp [send] at hm
  · rw [h] at hq ⊢; simp at hq
    exact ⟨rfl, hq, ht, hu⟩

theorem _root_.Examples.Raft.termMonotone : Spec.termMonotone := fun n e => (step_mono_keep n e).1.1
theorem _root_.Examples.Raft.voteStable : Spec.voteStable := fun n e c h => (step_mono_keep n e).1.2.1 h c
theorem _root_.Examples.Raft.commitMonotone : Spec.commitMonotone := fun n e => (step_mono_keep n e).1.2.2
theorem _root_.Examples.Raft.leaderAppendOnly : Spec.leaderAppendOnly := fun n e => (step_mono_keep n e).2.1
theorem _root_.Examples.Raft.leaderNeedsQuorum : Spec.leaderNeedsQuorum := fun n e => (step_mono_keep n e).2.2

theorem _root_.Examples.Raft.grantRecordsVote : Spec.grantRecordsVote := by
  intro n p q t hq hm
  obtain ⟨src, dst, msg⟩ := p
  by_cases hr : ∃ t' li lt, msg = .requestVote t' li lt
  · obtain ⟨t', li, lt, rfl⟩ := hr
    obtain ⟨h1, h2, h3, -⟩ := grant_cases n src dst t' li lt q t hq hm
    rw [h1]
    refine ⟨?_, rfl, ?_⟩
    · rw [h2] at hm; simp [send] at hm; show (observeTerm n t').currentTerm = t; exact hm
    · rw [h2]; rfl
  · exact absurd hm (noVote_recv n src dst msg (fun t li lt h => hr ⟨t, li, lt, h⟩) q hq t true)

theorem _root_.Examples.Raft.grantRequiresUpToDate : Spec.grantRequiresUpToDate := by
  intro n src dst t li lt q t' hq hm
  obtain ⟨-, -, h3, h4⟩ := grant_cases n src dst t li lt q t' hq hm
  have hlog := observeTerm_log n t
  have hmono := (observeTerm_mono n t).1
  have hl : (observeTerm n t).lastTerm = n.lastTerm := by simp [Node.lastTerm, hlog]
  have hi : (observeTerm n t).lastIndex = n.lastIndex := by simp [Node.lastIndex, hlog]
  rw [hl, hi] at h4
  refine ⟨h3 ▸ hmono, ?_⟩
  rcases h4 with h | ⟨h, h'⟩
  · left; exact h
  · right; exact ⟨h.symm, h'⟩

end Examples.Raft.ProofTrans
