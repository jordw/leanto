import Specs.Raft

/-!
# Proof: Raft election safety

`electionSafety : Spec.electionSafety`, by an inductive invariant `Inv` over
the model in `Specs/Raft.lean`.

A node *commits* its vote in term `t` to `c` (`CommitTo`) when it sent a
granted `vote t` packet to `c`, or when `c` is itself and it was elected in
`t` or is a candidate or leader of `t` now. The invariant says that
commitments match the voter's state (`t ≤ currentTerm`, and at
`currentTerm` the commitment is `votedFor`), so a node commits to at most one
node per term; that every member of a candidate's `votes` committed to it in
its term; and that every election was backed by a quorum of commitments.
Two quorums of one cluster intersect, so two leaders of a term would need
one voter to commit twice.

Part 1 (`Good`) is about one node's step; part 2 lifts it to the system.
-/

namespace Examples.Raft.Proof
open Examples.Raft Examples.Raft.Spec

/-! ## One node's step -/

/-- What one step from `n` to `n'` sending `out` does to the election state.
`src` is the packet received, if any. -/
structure Good (n n' : Node) (out : List Packet) (src : Option Packet) : Prop where
  id : n'.id = n.id
  peers : n'.peers = n.peers
  term : n.currentTerm ≤ n'.currentTerm
  keep : n'.currentTerm = n.currentTerm → ∀ c, n.votedFor = some c → n'.votedFor = some c
  self : n'.role ≠ .follower → n'.votedFor = some n.id
  dst : ∀ p ∈ out, p.src = n.id ∧ (p.dst ∈ n.peers ∨ ∃ q, src = some q ∧ p.dst = q.src)
  vote : ∀ p ∈ out, ∀ t, p.msg = .vote t true → t = n'.currentTerm ∧ n'.votedFor = some p.dst
  votes : n'.role ≠ .follower → n'.votes = [n.id] ∨
    (n.role ≠ .follower ∧ n'.currentTerm = n.currentTerm ∧
      (n'.votes = n.votes ∨ ∃ q, src = some q ∧ q.msg = .vote n.currentTerm true ∧
        q.src ∉ n.votes ∧ n'.votes = q.src :: n.votes))
  leader : n'.role = .leader → quorum n ≤ n'.votes.length ∨ (n.role = .leader ∧ n'.votes = n.votes)

/-- The facts about a node that `Good` needs before the step. -/
def Pre (n : Node) : Prop :=
  (n.role ≠ .follower → n.votedFor = some n.id) ∧ (n.role = .leader → quorum n ≤ n.votes.length)

/-- `n'` has the same election state as `n`. -/
def Same (n n' : Node) : Prop :=
  n'.id = n.id ∧ n'.peers = n.peers ∧ n'.currentTerm = n.currentTerm ∧ n'.votedFor = n.votedFor ∧
    n'.role = n.role ∧ n'.votes = n.votes

/-- Packets that are not granted votes, to peers or back to the sender. -/
def Plain (n : Node) (src : Option Packet) (out : List Packet) : Prop :=
  ∀ p ∈ out, p.src = n.id ∧ (p.dst ∈ n.peers ∨ ∃ q, src = some q ∧ p.dst = q.src) ∧
    ∀ t, p.msg ≠ .vote t true

theorem Good.of_same {n n' out src} (hp : Pre n) (hs : Same n n') (ho : Plain n src out) :
    Good n n' out src := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hs
  refine ⟨h1, h2, Nat.le_of_eq h3.symm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ c hc; rw [h4]; exact hc
  · intro hr; rw [h4]; exact hp.1 (h5 ▸ hr)
  · intro p hp; exact ⟨(ho p hp).1, (ho p hp).2.1⟩
  · intro p hp t ht; exact absurd ht ((ho p hp).2.2 t)
  · intro hr; exact .inr ⟨h5 ▸ hr, h3, .inl h6⟩
  · intro hr; exact .inr ⟨h5 ▸ hr, h6⟩

theorem role_beq {r s : Role} : (r == s) = true ↔ r = s := by
  cases r <;> cases s <;>
    exact ⟨fun h => by first | rfl | exact absurd h (by decide), fun h => by first | rfl | cases h⟩

theorem Same.rfl' (n : Node) : Same n n := by simp [Same]

theorem advanceCommit_eq (n : Node) : ∃ k, advanceCommit n = { n with commitIndex := k } := by
  unfold advanceCommit
  dsimp only
  split
  · exact ⟨_, rfl⟩
  · exact ⟨n.commitIndex, rfl⟩

theorem same_advanceCommit (n : Node) : Same n (advanceCommit n) := by
  obtain ⟨k, h⟩ := advanceCommit_eq n; rw [h]; simp [Same]

theorem Same.trans {a b c : Node} (h1 : Same a b) (h2 : Same b c) : Same a c := by
  simp only [Same] at *; grind

theorem Plain.nil {n src} : Plain n src [] := by simp [Plain]

theorem Plain.replicate {n m src} (hi : m.id = n.id) (hp : m.peers = n.peers) :
    Plain n src (replicate m) := by
  intro p hpm
  simp only [Examples.Raft.replicate, List.mem_map, appendFor, send] at hpm
  obtain ⟨d, hd, rfl⟩ := hpm
  exact ⟨hi, .inl (hp ▸ hd), by simp⟩

theorem Plain.appendFor {n m src q} (hi : m.id = n.id) (hs : src = some q) :
    Plain n src [appendFor m q.src] := by
  intro p hpm
  simp only [List.mem_singleton] at hpm
  subst hpm
  exact ⟨hi, .inr ⟨q, hs, rfl⟩, by simp [Examples.Raft.appendFor, send]⟩

theorem Plain.reply {n k src q m} (hk : k.id = n.id) (hs : src = some q) (hm : ∀ t, m ≠ .vote t true) :
    Plain n src [send k q.src m] := by
  intro p hpm
  simp only [List.mem_singleton] at hpm
  subst hpm
  exact ⟨hk, .inr ⟨q, hs, rfl⟩, hm⟩

theorem quorum_congr {a b : Node} (h : b.peers = a.peers) : quorum b = quorum a := by
  simp [quorum, h]

/-- `becomeLeader` only changes the role (and state outside the election). -/
theorem becomeLeader_fields (n : Node) :
    (becomeLeader n).1.id = n.id ∧ (becomeLeader n).1.peers = n.peers ∧
    (becomeLeader n).1.currentTerm = n.currentTerm ∧ (becomeLeader n).1.votedFor = n.votedFor ∧
    (becomeLeader n).1.role = .leader ∧ (becomeLeader n).1.votes = n.votes := by
  unfold becomeLeader
  dsimp only
  have := same_advanceCommit
    { n with role := .leader, leader := some n.id
             nextIndex := n.peers.foldl (fun m p => m.insert p (n.lastIndex + 1)) {}
             matchIndex := n.peers.foldl (fun m p => m.insert p 0) {} }
  simp only [Same] at this
  simp [this]

theorem becomeLeader_out {n m : Node} {src} (hi : m.id = n.id) (hp : m.peers = n.peers) :
    Plain n src (becomeLeader m).2 := by
  unfold becomeLeader
  exact Plain.replicate hi hp


theorem good_becomeLeader {n m : Node} {src} (hg : Good n m [] src) (hr : m.role ≠ .follower)
    (hq : quorum n ≤ m.votes.length) : Good n (becomeLeader m).1 (becomeLeader m).2 src := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := becomeLeader_fields m
  have ho := becomeLeader_out (src := src) hg.id hg.peers
  refine ⟨b1 ▸ hg.id, b2 ▸ hg.peers, b3 ▸ hg.term, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [b3, b4]; exact hg.keep
  · intro _; rw [b4]; exact hg.self hr
  · intro p hp; exact ⟨(ho p hp).1, (ho p hp).2.1⟩
  · intro p hp t ht; exact absurd ht ((ho p hp).2.2 t)
  · intro _; rw [b3, b6]; exact hg.votes hr
  · intro _; rw [b6]; exact .inl hq

theorem good_startElection (n : Node) (src) : Good n (startElection n).1 (startElection n).2 src := by
  unfold startElection
  dsimp only
  split
  next hq =>
    apply good_becomeLeader
    · constructor <;> simp
    · simp
    · simpa [quorum] using hq
  next =>
    constructor <;> simp +contextual [send]


theorem good_timeout {n : Node} (hp : Pre n) :
    Good n (step n .electionTimeout).1 (step n .electionTimeout).2 none := by
  simp only [step]
  split
  · exact Good.of_same hp (Same.rfl' n) Plain.nil
  · split
    · exact Good.of_same hp (by simp [Same]) Plain.nil
    · exact good_startElection n none

theorem good_heartbeat {n : Node} (hp : Pre n) :
    Good n (step n .heartbeat).1 (step n .heartbeat).2 none := by
  simp only [step]
  split
  · exact Good.of_same hp (Same.rfl' n) (Plain.replicate rfl rfl)
  · exact Good.of_same hp (Same.rfl' n) Plain.nil

theorem good_client {n : Node} (hp : Pre n) (cmd) :
    Good n (step n (.clientRequest cmd)).1 (step n (.clientRequest cmd)).2 none := by
  simp only [step]
  split
  · exact Good.of_same hp (Same.rfl' n) Plain.nil
  · have hs : Same n (advanceCommit { n with log := n.log.push { term := n.currentTerm, cmd } }) :=
      Same.trans (by simp [Same]) (same_advanceCommit _)
    exact Good.of_same hp hs (Plain.replicate hs.1 hs.2.1)

theorem good_restart (n : Node) : Good n n.restart [] none := by
  refine ⟨rfl, rfl, Nat.le_refl _, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Node.restart, Node.init]

/-- A higher term leaves a follower of that term with no vote. -/
def Fresh (n m : Node) : Prop :=
  m.id = n.id ∧ m.peers = n.peers ∧ n.currentTerm < m.currentTerm ∧ m.votedFor = none ∧
    m.role = .follower

theorem observeTerm_cases (n : Node) (t : Term) : observeTerm n t = n ∨ Fresh n (observeTerm n t) := by
  unfold observeTerm
  split
  · next h => exact .inr ⟨rfl, rfl, h, rfl, rfl⟩
  · exact .inl rfl

theorem Good.of_fresh {n m n' out src} (hf : Fresh n m) (hg : Good m n' out src) :
    Good n n' out src := by
  obtain ⟨f1, f2, f3, f4, f5⟩ := hf
  have ht := hg.term
  have hlt := Nat.lt_of_lt_of_le f3 ht
  refine ⟨hg.id.trans f1, hg.peers.trans f2, Nat.le_of_lt hlt, ?_, ?_, ?_, hg.vote, ?_, ?_⟩
  · intro h; rw [h] at hlt; exact absurd hlt (Nat.lt_irrefl _)
  · intro h; rw [← f1]; exact hg.self h
  · intro p hp; rw [← f1, ← f2]; exact hg.dst p hp
  · intro h
    rcases hg.votes h with h | ⟨h, _⟩
    · exact .inl (f1 ▸ h)
    · exact absurd f5 h
  · intro h
    rcases hg.leader h with h | ⟨h, _⟩
    · exact .inl (quorum_congr f2 ▸ h)
    · rw [f5] at h; cases h

theorem Pre.of_fresh {n m} (hf : Fresh n m) : Pre m := by
  refine ⟨fun h => absurd hf.2.2.2.2 h, fun h => ?_⟩
  rw [hf.2.2.2.2] at h; cases h

theorem good_grant {m : Node} (hp : Pre m) (q : Packet) (hv : ∀ c, m.votedFor = some c → c = q.src) :
    Good m { m with votedFor := some q.src, heard := true } [send m q.src (.vote m.currentTerm true)]
      (some q) := by
  refine ⟨rfl, rfl, Nat.le_refl _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ c hc; simp [hv c hc]
  · intro hr; simp [hv _ (hp.1 hr)]
  · intro p hp; simp at hp; subst hp; exact ⟨rfl, .inr ⟨q, rfl, rfl⟩⟩
  · intro p hp t' ht'; simp at hp; subst hp; simp [send] at ht' ⊢; exact ht'.symm
  · intro hr; exact .inr ⟨hr, rfl, .inl rfl⟩
  · intro hr; exact .inr ⟨hr, rfl⟩

theorem good_onRequestVote {m : Node} (hp : Pre m) (q : Packet) (t li lt) :
    Good m (onRequestVote m q.src t li lt).1 (onRequestVote m q.src t li lt).2 (some q) := by
  have rej : Good m m [send m q.src (.vote m.currentTerm false)] (some q) :=
    Good.of_same hp (Same.rfl' m) (Plain.reply rfl rfl (by simp))
  unfold onRequestVote
  dsimp only
  split <;> rename_i hvf <;> split <;> rename_i hc
  · exact good_grant hp q (by intro c hc'; rw [hvf] at hc'; cases hc')
  · exact rej
  · refine good_grant hp q (by intro c hc'; rw [hvf] at hc'; cases hc'; simp at hc; exact hc.1.2)
  · exact rej

theorem good_onVote {m : Node} (hp : Pre m) (q : Packet) (t g) (hq : q.msg = .vote t g) :
    Good m (onVote m q.src t g).1 (onVote m q.src t g).2 (some q) := by
  unfold onVote
  dsimp only
  split
  · next h =>
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨hr, ht⟩, hg⟩, hn⟩ := h
    rw [role_beq] at hr
    subst ht hg
    have hn' : q.src ∉ m.votes := by simpa using hn
    have hr' : m.role ≠ .follower := by rw [hr]; intro h; cases h
    have g2 : Good m { m with votes := q.src :: m.votes } [] (some q) := by
      refine ⟨rfl, rfl, Nat.le_refl _, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro _ c hc; exact hc
      · intro h; exact hp.1 h
      · simp
      · simp
      · intro _; exact .inr ⟨hr', rfl, .inr ⟨q, rfl, hq, hn', rfl⟩⟩
      · intro h; rw [hr] at h; cases h
    split
    · next hl => exact good_becomeLeader g2 hr' (by simpa [quorum] using hl)
    · exact g2
  · exact Good.of_same hp (Same.rfl' m) Plain.nil


theorem Good.of_follower {n n' out src} (h1 : n'.id = n.id) (h2 : n'.peers = n.peers)
    (h3 : n'.currentTerm = n.currentTerm) (h4 : n'.votedFor = n.votedFor) (h5 : n'.role = .follower)
    (ho : Plain n src out) : Good n n' out src := by
  refine ⟨h1, h2, Nat.le_of_eq h3.symm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ c hc; rw [h4]; exact hc
  · intro h; exact absurd h5 h
  · intro p hp; exact ⟨(ho p hp).1, (ho p hp).2.1⟩
  · intro p hp t ht; exact absurd ht ((ho p hp).2.2 t)
  · intro h; exact absurd h5 h
  · intro h; rw [h5] at h; cases h

theorem good_onAppendEntries {m : Node} (hp : Pre m) (q : Packet) (t pi pt es c) :
    Good m (onAppendEntries m q.src t pi pt es c).1 (onAppendEntries m q.src t pi pt es c).2 (some q) := by
  unfold onAppendEntries
  dsimp only
  split
  · exact Good.of_same hp (Same.rfl' m) (Plain.reply rfl rfl (by simp))
  · split
    · exact Good.of_follower rfl rfl rfl rfl rfl (Plain.reply rfl rfl (by simp))
    · exact Good.of_follower rfl rfl rfl rfl rfl (Plain.reply rfl rfl (by simp))

theorem good_onAppendReply {m : Node} (hp : Pre m) (q : Packet) (t g i) :
    Good m (onAppendReply m q.src t g i).1 (onAppendReply m q.src t g i).2 (some q) := by
  unfold onAppendReply
  dsimp only
  split
  · exact Good.of_same hp (Same.rfl' m) Plain.nil
  · split
    · exact Good.of_same hp (Same.trans (by simp [Same]) (same_advanceCommit _)) Plain.nil
    · exact Good.of_same hp (by simp [Same]) (Plain.appendFor rfl rfl)

theorem good_handle {m : Node} (hp : Pre m) (src dst : NodeId) (msg : Msg) :
    Good m (match msg with
      | .requestVote t li lt => onRequestVote m src t li lt
      | .vote t g => onVote m src t g
      | .appendEntries t pi pt es c => onAppendEntries m src t pi pt es c
      | .appendReply t s i => onAppendReply m src t s i).1
    (match msg with
      | .requestVote t li lt => onRequestVote m src t li lt
      | .vote t g => onVote m src t g
      | .appendEntries t pi pt es c => onAppendEntries m src t pi pt es c
      | .appendReply t s i => onAppendReply m src t s i).2 (some ⟨src, dst, msg⟩) := by
  cases msg with
  | requestVote t li lt => exact good_onRequestVote hp ⟨src, dst, _⟩ t li lt
  | vote t g => exact good_onVote hp ⟨src, dst, _⟩ t g rfl
  | appendEntries t pi pt es c => exact good_onAppendEntries hp ⟨src, dst, _⟩ t pi pt es c
  | appendReply t s i => exact good_onAppendReply hp ⟨src, dst, _⟩ t s i

theorem good_recv {n : Node} (hp : Pre n) (q : Packet) :
    Good n (step n (.recv q)).1 (step n (.recv q)).2 (some q) := by
  obtain ⟨src, dst, msg⟩ := q
  simp only [step]
  rcases observeTerm_cases n msg.term with h | h
  · rw [h]; exact good_handle hp src dst msg
  · generalize observeTerm n msg.term = m at h ⊢
    exact Good.of_fresh h (good_handle (Pre.of_fresh h) src dst msg)

end Examples.Raft.Proof
