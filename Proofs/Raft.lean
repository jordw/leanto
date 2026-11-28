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


/-! ## The cluster -/

theorem mem_others {N i a : Nat} : a ∈ others N i ↔ a < N ∧ a ≠ i := by
  simp [others]

theorem others_length {N i : Nat} (hi : i < N) : (others N i).length = N - 1 := by
  induction N with
  | zero => omega
  | succ N ih =>
    simp only [others, List.range_succ, List.filter_append, List.length_append] at *
    by_cases h : i = N
    · subst h
      have : (List.range i).filter (· != i) = List.range i :=
        List.filter_eq_self.2 (by intro a ha; simp at ha; simp; omega)
      simp [this]
    · have hlt : i < N := by omega
      have := ih hlt
      have hne : (N != i) = true := by simp; omega
      simp only [List.filter_cons, hne, ite_true, List.filter_nil, List.length_singleton, this]
      omega

theorem length_le_of_subset : ∀ {l m : List NodeId}, l.Nodup → (∀ a ∈ l, a ∈ m) → l.length ≤ m.length
  | [], _, _, _ => by simp
  | a :: l, m, hn, hs => by
    have ha : a ∈ m := hs a (by simp)
    have hn' := List.nodup_cons.1 hn
    have : l.length ≤ (m.erase a).length := by
      apply length_le_of_subset hn'.2
      intro x hx
      have hxa : x ≠ a := fun e => hn'.1 (e ▸ hx)
      exact (List.mem_erase_of_ne hxa).2 (hs x (by simp [hx]))
    rw [List.length_erase_of_mem ha] at this
    have : 0 < m.length := List.length_pos_of_mem ha
    simp; omega

/-- A majority of the cluster's ids. -/
def Quorum (N : Nat) (Q : List NodeId) : Prop := Q.Nodup ∧ (∀ a ∈ Q, a < N) ∧ N / 2 + 1 ≤ Q.length

theorem quorum_inter {N Q₁ Q₂} (h₁ : Quorum N Q₁) (h₂ : Quorum N Q₂) : ∃ a ∈ Q₁, a ∈ Q₂ := by
  apply Classical.byContradiction
  intro hne
  have hd : (Q₁ ++ Q₂).Nodup := by
    rw [List.nodup_append]
    refine ⟨h₁.1, h₂.1, ?_⟩
    intro a ha b hb e
    exact hne ⟨a, ha, e ▸ hb⟩
  have := length_le_of_subset (m := List.range N) hd (by
    intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · exact List.mem_range.2 (h₁.2.1 a ha)
    · exact List.mem_range.2 (h₂.2.1 a ha))
  have := h₁.2.2; have := h₂.2.2
  simp at *; omega

/-! ## The invariant -/

/-- `a` sent `c` a granted vote in term `t`. -/
def VotePkt (l : List Packet) (a c : NodeId) (t : Term) : Prop :=
  ∃ p ∈ l, p.src = a ∧ p.dst = c ∧ p.msg = .vote t true

/-- `a` gave its vote in term `t` to `c`: by a granted vote, or to itself when it
won term `t` or is a candidate or leader in it now. -/
def CommitTo (s : System) (a : NodeId) (t : Term) (c : NodeId) : Prop :=
  VotePkt s.sent a c t ∨ (a = c ∧ (t, a) ∈ s.elected) ∨
    (a = c ∧ (s.nodes a).role ≠ .follower ∧ (s.nodes a).currentTerm = t)

structure Inv (N : Nat) (s : System) : Prop where
  node : ∀ i, (s.nodes i).id = i ∧ (s.nodes i).peers = others N i
  pkt : ∀ p ∈ s.sent, p.src < N ∧ p.dst < N
  /-- A vote given is the voter's `votedFor` while it stays in that term. -/
  commit : ∀ a t c, CommitTo s a t c → t ≤ (s.nodes a).currentTerm ∧
    (t = (s.nodes a).currentTerm → (s.nodes a).votedFor = some c)
  /-- At most one vote per node per term, ever. -/
  uniq : ∀ a t c c', CommitTo s a t c → CommitTo s a t c' → c = c'
  votes : ∀ i, (s.nodes i).role ≠ .follower → (s.nodes i).votes.Nodup ∧
    ∀ a ∈ (s.nodes i).votes, a < N ∧ CommitTo s a (s.nodes i).currentTerm i
  leader : ∀ i, (s.nodes i).role = .leader → quorum (s.nodes i) ≤ (s.nodes i).votes.length
  /-- Every election was won with a quorum of votes. -/
  elected : ∀ t i, (t, i) ∈ s.elected → ∃ Q, Quorum N Q ∧ ∀ a ∈ Q, CommitTo s a t i

theorem Inv.pre {N s} (h : Inv N s) (i : NodeId) : Pre (s.nodes i) := by
  refine ⟨fun hr => ?_, h.leader i⟩
  rw [(h.node i).1]
  exact (h.commit i _ i (.inr (.inr ⟨rfl, hr, rfl⟩))).2 rfl

theorem newLeader_role {a b : Node} (h : newLeader a b = true) : b.role = .leader := by
  simp only [newLeader, Bool.and_eq_true] at h
  exact role_beq.1 h.1

theorem preserve {N s} (h : Inv N s) {i n' out src} (hi : i < N) (hg : Good (s.nodes i) n' out src)
    (hsrc : ∀ q, src = some q → q ∈ s.sent ∧ q.dst = i) : Inv N (s.update i (n', out)) := by
  have hid : (s.nodes i).id = i := (h.node i).1
  have nodes' : ∀ j, (s.update i (n', out)).nodes j = if j = i then n' else s.nodes j := fun _ => rfl
  have sent' : (s.update i (n', out)).sent = s.sent ++ out := rfl
  have el' : ∀ t c, (t, c) ∈ (s.update i (n', out)).elected ↔
      (t, c) ∈ s.elected ∨ (newLeader (s.nodes i) n' = true ∧ t = n'.currentTerm ∧ c = i) := by
    intro t c
    simp only [System.update]
    split
    · next hn => simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq, hn, true_and]
    · next hn => simp [hn]
  generalize s.update i (n', out) = s' at nodes' sent' el'
  have ni : s'.nodes i = n' := by simp [nodes']
  have nj : ∀ j, j ≠ i → s'.nodes j = s.nodes j := by intro j hj; simp [nodes', hj]
  have back : ∀ a t c, CommitTo s' a t c →
      CommitTo s a t c ∨ (a = i ∧ t = n'.currentTerm ∧ n'.votedFor = some c) := by
    intro a t c hc
    rcases hc with ⟨p, hp, h1, h2, h3⟩ | ⟨hac, he⟩ | ⟨hac, hr, ht⟩
    · rw [sent'] at hp
      rcases List.mem_append.1 hp with hp | hp
      · exact .inl (.inl ⟨p, hp, h1, h2, h3⟩)
      · have := hg.vote p hp t h3
        exact .inr ⟨h1 ▸ (hg.dst p hp).1.trans hid, this.1, h2 ▸ this.2⟩
    · rcases (el' t a).1 he with he | ⟨hn, ht, hai⟩
      · exact .inl (.inr (.inl ⟨hac, he⟩))
      · subst hac hai
        exact .inr ⟨rfl, ht, hid ▸ hg.self (by rw [newLeader_role hn]; intro h; cases h)⟩
    · by_cases hai : a = i
      · subst hac hai; rw [ni] at hr ht
        exact .inr ⟨rfl, ht.symm, hid ▸ hg.self hr⟩
      · rw [nj a hai] at hr ht
        exact .inl (.inr (.inr ⟨hac, hr, ht⟩))
  have fwd : ∀ a t c, CommitTo s a t c →
      (a = c → a = i → (t, i) ∈ s.elected ∨ (n'.role ≠ .follower ∧ n'.currentTerm = t)) →
      CommitTo s' a t c := by
    intro a t c hc hcond
    rcases hc with ⟨p, hp, h1, h2, h3⟩ | ⟨hac, he⟩ | ⟨hac, hr, ht⟩
    · exact .inl ⟨p, sent' ▸ List.mem_append_left _ hp, h1, h2, h3⟩
    · exact .inr (.inl ⟨hac, (el' t a).2 (.inl he)⟩)
    · by_cases hai : a = i
      · rcases hcond hac hai with he | ⟨hr', ht'⟩
        · exact .inr (.inl ⟨hac, (el' t a).2 (.inl (hai ▸ he))⟩)
        · exact .inr (.inr ⟨hac, hai ▸ ni ▸ hr', hai ▸ ni ▸ ht'⟩)
      · exact .inr (.inr ⟨hac, nj a hai ▸ hr, nj a hai ▸ ht⟩)
  have commit' : ∀ a t c, CommitTo s' a t c → t ≤ (s'.nodes a).currentTerm ∧
      (t = (s'.nodes a).currentTerm → (s'.nodes a).votedFor = some c) := by
    intro a t c hc
    rcases back a t c hc with hc | ⟨rfl, rfl, hv⟩
    · obtain ⟨hle, heq⟩ := h.commit a t c hc
      by_cases hai : a = i
      · subst hai; rw [ni]
        have := hg.term
        refine ⟨Nat.le_trans hle this, fun ht => ?_⟩
        have ht' : t = (s.nodes a).currentTerm := Nat.le_antisymm hle (ht ▸ this)
        exact hg.keep (ht ▸ ht') c (heq ht')
      · rw [nj a hai]; exact ⟨hle, heq⟩
    · rw [ni]; exact ⟨Nat.le_refl _, fun _ => hv⟩
  have votes' : ∀ j, (s'.nodes j).role ≠ .follower → (s'.nodes j).votes.Nodup ∧
      ∀ a ∈ (s'.nodes j).votes, a < N ∧ CommitTo s' a (s'.nodes j).currentTerm j := by
    intro j hr
    by_cases hji : j = i
    · subst hji; rw [ni] at hr ⊢
      rcases hg.votes hr with hv | ⟨hr0, hterm, hv⟩
      · rw [hv, hid]
        refine ⟨by simp, ?_⟩
        intro a ha; simp at ha; subst ha
        exact ⟨hi, .inr (.inr ⟨rfl, ni ▸ hr, by rw [ni]⟩)⟩
      · obtain ⟨nd, mem⟩ := h.votes j hr0
        have old : ∀ a ∈ (s.nodes j).votes, a < N ∧ CommitTo s' a n'.currentTerm j := by
          intro a ha
          obtain ⟨haN, hc⟩ := mem a ha
          refine ⟨haN, hterm ▸ fwd a _ j hc ?_⟩
          intro _ _; exact .inr ⟨hr, hterm⟩
        rcases hv with hv | ⟨q, hq, hm, hn, hv⟩
        · rw [hv]; exact ⟨nd, old⟩
        · rw [hv]
          obtain ⟨hqs, hqd⟩ := hsrc q hq
          refine ⟨List.nodup_cons.2 ⟨hn, nd⟩, ?_⟩
          intro a ha
          rcases List.mem_cons.1 ha with rfl | ha
          · exact ⟨(h.pkt q hqs).1, .inl ⟨q, sent' ▸ List.mem_append_left _ hqs, rfl, hqd, hterm ▸ hm⟩⟩
          · exact old a ha
    · rw [nj j hji] at hr ⊢
      obtain ⟨nd, mem⟩ := h.votes j hr
      refine ⟨nd, fun a ha => ⟨(mem a ha).1, fwd a _ j (mem a ha).2 ?_⟩⟩
      intro e1 e2; exact absurd (e1 ▸ e2) hji
  have leader' : ∀ j, (s'.nodes j).role = .leader → quorum (s'.nodes j) ≤ (s'.nodes j).votes.length := by
    intro j hl
    by_cases hji : j = i
    · subst hji; rw [ni] at hl ⊢
      rw [quorum_congr hg.peers]
      rcases hg.leader hl with hq | ⟨hl0, hv⟩
      · exact hq
      · rw [hv]; exact h.leader j hl0
    · rw [nj j hji] at hl ⊢; exact h.leader j hl
  refine ⟨?_, ?_, commit', ?_, votes', leader', ?_⟩
  · intro j
    by_cases hji : j = i
    · subst hji; rw [ni, hg.id, hg.peers]; exact h.node j
    · rw [nj j hji]; exact h.node j
  · intro p hp
    rw [sent'] at hp
    rcases List.mem_append.1 hp with hp | hp
    · exact h.pkt p hp
    · obtain ⟨hs, hd⟩ := hg.dst p hp
      refine ⟨by rw [hs, hid]; exact hi, ?_⟩
      rcases hd with hd | ⟨q, hq, hd⟩
      · rw [(h.node i).2] at hd; exact (mem_others.1 hd).1
      · rw [hd]; exact (h.pkt q (hsrc q hq).1).1
  · intro a t c c' h1 h2
    have key : ∀ c c', CommitTo s' a t c → CommitTo s' a t c' → a = i ∧ t = n'.currentTerm ∧
        n'.votedFor = some c → c = c' := by
      intro c c' _ h2 ⟨hai, ht, hv⟩
      subst hai
      have := (commit' a t c' h2).2 (by rw [ni]; exact ht)
      rw [ni, hv] at this; exact Option.some.inj this
    rcases back a t c h1 with h1' | h1'
    · rcases back a t c' h2 with h2' | h2'
      · exact h.uniq a t c c' h1' h2'
      · exact (key c' c h2 h1 h2').symm
    · exact key c c' h1 h2 h1'
  · intro t c he
    rcases (el' t c).1 he with he | ⟨hn, ht, hci⟩
    · obtain ⟨Q, hQ, hc⟩ := h.elected t c he
      refine ⟨Q, hQ, fun a ha => fwd a t c (hc a ha) ?_⟩
      intro e1 e2; subst e1 e2; exact .inl he
    · rw [ht, hci]
      have hl := newLeader_role hn
      have hr : (s'.nodes i).role ≠ .follower := by rw [ni, hl]; intro h; cases h
      obtain ⟨nd, mem⟩ := votes' i hr
      have hq := leader' i (by rw [ni]; exact hl)
      rw [ni] at nd mem hq
      refine ⟨n'.votes, ⟨nd, fun a ha => (mem a ha).1, ?_⟩, fun a ha => (mem a ha).2⟩
      have hp : n'.peers = others N i := hg.peers.trans (h.node i).2
      simp only [quorum, hp, others_length hi] at hq
      have : N - 1 + 1 = N := by omega
      rw [this] at hq; exact hq

theorem inv_init (N : Nat) : Inv N (System.init N) := by
  constructor <;> simp [System.init, Node.init, CommitTo, VotePkt]

theorem inv_step {N s s'} (h : Inv N s) (hs : Step N s s') : Inv N s' := by
  cases hs with
  | electionTimeout i hi => exact preserve h hi (good_timeout (h.pre i)) (by simp)
  | heartbeat i hi => exact preserve h hi (good_heartbeat (h.pre i)) (by simp)
  | clientRequest i cmd hi => exact preserve h hi (good_client (h.pre i) cmd) (by simp)
  | deliver p hp =>
    exact preserve h (h.pkt p hp).2 (good_recv (h.pre _) p) (by intro q hq; cases hq; exact ⟨hp, rfl⟩)
  | restart i hi => exact preserve h hi (good_restart _) (by simp)

theorem inv_reachable {N s} (hs : Reachable N s) : Inv N s := by
  induction hs with
  | init => exact inv_init N
  | step _ hst ih => exact inv_step ih hst

end Examples.Raft.Proof

open Examples.Raft.Proof in
/-- At most one leader per term, in every execution. -/
theorem Examples.Raft.electionSafety : Examples.Raft.Spec.electionSafety := by
  intro N s hs t i j hi hj
  have h := inv_reachable hs
  obtain ⟨Q₁, hQ₁, hc₁⟩ := h.elected t i hi
  obtain ⟨Q₂, hQ₂, hc₂⟩ := h.elected t j hj
  obtain ⟨a, ha₁, ha₂⟩ := quorum_inter hQ₁ hQ₂
  exact h.uniq a t i j (hc₁ a ha₁) (hc₂ a ha₂)


/-! ## The model is not vacuous

A 3-node run that elects node 0 in term 1: its election timer fires, node 1
receives the vote request and grants it, node 0 receives the vote. -/

namespace Examples.Raft.Proof
open Examples.Raft Examples.Raft.Spec

def demo₁ : System := (System.init 3).apply 0 .electionTimeout
def demo₂ : System := demo₁.apply 1 (.recv ⟨0, 1, .requestVote 1 0 0⟩)
def demo₃ : System := demo₂.apply 0 (.recv ⟨1, 0, .vote 1 true⟩)

/-- Unfolds the simulation steps of the demo run. -/
macro "run_demo" : tactic => `(tactic| simp [demo₁, demo₂, demo₃, System.apply, System.update, System.init,
  step, startElection, observeTerm, onRequestVote, onVote, becomeLeader_fields, newLeader, Msg.term, Node.init, others,
  quorum, send, Node.lastIndex, Node.lastTerm, termAt, List.range_succ, role_beq, bne])

example : Reachable 3 demo₃ ∧ demo₃.elected = [(1, 0)] := by
  refine ⟨?_, by run_demo⟩
  have r₁ : Reachable 3 demo₁ := .step .init (.electionTimeout _ 0 (by decide))
  have r₂ : Reachable 3 demo₂ := .step r₁ (.deliver _ ⟨0, 1, .requestVote 1 0 0⟩ (by run_demo))
  exact .step r₂ (.deliver _ ⟨1, 0, .vote 1 true⟩ (by run_demo))

end Examples.Raft.Proof
