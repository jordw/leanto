import Examples.Raft

/-!
# Proposed spec: Raft's state transitions

`Specs/Raft.lean` states election safety over whole executions. This file
states what each single `Examples.Raft.step` promises about the node it
changes, the facts election safety and log safety rest on. Each holds for
every node (reachable or not), every event and every packet. Proved in
`Proofs/RaftTransitions.lean`. Proposed, not adopted: `Specs/` is
human-owned.
-/

namespace Examples.Raft.Spec
open Examples.Raft

/-- A node's term never goes down. -/
def termMonotone : Prop := ∀ (n : Node) (e : Event), n.currentTerm ≤ (step n e).1.currentTerm

/-- One vote per term: within a term, a node's vote never changes once cast (`votedFor` is
cleared only by moving to a higher term). -/
def voteStable : Prop := ∀ (n : Node) (e : Event) (c : NodeId),
  (step n e).1.currentTerm = n.currentTerm → n.votedFor = some c → (step n e).1.votedFor = some c

/-- A granted vote is recorded and addressed: if a step sends `vote t true` (to anyone), the
node's term is then `t`, its `votedFor` is the sender of the request, and the vote goes to
that sender. -/
def grantRecordsVote : Prop := ∀ (n : Node) (p : Packet) (q : Packet) (t : Term),
  q ∈ (step n (.recv p)).2 → q.msg = .vote t true →
    (step n (.recv p)).1.currentTerm = t ∧ (step n (.recv p)).1.votedFor = some p.src ∧ q.dst = p.src

/-- A vote is granted only to a candidate that is at least as up to date: its last log term is
higher, or equal with a last index at least as high (Raft §5.4.1), and its term is not behind. -/
def grantRequiresUpToDate : Prop := ∀ (n : Node) (src dst : NodeId) (t li lt : Nat) (q : Packet) (t' : Term),
  q ∈ (step n (.recv { src, dst, msg := .requestVote t li lt })).2 → q.msg = .vote t' true →
    n.currentTerm ≤ t ∧ (n.lastTerm < lt ∨ (n.lastTerm = lt ∧ n.lastIndex ≤ li))

/-- A node that becomes leader in a step holds a quorum of votes for its current term: it was
not leader before, is leader after, and its `votes` count reaches `quorum`. -/
def leaderNeedsQuorum : Prop := ∀ (n : Node) (e : Event),
  n.role ≠ .leader → (step n e).1.role = .leader → quorum (step n e).1 ≤ (step n e).1.votes.length

/-- A leader appends and never rewrites: if a node is leader before and after a step, its old
log is a prefix of its new log. -/
def leaderAppendOnly : Prop := ∀ (n : Node) (e : Event),
  n.role = .leader → (step n e).1.role = .leader → n.log.toList <+: (step n e).1.log.toList

/-- The commit index never goes down. -/
def commitMonotone : Prop := ∀ (n : Node) (e : Event), n.commitIndex ≤ (step n e).1.commitIndex

end Examples.Raft.Spec
