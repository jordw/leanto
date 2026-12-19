import Examples.Paxos

/-!
# Proposed spec: Paxos's acceptor, proposer and learner rules

`Specs/Paxos.lean` states agreement over whole executions. This file states
the single-step rules it rests on, for every node and event (reachable or
not), in terms of an order on ballots that is written out here, not taken
from the code: round first, then node id. Proved in
`Proofs/PaxosTransitions.lean`. Proposed, not adopted: `Specs/` is
human-owned.

Not stated, because it is false for an arbitrary node: "a chosen value never
changes". `step` on `decided v` sets `chosen := some v` whatever it held
before, so finality is a property of reachable states only (it is
`stableAgreement` in `Specs/Paxos.lean`), not of the transition.
-/

namespace Examples.Paxos.Spec
open Examples.Paxos

/-- Ballot order: lower round first, then lower node id. -/
def Before (a b : Ballot) : Prop := a.round < b.round ∨ (a.round = b.round ∧ a.node < b.node)

/-- `a` is below `b` or the same ballot. -/
def AtMost (a b : Ballot) : Prop := a = b ∨ Before a b

/-- The acceptor's promise only goes up: a node that has promised `p` has, after any step,
promised `p` or a higher ballot. -/
def promiseMonotone : Prop := ∀ (n : Node) (e : Event) (p : Ballot), n.promised = some p →
  ∃ p', (step n e).1.promised = some p' ∧ AtMost p p'

/-- An acceptor that holds an accepted proposal `(b, v)` has promised `b` or higher. -/
def AcceptedWithinPromise (n : Node) : Prop := ∀ (b : Ballot) (v : Value), n.accepted = some (b, v) →
  ∃ p, n.promised = some p ∧ AtMost b p

/-- Accepting never goes below a promise: a fresh node satisfies `AcceptedWithinPromise`, and every
step preserves it. (So an acceptor that promised `b` never accepts a ballot under `b`.) -/
def acceptRespectsPromise : Prop :=
  (∀ id peers, AcceptedWithinPromise (Node.init id peers)) ∧
  ∀ (n : Node) (e : Event), AcceptedWithinPromise n → AcceptedWithinPromise (step n e).1

/-- A promise tells the truth and binds: if a step sends `promise b acc`, then `acc` is the
node's accepted proposal and the node has promised exactly `b` (and so cannot accept below it). -/
def promiseBinds : Prop := ∀ (n : Node) (e : Event) (q : Packet) (b : Ballot) (acc : Option (Ballot × Value)),
  q ∈ (step n e).2 → q.msg = .promise b acc →
    (step n e).1.promised = some b ∧ (step n e).1.accepted = acc

/-- The proposer's choice rule: from a set of promises, `pickValue` returns the value accepted
with the highest ballot among them, and its own value only if none reports an accepted proposal. -/
def pickValueHighest : Prop := ∀ (own : Value) (ps : List (NodeId × Option (Ballot × Value))) (v : Value),
  pickValue own ps = v →
    (v = own ∧ ∀ p ∈ ps, p.2 = none) ∨
    (∃ p ∈ ps, ∃ b, p.2 = some (b, v) ∧
      ∀ q ∈ ps, ∀ b' w, q.2 = some (b', w) → AtMost b' b)

/-- A learner decides on a quorum or on word of one: if `chosen` changes from `none` to `some v`
in a step, either the event is a `decided v` message, or the node was in the accepting phase
for `v` and holds at least a quorum of acknowledgements. -/
def chosenFromQuorum : Prop := ∀ (n : Node) (e : Event) (v : Value),
  n.chosen = none → (step n e).1.chosen = some v →
    (∃ p : Packet, e = .recv p ∧ p.msg = .decided v) ∨
    (n.phase = .accepting v ∧ quorum n ≤ (step n e).1.acks.length)

/-- Ballots are fresh: a node keeps its own id in its ballot, never lowers its round, and
moves to a ballot only with a strictly higher round (so two proposers never share a ballot and
a proposer never reuses one). -/
def ballotsFresh : Prop := ∀ (n : Node) (e : Event), n.ballot.node = n.id →
  (step n e).1.id = n.id ∧ (step n e).1.ballot.node = n.id ∧
  n.ballot.round ≤ (step n e).1.ballot.round ∧
  ((step n e).1.ballot ≠ n.ballot → n.ballot.round < (step n e).1.ballot.round)

end Examples.Paxos.Spec
