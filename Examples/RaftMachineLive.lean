import Leanto
import Examples.RaftMachine

/-!
# Raft leader election liveness (sibling of `Examples.RaftMachine`)

Liveness for the same bounded model as `Examples.RaftMachine.raftElection`
(3 nodes, at most 2 election timeouts in all, no heartbeats, client requests
or restarts, empty logs, any sent packet deliverable again at any time):
the step function, input list, invariants and `settled` are that machine's,
unchanged — only `fair`, `live` and `atBound` are added, in a sibling
machine, so `raftElection`'s own output (and `tests/machine/raft.sh`'s
exit 0) does not change.

## Fairness assumed, precisely

Weak fairness of delivering *each packet in flight*: one `FairAction` family
per packet of `Examples.RaftMachine.alphabet`, the family of the single
input `.deliver p`. Such an input is enabled exactly once `p` has been sent
(`p ∈ sent`, and `sent` only grows in this model), so weak fairness of the
family says: a run that stays forever in states where `p` is undelivered
must deliver `p` (and, `p` staying in `sent`, deliver it again — redelivery
is idempotent here once processed). No fairness is assumed on election
timeouts: a run may spend both timeouts, waste them on voted-for candidates,
or never fire one where the model lets it choose.

## The two properties, and what the bounded model says about each

* `raftLeaderEventually`, `leaderEventually`: `◇` some node is leader.
  The checker *holds* this in the bounded model under the delivery
  fairness above (no fair lasso anywhere, at the bound or below it).
  Read that with the bound in view: it is not a theorem about unbounded
  Raft. The pattern that defeats election in real Raft — every node's
  timeout firing together, term after term, each candidate voted for
  only by itself — needs three candidacies in a single term (and then
  again in the next), which a budget of 2 timeouts in all excludes:
  with at most two candidacies ever, the third node is free to vote,
  and the fairness above eventually delivers its vote to one of them.
  Drop the per-packet fairness and the property fails at once (a run
  redelivers one packet for ever and never delivers the decisive vote);
  the pass rests on both assumptions — reliable eventual delivery
  (every packet ever sent, stronger than a real network, which may drop
  packets) and the timeout bound — and the second is the bound's, not
  Raft's.

* `raftLeaderUncontested`, `leaderAfterUncontestedTimeout`:
  `□(uncontested → ◇leader)`, where `uncontested` (below) is: the timeout
  budget is spent, exactly one node is a candidate (voted for itself) and
  every other node is a follower whose term is at most the candidate's and
  whose vote is free or already the candidate's. That is the bounded
  model's encoding of "a timeout with no competing candidate and no
  competing timeout still to come": the candidate's `requestVote`s are in
  flight, each other node is free to answer yes, and (budget spent) no
  rival election can start. Under the same delivery fairness the
  candidate must then collect a yes vote and lead.

Both machines mark `timeouts == 2` states with `atBound`, so a lasso
lying wholly there would be `INCONCLUSIVE (bound)` rather than a bug;
the checker found no fair lasso at all, so neither verdict is
inconclusive. Every verdict is about the bounded model only (inputs
from the machine's list, at most 2 timeouts), as `Machine.checkLive`
prints. The liveness search itself is not certificate-checked
(counterexamples are re-checked by `checkLasso`); a pass says "no fair
lasso", per `proposals/machine-liveness.md`.

-/

namespace Examples.RaftMachineLive
open Leanto
open Examples.Raft
open Examples.Explore.Raft
open Examples.RaftMachine

/-- Some node is leader. -/
def someLeaderC (s : St) : Bool :=
  s.nodes.any fun n => n.role == .leader

/-- A lone candidate with nobody able to compete with it: the timeout
budget is spent (no further timeout can fire in this bounded model), the
candidate voted for itself, and every other node is a follower at a term
no higher than the candidate's whose vote is free (`none`) or already
the candidate's. -/
def uncontested (s : St) : Bool :=
  s.timeouts == cfg.timeouts &&
  s.nodes.any fun c =>
    c.role == .candidate && c.votedFor == some c.id &&
    s.nodes.all fun n =>
      n.id == c.id ||
      (n.role == .follower && n.currentTerm ≤ c.currentTerm &&
        (match n.votedFor with
         | none => true
         | some v => v == c.id))

/-- Weak fairness of delivering each packet: one family per packet of the
bounded alphabet, containing just that packet's delivery input. -/
def fairDeliverEach : List (FairAction Ev) :=
  alphabet.map fun p =>
    ⟨s!"deliver-each-packet {showEv (.deliver p)}", fun e => e == .deliver p⟩

/-- States at the timeout bound: cycles lying wholly here (the split
vote cannot be retried once both timeouts are spent) are artefacts of
the bound, so lassos there are `INCONCLUSIVE (bound)`. -/
def atTimeoutBound (s : St) : Bool := s.timeouts == cfg.timeouts

/-- `◇` some node is leader, under weak fairness of delivering each
packet in flight (no fairness on timeouts) — the unconditional property.
Bounded model: the same step, inputs and invariants as `raftElection`. -/
@[leanto_machine] def raftLeaderEventually : Machine St Ev :=
  { raftElection with
    fair := fairDeliverEach
    live := [⟨"leaderEventually", someLeaderC, none⟩]
    atBound := atTimeoutBound }

/-- `□(uncontested → ◇leader)` under the same delivery fairness: after a
timeout with no competing candidate (and none still to come), the lone
candidate is eventually leader. Same bounded model as above. -/
@[leanto_machine] def raftLeaderUncontested : Machine St Ev :=
  { raftElection with
    fair := fairDeliverEach
    live := [⟨"leaderAfterUncontestedTimeout", someLeaderC, some uncontested⟩]
    atBound := atTimeoutBound }

/-- How many reachable states satisfy the `uncontested` trigger (so the
leads-to above is not vacuous). Printed by
`tests/machine/RaftLiveAnswers.lean`, computed by Lean there. -/
def uncontestedReachableCount : Nat :=
  raftLeaderUncontested.bfs.visitedList.countP uncontested

end Examples.RaftMachineLive
