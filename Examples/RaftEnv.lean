import Specs.Raft
import Examples.RaftKit

/-!
# Raft under an environment fault set

The meaning of `Examples.RaftKit.Faults` as a transition relation: the
cluster of `Specs/Raft.lean` (its `System`, `System.apply`, `System.update`)
run by an environment that commits exactly the faults a `Faults` allows.
`Proofs/RaftKit.lean` proves that under `Faults.spec` this relation has the
same reachable systems as `Spec.Step`, and that under any fault set at most
as weak as `Faults.spec` election safety holds.

Transmissions are positions in `System.sent` (it lists every packet in
sending order, repeats included), so duplication and reordering are about
which positions have been delivered, and in which order.
-/

namespace Examples.RaftEnv
open Examples.Raft Examples.Raft.Spec Examples.RaftKit

structure World where
  sys : System
  /-- Per node: its persistent state before its latest step (what a store
  that lags one step behind holds). -/
  previous : NodeId → Persistent
  /-- Transmissions delivered so far, newest first, with repeats. -/
  delivered : List Nat

def World.init (size : Nat) : World :=
  { sys := System.init size, previous := fun i => ((System.init size).nodes i).persistent, delivered := [] }

/-- Node `i` steps on event `e`. -/
def World.run (w : World) (i : NodeId) (e : Event) : World :=
  { w with sys := w.sys.apply i e,
           previous := fun j => if j = i then (w.sys.nodes i).persistent else w.previous j }

def link (p : Packet) : NodeId × NodeId := (p.src, p.dst)

/-- Delivering transmission `k`, packet `p`, now, is within what `f` allows
of the network. -/
def Deliverable (f : Faults) (w : World) (k : Nat) (p : Packet) : Prop :=
  w.sys.sent[k]? = some p ∧
  (f.duplication = true ∨ k ∉ w.delivered) ∧
  -- in order on its link: nothing later on the link was delivered before it
  (f.reordering = true ∨ ∀ k' ∈ w.delivered, ∀ q, w.sys.sent[k']? = some q → link q = link p → k' ≤ k) ∧
  -- without loss or reordering, nothing earlier on the link is skipped
  (f.loss = true ∨ f.reordering = true ∨
    ∀ k' < k, ∀ q, w.sys.sent[k']? = some q → link q = link p → k' ∈ w.delivered)

/-- A node `n`, whose persistent state before its latest step was `prev`,
may restart with persistent state `ps`. -/
def Restorable (f : Faults) (n : Node) (prev ps : Persistent) : Prop :=
  (f.sendBeforeSync = true ∧ ps = prev) ∨
  ((ps.currentTerm = n.currentTerm ∨ f.loseTerm = true) ∧ (ps.votedFor = n.votedFor ∨ f.loseVote = true) ∧
    (ps.log = n.log ∨ f.loseLog = true))

inductive EnvStep (f : Faults) (size : Nat) : World → World → Prop
  | electionTimeout (w : World) (i : NodeId) : i < size → EnvStep f size w (w.run i .electionTimeout)
  | heartbeat (w : World) (i : NodeId) : i < size → EnvStep f size w (w.run i .heartbeat)
  | clientRequest (w : World) (i : NodeId) (cmd : String) : i < size →
      EnvStep f size w (w.run i (.clientRequest cmd))
  /-- Transmission `k` reaches its destination, or with misdelivery any member. -/
  | deliver (w : World) (k : Nat) (p : Packet) (j : NodeId) : Deliverable f w k p →
      (j = p.dst ∨ (f.misdelivery = true ∧ j < size)) →
      EnvStep f size w { w.run j (.recv p) with delivered := k :: w.delivered }
  /-- Any packet at all reaches any member. -/
  | forge (w : World) (p : Packet) (j : NodeId) : f.forgery = true → j < size →
      EnvStep f size w (w.run j (.recv p))
  | restart (w : World) (i : NodeId) (ps : Persistent) : f.crash = true → i < size →
      Restorable f (w.sys.nodes i) (w.previous i) ps →
      EnvStep f size w { w with
        sys := w.sys.update i (Node.recover (w.sys.nodes i).id (w.sys.nodes i).peers ps, [])
        previous := fun j => if j = i then ps else w.previous j }

inductive EnvReachable (f : Faults) (size : Nat) : World → Prop
  | init : EnvReachable f size (World.init size)
  | step {w w' : World} : EnvReachable f size w → EnvStep f size w w' → EnvReachable f size w'

end Examples.RaftEnv
