import Examples.Raft
import Examples.RaftKit

/-!
# Spec: Raft election safety

A model of a whole cluster running `Examples.Raft.step`, and the property
that no two nodes ever become leader in the same term, over whole executions.

The network is the list of every packet ever sent. Any of them can be
delivered to its destination at any time, any number of times, in any order,
or never: that covers loss, duplication, delay, reordering and partitions.
Any cluster member can have its election timer fire, a heartbeat tick, a
client request, or a crash and restart, at any time. Every transition runs
the protocol's own `step` (the function leanto compiles), or `Node.restart`.

`elected` is history: when a step makes a node leader, or leader of a new
term, `(term, id)` is appended (the same condition as the simulator's
checker, `Cluster.observe`). A leader that later steps down stays recorded.

Assumptions:
* A fixed cluster of `size` nodes with ids `0, …, size - 1`; node `i` starts
  as `Node.init i (others size i)`: distinct ids, each node's peers are all
  the other members, nothing in flight, nobody elected.
* Only cluster members take steps (a packet is delivered to its `dst`; that
  `dst` is always a member is proved, not assumed).
* Crash recovery: a restart keeps exactly the persistent state
  (`currentTerm`, `votedFor`, `log`) and resets the rest, as `Node.restart`
  says. This is an assumption about the host: it must write those fields to
  stable storage before sending the packets a step returns.

`electionSafetyUnderKit` (at the end) states the same property for the
assumption kit (docs/design.md §3.8): in every environment that commits no
fault outside `Examples.RaftKit.Faults.spec`. What a `Faults` allows is the
relation `Examples.RaftEnv.EnvStep` below: the cluster of this file run by an
environment that commits exactly the faults a `Faults` allows.
Transmissions are positions in `System.sent` (it lists every packet in
sending order, repeats included), so duplication and reordering are about
which positions have been delivered, and in which order.
-/

namespace Examples.Raft.Spec
open Examples.Raft

/-- The other members of a cluster of `size` nodes, as `Cluster.init` gives them. -/
def others (size : Nat) (i : NodeId) : List NodeId := (List.range size).filter (· != i)

structure System where
  nodes : NodeId → Node
  /-- Every packet sent so far, in sending order. Never shrinks. -/
  sent : List Packet
  /-- Every election won so far, as (term, leader), oldest first. Never shrinks. -/
  elected : List (Term × NodeId)

def System.init (size : Nat) : System :=
  { nodes := fun i => Node.init i (others size i), sent := [], elected := [] }

/-- The step from `before` to `after` made the node leader, or leader of a new term. -/
def newLeader (before after : Node) : Bool :=
  after.role == .leader && (before.role != .leader || before.currentTerm != after.currentTerm)

/-- Node `i` becomes `r.1` and sends `r.2`; a new leader is recorded. -/
def System.update (s : System) (i : NodeId) (r : Node × List Packet) : System :=
  { nodes := fun j => if j = i then r.1 else s.nodes j
    sent := s.sent ++ r.2
    elected := if newLeader (s.nodes i) r.1 then s.elected ++ [(r.1.currentTerm, i)] else s.elected }

/-- Run one event at node `i` through `step`. -/
def System.apply (s : System) (i : NodeId) (e : Event) : System := s.update i (step (s.nodes i) e)

inductive Step (size : Nat) : System → System → Prop
  | electionTimeout (s : System) (i : NodeId) : i < size → Step size s (s.apply i .electionTimeout)
  | heartbeat (s : System) (i : NodeId) : i < size → Step size s (s.apply i .heartbeat)
  | clientRequest (s : System) (i : NodeId) (cmd : String) : i < size →
      Step size s (s.apply i (.clientRequest cmd))
  /-- Any packet ever sent, delivered (again) to its destination. -/
  | deliver (s : System) (p : Packet) : p ∈ s.sent → Step size s (s.apply p.dst (.recv p))
  /-- Crash and restart: only the persistent state survives. Nothing is sent. -/
  | restart (s : System) (i : NodeId) : i < size → Step size s (s.update i ((s.nodes i).restart, []))

inductive Reachable (size : Nat) : System → Prop
  | init : Reachable size (System.init size)
  | step {s s' : System} : Reachable size s → Step size s s' → Reachable size s'

/-- Election safety: in every execution of any cluster, at most one node is
ever elected leader in a given term. -/
def electionSafety : Prop :=
  ∀ size s, Reachable size s → ∀ t i j, (t, i) ∈ s.elected → (t, j) ∈ s.elected → i = j

end Examples.Raft.Spec

/-! ## Raft under an environment fault set (the assumption kit) -/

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

namespace Examples.Raft.Spec

/-- Election safety in every environment that commits no fault outside
`Faults.spec` (no misdelivery, forgery, lost persistent field, or send
before sync). -/
def electionSafetyUnderKit : Prop :=
  ∀ f : Examples.RaftKit.Faults, f.le Examples.RaftKit.Faults.spec = true →
    ∀ size w, Examples.RaftEnv.EnvReachable f size w →
      ∀ t i j, (t, i) ∈ w.sys.elected → (t, j) ∈ w.sys.elected → i = j

end Examples.Raft.Spec
