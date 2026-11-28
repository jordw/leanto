import Examples.Raft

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
