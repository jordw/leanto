import Examples.Paxos

/-!
# Spec: Paxos agreement

A model of a whole cluster running `Examples.Paxos.step`, and the property
that no two nodes ever choose different values.

The network is a set of every packet ever sent. Any of them can be delivered
to its destination at any time, any number of times, in any order, or never:
that covers loss, duplication, delay and reordering. Any node can time out or
be asked to propose a value at any time. Every transition runs the
protocol's own `step`, the function leanto compiles.

Assumptions, all in `System.init`: every node starts as `Node.init i peers`
with the same `peers` list, its own id `i`, and nothing in flight. Ids are
distinct because node `i` is the node at index `i`. `peers` may be any list
(duplicates included), and nodes outside `peers` may still propose.
-/

namespace Examples.Paxos.Spec
open Examples.Paxos

structure System where
  nodes : NodeId → Node
  /-- Every packet sent so far, in sending order. Never shrinks. -/
  sent : List Packet

def System.init (peers : List NodeId) : System :=
  { nodes := fun i => Node.init i peers, sent := [] }

/-- Run one event at node `i` through `step`; its packets join the network. -/
def System.apply (s : System) (i : NodeId) (e : Event) : System :=
  let r := step (s.nodes i) e
  { nodes := fun j => if j = i then r.1 else s.nodes j, sent := s.sent ++ r.2 }

inductive Step : System → System → Prop
  | propose (s : System) (i : NodeId) (v : Value) : Step s (s.apply i (.propose v))
  | timeout (s : System) (i : NodeId) : Step s (s.apply i .timeout)
  /-- Any packet ever sent, delivered (again) to its destination. -/
  | deliver (s : System) (p : Packet) : p ∈ s.sent → Step s (s.apply p.dst (.recv p))

inductive Reachable : System → Prop
  | init (peers : List NodeId) : Reachable (System.init peers)
  | step {s s' : System} : Reachable s → Step s s' → Reachable s'

/-- Agreement: in every reachable state, any two chosen values are equal. -/
def agreement : Prop :=
  ∀ s, Reachable s → ∀ i j v w,
    (s.nodes i).chosen = some v → (s.nodes j).chosen = some w → v = w

/-- `s'` follows `s` after zero or more transitions. -/
inductive Steps : System → System → Prop
  | refl (s : System) : Steps s s
  | step {s s' s'' : System} : Step s s' → Steps s' s'' → Steps s s''

/-- Stable agreement: if node `i` has chosen `v` in a reachable state `s`,
then in `s` and in every state `s'` reachable from it, any value chosen by
any node `j` is `v`. `agreement` compares two nodes in one state; this also
rules out a value chosen later, after every node holding `v` has moved on.
Taking `s' = s` (no steps), it implies `agreement`. -/
def stableAgreement : Prop :=
  ∀ s, Reachable s → ∀ s', Steps s s' → ∀ i j v w,
    (s.nodes i).chosen = some v → (s'.nodes j).chosen = some w → v = w

end Examples.Paxos.Spec
