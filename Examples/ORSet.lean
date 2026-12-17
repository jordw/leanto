import Leanto
import Leanto.Small.Lib

/-!
# Observed-remove set (OR-Set)

A state-based CRDT: a set of strings replicated across nodes that add and
remove elements independently and exchange their states in any order.

Every add gets a unique tag: the id of the replica that made it and that
replica's counter. The state is the set of every add observed, as
`(element, tag)` pairs, and the set of observed adds that were removed.
`remove e` removes the adds of `e` the replica has seen, and nothing else,
so an add made concurrently elsewhere (with a tag the remover never saw)
survives the merge: adds win over concurrent removes. `merge` is a union of
both sets, which makes it commutative, associative and idempotent: replicas
that have seen the same updates hold the same set, whatever the order and
grouping of the merges.

`run` is a cluster driven by a list of operations (adds, removes and merges
between replicas), so that the generated code can be compared run for run
with Lean.

Written in leanto's subset: the sets are `Leanto.Set`s (ordered, so the
generated code is deterministic), with a `Leanto.Key` order on tags.
-/

namespace Examples.ORSet

abbrev ReplicaId := Nat

/-- A unique tag for one add: the replica that made it, and that replica's
counter at the time. -/
@[leanto] structure Tag where
  replica : ReplicaId
  counter : Nat
  deriving DecidableEq, Repr

/-- Tags in order: by replica, then by counter. -/
def Tag.lt (a b : Tag) : Bool := a.replica < b.replica || (a.replica == b.replica && a.counter < b.counter)

instance : Leanto.Key Tag where
  lt := Tag.lt
  trans {a b c} h h' := by
    obtain ⟨a, a'⟩ := a; obtain ⟨b, b'⟩ := b; obtain ⟨c, c'⟩ := c
    simp only [Tag.lt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at *
    unfold ReplicaId at *; omega
  irrefl := by simp [Tag.lt]
  total {a b} h h' := by
    obtain ⟨a, a'⟩ := a; obtain ⟨b, b'⟩ := b
    simp only [Tag.lt, Bool.or_eq_false_iff, Bool.and_eq_false_imp, decide_eq_false_iff_not, beq_iff_eq, Tag.mk.injEq] at *
    unfold ReplicaId at *; omega

/-- The replicated state. -/
@[leanto] structure State where
  /-- Every add observed: the element and the add's tag. -/
  adds : Leanto.Set (String × Tag) := {}
  /-- The observed adds that were removed (tombstones). -/
  removed : Leanto.Set (String × Tag) := {}

/-- A replica: its id, the counter of its next tag, and its state. -/
@[leanto] structure Replica where
  id : ReplicaId
  clock : Nat := 0
  state : State := {}

/-- `remove e`: tombstone every observed add of `e`. -/
@[leanto] def State.remove (s : State) (e : String) : State :=
  { s with removed := s.removed ∪ s.adds.filter (·.1 == e) }

@[leanto] def State.merge (a b : State) : State :=
  { adds := a.adds ∪ b.adds, removed := a.removed ∪ b.removed }

/-- An observed add of `e` that was not removed. -/
@[leanto] def State.contains (s : State) (e : String) : Bool :=
  s.adds.any fun x => x.1 == e && !s.removed.contains x

@[leanto] def State.elements (s : State) : Leanto.Set String :=
  Leanto.Set.ofList ((s.adds \ s.removed).toList.map (·.1))

@[leanto] def Replica.init (id : ReplicaId) : Replica := { id }

@[leanto] def Replica.add (r : Replica) (e : String) : Replica :=
  { r with clock := r.clock + 1,
           state := { r.state with adds := r.state.adds.insert (e, ⟨r.id, r.clock⟩) } }

@[leanto] def Replica.remove (r : Replica) (e : String) : Replica :=
  { r with state := r.state.remove e }

/-- Receive another replica's state. -/
@[leanto] def Replica.merge (r : Replica) (s : State) : Replica :=
  { r with state := r.state.merge s }

/-! ## A cluster -/

@[leanto] inductive Op where
  | add (replica : ReplicaId) (elem : String)
  | remove (replica : ReplicaId) (elem : String)
  /-- `dst` receives the state of `src`. -/
  | merge (dst src : ReplicaId)
  deriving Repr, Inhabited

@[leanto] def step (rs : Array Replica) : Op → Array Replica
  | .add i e => rs.modify i (·.add e)
  | .remove i e => rs.modify i (·.remove e)
  | .merge i j => match rs[j]? with
    | some src => rs.modify i (·.merge src.state)
    | none => rs

/-- Replicas `0 … n-1`, after `ops`. Operations on missing replicas do nothing. -/
@[leanto] def run (n : Nat) (ops : List Op) : Array Replica :=
  ops.foldl step ((List.range n).toArray.map Replica.init)

end Examples.ORSet
