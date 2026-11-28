import Examples.ORSet

/-!
# Spec: the OR-Set is a CRDT with add-wins semantics

Properties of `Examples.ORSet`'s `State.merge`, `State.remove`,
`Replica.add`, `State.contains` and `State.elements`, the functions leanto
compiles, for all states (not only reachable ones).

States are compared as sets (`Equiv`: the same tags in `adds` and in
`removed`), since two hash sets with the same elements need not have the
same internal layout. Every observation (`contains`, `elements`) respects
`Equiv` (`containsRespects`), so equivalent replicas cannot be told apart.

- `merge` is commutative, associative and idempotent: replicas converge,
  whatever the order, grouping and repetition of the merges.
- Add wins: an add whose tag the remover never saw survives a concurrent
  remove, whichever way the two states are merged. The assumption is the
  uniqueness of tags: the adding replica's next tag `⟨r.id, r.clock⟩` occurs
  in neither state (`run` keeps it fresh by giving each replica its own id
  and counter).
- Observed remove: after `remove e` the element is gone, and stays gone
  after merging any state that holds no add of `e` the remover had not seen.
- Whole executions (`run`, any adds, removes and merges in any order): tags
  are unique, so add-wins holds between any two replicas with no assumption.
-/

namespace Examples.ORSet.Spec
open Examples.ORSet

/-- The same set of tags, removed or not. -/
def Equiv (a b : State) : Prop :=
  (∀ x, x ∈ a.adds ↔ x ∈ b.adds) ∧ (∀ x, x ∈ a.removed ↔ x ∈ b.removed)

def mergeComm : Prop := ∀ a b : State, Equiv (a.merge b) (b.merge a)

def mergeAssoc : Prop := ∀ a b c : State, Equiv ((a.merge b).merge c) (a.merge (b.merge c))

def mergeIdem : Prop := ∀ a : State, Equiv (a.merge a) a

/-- Observations see only the sets. -/
def containsRespects : Prop := ∀ a b : State, Equiv a b → ∀ e, a.contains e = b.contains e

/-- `elements` lists exactly the elements `contains` reports. -/
def elementsIff : Prop := ∀ (s : State) e, e ∈ s.elements ↔ s.contains e = true

/-- Merging a state with an equivalent one changes nothing observable:
`merge` respects `Equiv` (so replicas that converged stay converged). -/
def mergeRespects : Prop :=
  ∀ a a' b b' : State, Equiv a a' → Equiv b b' → Equiv (a.merge b) (a'.merge b')

/-- Add wins over a concurrent remove: replica `r` adds `e` while another
replica, with state `s`, removes `e` without having seen the add. -/
def addWins : Prop :=
  ∀ (r : Replica) (s : State) (e : String),
    let t : Tag := ⟨r.id, r.clock⟩
    (∀ x ∈ r.state.removed, x.2 ≠ t) → (∀ x ∈ s.adds, x.2 ≠ t) → (∀ x ∈ s.removed, x.2 ≠ t) →
    ((r.add e).state.merge (s.remove e)).contains e ∧ ((s.remove e).merge (r.add e).state).contains e

/-- Observed remove: `remove e` removes `e`, and merging a state `t` keeps it
removed when every add of `e` in `t` was observed by the remover. -/
def observedRemove : Prop :=
  ∀ (s t : State) (e : String), (∀ x ∈ t.adds, x.1 = e → x ∈ s.adds) →
    (s.remove e).contains e = false ∧ ((s.remove e).merge t).contains e = false

/-! ## Whole executions

`run n ops` is any execution: replicas `0 … n-1` performing any adds,
removes and merges, in any order. -/

/-- Tags are unique in every execution: no replica holds the next tag of
any replica (the assumption of `addWins`). -/
def tagsFresh : Prop :=
  ∀ n ops i (hi : i < (run n ops).size) j (hj : j < (run n ops).size) x,
    (x ∈ (run n ops)[j].state.adds ∨ x ∈ (run n ops)[j].state.removed) →
    x.2 ≠ ⟨(run n ops)[i].id, (run n ops)[i].clock⟩

/-- Add wins in every execution: if, after any history, replica `i` adds `e`
while replica `j` concurrently removes it, then once the two states are
merged (either way round) `e` is present. -/
def addWinsInRuns : Prop :=
  ∀ n ops i j (hi : i < (run n ops).size) (hj : j < (run n ops).size) (e : String),
    let ri := (run n ops)[i]
    let sj := (run n ops)[j].state
    ((ri.add e).state.merge (sj.remove e)).contains e ∧ ((sj.remove e).merge (ri.add e).state).contains e

end Examples.ORSet.Spec
