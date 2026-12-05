import Specs.Paxos

/-!
# Proposed spec: Paxos agreement is stable over whole executions

A proposal for `Specs/Paxos.lean` (Specs/ is human-owned: this file holds
the text until a human adopts it; see proposals/README.md).

`Spec.agreement` compares the values chosen by two nodes in one state. It
does not by itself say that a value, once chosen somewhere, stays the only
one: a node could, in principle, choose `v`, and later (after every node
holding `v` has moved on) another node could choose `w`. `stableAgreement`
rules that out: once any node has chosen `v`, every node that chooses at any
later point of the execution chooses `v`. Taking the later point to be the
same state (no steps), it implies `Spec.agreement`.

Assumptions: the same as `Specs/Paxos.lean` (all in `System.init`); this
file adds none.

Same model as `Specs/Paxos.lean`: `Steps s s'` is any finite sequence (zero
or more) of the transitions `Step` allows.
-/

namespace Examples.Paxos.Spec

/-- `s'` follows `s` after zero or more transitions. -/
inductive Steps : System → System → Prop
  | refl (s : System) : Steps s s
  | step {s s' s'' : System} : Step s s' → Steps s' s'' → Steps s s''

/-- Stable agreement: if node `i` has chosen `v` in a reachable state `s`,
then in `s` and in every state `s'` reachable from it, any value chosen by
any node `j` is `v`. -/
def stableAgreement : Prop :=
  ∀ s, Reachable s → ∀ s', Steps s s' → ∀ i j v w,
    (s.nodes i).chosen = some v → (s'.nodes j).chosen = some w → v = w

end Examples.Paxos.Spec
