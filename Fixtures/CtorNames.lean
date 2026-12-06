import Leanto
import Fixtures.CtorNames.Alone

/-! Constructor class names that depend on nothing else in the module
(samples/Python F6): Python names every constructor class `<Type><Ctor>`,
so `Outcome.rejected` is `OutcomeRejected` here, where `Phase` also has a
`rejected`, and in `Fixtures.CtorNames.Alone`, where nothing else does. A
name really taken (the structure `ShapeCircle`) gets a `_`:
`Shape.circle` is `ShapeCircle_`.

Also (samples/Python F10, F12): a function defined by pattern matching
names its parameter after its type (`describe(outcome)`, not `x`), and
`!=` on a type with derived equality is a plain comparison, not a call
through a `BEq` dictionary (`others`). Expected values:
tests/vectors/CtorNames.lean. -/

namespace Fixtures.CtorNames

@[leanto] inductive Phase where
  | requested
  | confirmed
  | rejected (reason : String)

@[leanto] inductive Outcome where
  | requested (id : Nat)
  | rejected (reason : String)

@[leanto] inductive Shape where
  | circle (r : Nat)
  | dot

@[leanto] structure ShapeCircle where
  radius : Nat

@[leanto] structure Item where
  id : Nat
  name : String
  deriving BEq

@[leanto] def describe : Outcome → String
  | .requested id => s!"requested {id}"
  | .rejected reason => s!"rejected: {reason}"

@[leanto] def phaseOf : Outcome → Phase
  | .requested _ => .requested
  | .rejected r => .rejected r

@[leanto] def area : Shape → Nat
  | .circle r => 3 * r * r
  | .dot => 0

@[leanto] def others (xs : List Item) (id : Nat) : List Item :=
  xs.filter (·.id != id)

@[leanto] def withoutName (xs : List Item) (n : String) : List Item :=
  xs.filter (·.name != n)

end Fixtures.CtorNames

namespace Fixtures.CtorNames

/-- A closure made per element and kept (a comprehension's variable is one
cell for all its iterations in Python: each closure must keep its own `n`). -/
structure Adder where
  add : Nat → Nat

def adders (xs : List Nat) : List Adder :=
  xs.map fun n => ⟨fun k => n + k⟩

@[leanto] def addAll (xs : List Nat) (k : Nat) : List Nat :=
  (adders xs).map fun a => a.add k

end Fixtures.CtorNames
