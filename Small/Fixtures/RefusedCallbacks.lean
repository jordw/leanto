import Leanto
/-! A function passed in as a parameter may only be called on all of its arguments. Each of these
keeps one that it is not allowed to: stored, partially applied, passed on partially applied. -/
namespace Small.Fixtures.RefusedCallbacks

/-- A callback stored in a value. -/
@[leanto] def stored (f : Nat → Nat) (x : Nat) : Nat × (Nat → Nat) := (x, f)

/-- A two-argument callback called on one argument. -/
@[leanto] def partial_ (g : Nat → Nat → Nat) (x : Nat) : Nat → Nat := fun y => (g x) y + 0

def twiceOf (h : Nat → Nat) (x : Nat) : Nat := h (h x)

/-- A callback passed on with one of its arguments given. -/
@[leanto] def passedOn (g : Nat → Nat → Nat) (x : Nat) : Nat := twiceOf (g 1) x

end Small.Fixtures.RefusedCallbacks
