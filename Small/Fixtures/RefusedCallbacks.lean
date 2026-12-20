import Leanto
/-! A function passed in as a parameter may only be called on all of its arguments. Each of these
keeps one that it is not allowed to: stored in a value, or passed on partly applied. -/
namespace Small.Fixtures.RefusedCallbacks

/-- A callback stored in a list. -/
@[leanto] def stored (f : Nat → Nat) (x : Nat) : Nat := ([f, f].map fun h => h x).length

/-- A callback stored in an option. -/
@[leanto] def storedOpt (f : Nat → Nat) (x : Nat) : Nat := (if x == 0 then none else some f).elim 0 (· x)

def twiceOf (h : Nat → Nat) (x : Nat) : Nat := h (h x)

/-- A callback passed on with one of its arguments given. -/
@[leanto] def passedOn (g : Nat → Nat → Nat) (x : Nat) : Nat := twiceOf (g 1) x

end Small.Fixtures.RefusedCallbacks
