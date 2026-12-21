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


structure Pt where
  x : Nat
  y : Nat

/-- A callback taking a list. -/
@[leanto] def listArg (f : List Nat → Nat) (x : Nat) : Nat := f [x]

/-- A callback returning a list. -/
@[leanto] def listRes (f : Nat → List Nat) (x : Nat) : Nat := (f x).length

/-- A callback taking an array. -/
@[leanto] def arrayArg (f : Array Nat → Nat) (x : Nat) : Nat := f #[x]

/-- A callback returning a map. -/
@[leanto] def mapRes (f : Nat → Leanto.Map Nat Nat) (x : Nat) : Nat := (f x).size

/-- A callback taking a set. -/
@[leanto] def setArg (f : Leanto.Set Nat → Nat) (x : Nat) : Nat := f Leanto.Set.empty

/-- A callback taking a structure (which has a host twin). -/
@[leanto] def structArg (f : Pt → Nat) (x : Nat) : Nat := f ⟨x, x⟩

/-- A callback returned inside a value. -/
@[leanto] def returned (f : Nat → Nat) (x : Nat) : Option (Nat → Nat) := if x == 0 then none else some f

end Small.Fixtures.RefusedCallbacks
