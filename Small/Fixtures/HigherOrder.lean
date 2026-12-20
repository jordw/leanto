import Leanto
/-! Higher-order definitions inside Lean, by specialisation: a helper with a
function-typed parameter is translated once per known function it is actually
called with (a definition, a lambda, or a partial application), so the
generated code stays first-order. Exported functions themselves take no
function parameters (those are host callbacks, refused in `Refused`). -/
namespace Small.Fixtures.HigherOrder

/-- Used as the function argument below. -/
def inc (x : Nat) : Nat := x + 1

def addK (k x : Nat) : Nat := x + k

def double (x : Nat) : Nat := x + x

/-- The higher-order helper: called only with known functions from here. -/
def applyTwice (f : Nat → Nat) (x : Nat) : Nat := f (f x)

def choose (p : Nat → Bool) (x y : Nat) : Nat := if p x then y else x

/-- Recursion that keeps the same function argument at every call. -/
def iterate (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => iterate f n (f x)

@[leanto] def withDef (x : Nat) : Nat := applyTwice inc x

@[leanto] def withLambda (x : Nat) : Nat := applyTwice (fun y => y * 3 + 1) x

@[leanto] def withPartial (x k : Nat) : Nat := applyTwice (addK k) x

@[leanto] def withTwo (x : Nat) : Nat := applyTwice inc x + applyTwice double x

@[leanto] def withChosen (x y k : Nat) : Nat := choose (fun z => z > k) x y

@[leanto] def iterated (n x k : Nat) : Nat := iterate (addK k) n x

@[leanto] def iteratedDef (n x : Nat) : Nat := iterate inc n x

/-- A known function passed onward: `applyTwice` specialised to a lambda whose
body is itself a specialised call. -/
@[leanto] def nested (x : Nat) : Nat := applyTwice (fun y => applyTwice inc y) x

end Small.Fixtures.HigherOrder
