import Leanto
/-! What the refusals of RefusedCallbackLoops.lean say to write: each of these is translated. -/
namespace Small.Fixtures.CallbackLoopAdvice

@[leanto] def foldSum (f : Nat → Nat) (xs : List Nat) : Nat := xs.foldl (fun t x => t + f x) 0

def total (f : Nat → Nat) : List Nat → Nat → Nat
  | [], t => t
  | x :: xs, t => total f xs (t + f x)
@[leanto] def ownSum (f : Nat → Nat) (xs : List Nat) : Nat := total f xs 0

@[leanto] def byMap (f : Nat → Nat) (xs : List Nat) : List Nat := xs.map f

@[leanto] def byFilterMap (f : Nat → Nat) (xs : List Nat) : List Nat := xs.filterMap fun x => if x == 0 then none else some (f x)

@[leanto] def byFilter (f : Nat → Nat) (xs : List Nat) : List Nat := xs.filter fun x => f x == 0

def go (f : Nat → Nat) : List Nat → List Nat → List Nat
  | [], made => made.reverse
  | x :: rest, made => go f rest (f x :: made)
@[leanto] def byArgument (f : Nat → Nat) (xs : List Nat) : List Nat := go f xs []

end Small.Fixtures.CallbackLoopAdvice
