import Leanto
/-! Call-only host callbacks: an exported function takes a function of values that leanto exports and may
only call it on arguments (or pass it on, unchanged, to what it calls). The host passes the function. -/
namespace Small.Fixtures.Callbacks

/-- A callback called twice on what it returned. -/
@[leanto] def twice (f : Nat → Nat) (x : Nat) : Nat := f (f x)

/-- A callback of two arguments. -/
@[leanto] def combine (f : Nat → Nat → Nat) (a b : Nat) : Nat := f (f a b) (f b a)

/-- A predicate: a callback that returns a Bool. -/
@[leanto] def pick (p : Nat → Bool) (x y : Nat) : Nat := if p x then x else y

/-- A callback that returns a string. -/
@[leanto] def label (f : Nat → String) (n : Nat) : String := f n ++ "!"

/-- A callback inside a function that a fold calls for each element of a list. -/
@[leanto] def sumMapped (f : Nat → Nat) (xs : List Nat) : Nat := xs.foldl (fun acc x => acc + f x) 0

/-- A definition of its own, passed the callback unchanged, recursive on a number. -/
def applyN (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => applyN f n (f x)

/-- A callback passed along to `applyN`. -/
@[leanto] def iterate (f : Nat → Nat) (n x : Nat) : Nat := applyN f n x

/-- A callback of strings and integers. -/
@[leanto] def shift (f : Int → Int) (s : String) (x : Int) : String := s ++ toString (f x)

end Small.Fixtures.Callbacks
