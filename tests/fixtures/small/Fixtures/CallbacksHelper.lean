import Leanto
/-! A helper that is called in what a function passed in is given, and nowhere else: it once was left out of the file, which was then
refused. And types of the user's called as two of Lean's, which were taken for those. -/
namespace Small.Fixtures.CallbacksHelper
def twice (f : Nat → Nat) (x : Nat) : Nat := f (f x)
def square (x : Nat) : Nat := x * x
@[leanto] def both (f : Nat → Nat) (g : Nat → Nat → Nat) (xs : List Nat) : List Nat := xs.map fun x => g x (twice f x)
@[leanto] def squared (g : Nat → Nat) (x : Nat) : Nat := g (square x)
structure List where
  size : Nat
structure Option where
  price : Nat
  on : Bool
@[leanto] def dear (l : List) (o : Option) : Nat := if o.on then l.size * o.price else l.size
@[leanto] def wider (l : List) : List := { l with size := l.size + 1 }
@[leanto] def report (n : Nat) : String :=
  let xs := both (· + n) (fun a b => a * b) [1, 2, n]
  s!"{xs} {squared (· + 1) n} {dear (wider ⟨n⟩) ⟨3, n % 2 == 0⟩}"
end Small.Fixtures.CallbacksHelper
