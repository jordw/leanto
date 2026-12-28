import Leanto
/-! Call-only host callbacks in the places where the order and the number of host calls could differ between
languages: arguments of a call, operands, short-circuit, branches, lets, folds, recursion, a specialised
helper. CallbacksOrderCheck compares the host's call log with Lean's. -/
namespace Small.Fixtures.CallbacksOrder

@[leanto] def argOrder (f : Nat → Nat) (h : Nat → Nat → Nat) (a b : Nat) : Nat := h (f a) (f b)
@[leanto] def sumOrder (f : Nat → Nat) (a b : Nat) : Nat := f a + f b
@[leanto] def andOrder (p : Nat → Bool) (a b : Nat) : Bool := p a && p b
@[leanto] def orOrder (p : Nat → Bool) (a b : Nat) : Bool := p a || p b
@[leanto] def ifOrder (p : Nat → Bool) (f : Nat → Nat) (a : Nat) : Nat := if p a then f a else f (a + 1)
@[leanto] def condOrder (p : Nat → Bool) (f : Nat → Nat) (a b : Nat) : Nat := if p a && p b then f a else f b
@[leanto] def matchOrder (f : Nat → Nat) (n : Nat) : Nat :=
  match n with
  | k + 1 => f k
  | 0 => f 0 + f 1
@[leanto] def letOrder (f : Nat → Nat) (a b : Nat) : Nat :=
  let x := f a
  let y := f b
  y + x + x
@[leanto] def nested (f : Nat → Nat) (h : Nat → Nat → Nat) (a b : Nat) : Nat := h (h (f a) (f b)) (f (a + 1))
@[leanto] def mapSum (f : Nat → Nat) (xs : List Nat) : Nat := (xs.map f).foldl (· + ·) 0
@[leanto] def foldrOrder (h : Nat → Nat → Nat) (xs : List Nat) : Nat := xs.foldr (fun x acc => h x acc) 0
/-- the same argument twice, and a part of one -/
@[leanto] def foldTwice (h : Nat → Nat → Nat) (xs : List Nat) : Nat := xs.foldl (fun acc x => acc + h x x) 0
@[leanto] def foldFirsts (f : Nat → Nat) (xs : List Nat) : Nat := (xs.map fun x => (x, x + 1)).foldl (fun acc p => acc + f p.1 * p.2) 0
@[leanto] def filterCount (p : Nat → Bool) (xs : List Nat) : Nat := (xs.filter p).length

def goTail (f : Nat → Nat) (acc : Nat) : List Nat → Nat
  | [] => acc
  | x :: xs => goTail f (acc + f x) xs
@[leanto] def recList (f : Nat → Nat) (xs : List Nat) : Nat := goTail f 0 xs

def twiceH (f : Nat → Nat) (x : Nat) : Nat := f (f x)
@[leanto] def spec (f : Nat → Nat) (a : Nat) : Nat := twiceH f a + twiceH f (a + 1)

/-- the callback passed on through two helpers, one of which calls it in a branch -/
def branchH (p : Nat → Bool) (f : Nat → Nat) (x : Nat) : Nat := if p x then f x else x
@[leanto] def viaBranch (p : Nat → Bool) (f : Nat → Nat) (a : Nat) : Nat := branchH p f a + branchH p f (f a)

end Small.Fixtures.CallbacksOrder
