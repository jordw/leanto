import Leanto
import Std.Data.HashMap

/-! The three library functions of the minimal-core trial (docs/spikes/minimal-core):
`List.filter`, `List.find?` and `List.any`, in every shape the trial must keep
faithful: empty, one element, no match, all match, first match, captured
variables, nested use, a function parameter, nullable elements, an order-free
use, short-circuiting, and a long list (100,000 elements, for stack use). The
expected values are Lean's (Fixtures/Replay/MinimalCore.lean). -/

namespace Fixtures.MinimalCore

@[leanto] def evens (xs : List Nat) : List Nat := xs.filter (· % 2 == 0)

@[leanto] def firstBig (xs : List Nat) : Option Nat := xs.find? (· > 10)

@[leanto] def anyBig (xs : List Nat) : Bool := xs.any (· > 10)

/-- One captured variable. -/
@[leanto] def above (k : Nat) (xs : List Nat) : List Nat := xs.filter (· > k)

@[leanto] def firstMultiple (k : Nat) (xs : List Nat) : Option Nat := xs.find? (· % k == 0)

@[leanto] def anyEq (k : Int) (xs : List Int) : Bool := xs.any (· == k)

/-- Two captured variables, and a `let` captured. -/
@[leanto] def between (lo hi : Int) (xs : List Int) : List Int :=
  let hi2 := hi * 2
  xs.filter (fun x => lo ≤ x && x ≤ hi2)

/-- Nested use: `any` inside `filter`'s function, `filter` inside `find?`'s. -/
@[leanto] def common (xs ys : List Nat) : List Nat := xs.filter (fun x => ys.any (· == x))

@[leanto] def firstWithBig (xss : List (List Nat)) : Option (List Nat) :=
  xss.find? (fun l => (l.filter (· > 10)).length ≥ 2)

/-- The same function twice in one module (one copy), and composed. -/
@[leanto] def evensAbove (k : Nat) (xs : List Nat) : List Nat := (above k xs).filter (· % 2 == 0)

/-- A function parameter, not a lambda: the copy takes it. -/
@[leanto] def keepIf (p : Nat → Bool) (xs : List Nat) : List Nat := xs.filter p

@[leanto] def keepSmall (xs : List Nat) : List Nat := keepIf (· < 5) xs

/-- A polymorphic caller: the copy is polymorphic too. -/
@[leanto] def nonEmpty {α : Type} (xss : List (List α)) : List (List α) := xss.filter (fun l => !l.isEmpty)

@[leanto] def nonEmptyNat (xss : List (List Nat)) : List (List Nat) := nonEmpty xss

/-- Strings and nullable elements (`find?` of an `Option`: `Option (Option Nat)`). -/
@[leanto] def firstLong (xs : List String) : Option String := xs.find? (·.length > 3)

@[leanto] def firstSome (xs : List (Option Nat)) : Option (Option Nat) := xs.find? (·.isSome)

@[leanto] def firstSomeBig (xs : List (Option Nat)) : Option (Option Nat) :=
  xs.find? (fun o => match o with | some n => n > 10 | none => false)

/-- Order-free: how many entries of a table are positive (the table's order
cannot be observed). -/
@[leanto] def countPositive (xs : List (String × Int)) : Nat :=
  ((Std.HashMap.ofList xs).toList.filter (·.2 > 0)).length

@[leanto] def anyPositive (xs : List (String × Int)) : Bool :=
  (Std.HashMap.ofList xs).toList.any (·.2 > 0)

/-- Short-circuiting: the function is applied only up to the first match, so
the out-of-range index after it is never read (it would panic). -/
@[leanto] def anyAt (ys : List Nat) (idxs : List Nat) : Bool := idxs.any (fun i => ys[i]! > 5)

@[leanto] def findAt (ys : List Nat) (idxs : List Nat) : Option Nat := idxs.find? (fun i => ys[i]! > 5)

/-- A long list (stack use): 100,000 elements. -/
@[leanto] def longFilter (n : Nat) : Nat := ((List.range n).filter (· % 3 == 0)).length

@[leanto] def longFind (n : Nat) : Option Nat := (List.range n).find? (· + 1 == n)

@[leanto] def longAny (n : Nat) : Bool := (List.range n).any (· + 1 == n)

@[leanto] def longNone (n : Nat) : Bool := (List.range n).any (· > n)

end Fixtures.MinimalCore
