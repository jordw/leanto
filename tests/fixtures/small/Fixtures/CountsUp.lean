import Leanto
/-! Functions that recurse on something other than a part or the size of an argument: by what `termination_by` says, or what Lean finds. -/
namespace Small.Fixtures.CountsUp

@[leanto] def sumTo (n i acc : Nat) : Nat := if i < n then sumTo n (i + 1) (acc + i) else acc
@[leanto] def sumFrom (xs : Array Nat) (i acc : Nat) : Nat := if h : i < xs.size then sumFrom xs (i + 1) (acc + xs[i]) else acc
@[leanto] def toTen (i : Nat) : Nat := if i < 10 then toTen (i + 1) else i
@[leanto] def listFrom (n i : Nat) : List Nat := if i < n then i :: listFrom n (i + 1) else []
@[leanto] def doubled (xs : Array Nat) (i : Nat) : List Nat := if h : i < xs.size then xs[i] * 2 :: doubled xs (i + 1) else []
/-- Both ends move. -/
@[leanto] def palindrome (xs : Array Nat) (lo hi : Nat) : Bool :=
  if h : lo < hi ∧ hi < xs.size then xs[lo] == xs[hi] && palindrome xs (lo + 1) (hi - 1) else true
termination_by hi - lo
/-- The size is of two arguments, with a factor. -/
@[leanto] def merge (a b : Nat) (turn : Bool) : Nat := match turn, a, b with
  | true, a + 1, b => merge a (b + 1) false + 1
  | false, a, b + 1 => merge a b true + 1
  | true, 0, b => b
  | false, a, 0 => a
termination_by 2 * a + b
/-- Not a tail call, and up to a bound. -/
@[leanto] def digitsUp (limit k : Nat) : Nat := if 0 < k ∧ k < limit then digitsUp limit (k * 3) + 1 else 0
termination_by limit - k

/-- What all of them give, for the test. -/
@[leanto] def report (n : Nat) : String :=
  let xs := (listFrom n 0).toArray
  String.intercalate " " [toString (sumTo n 0 0), toString (sumFrom xs 0 1), toString (toTen n), ",".intercalate ((listFrom n 3).map toString),
    ",".intercalate ((doubled xs 1).map toString), toString (palindrome xs 0 (n - 1)), toString (palindrome #[1, 2, 3, 2, 1] 0 4),
    toString (merge n 3 true), toString (digitsUp (n * n) 1)]

end Small.Fixtures.CountsUp
