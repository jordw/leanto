import Leanto

/-! Non-tail recursion as people write it, run on inputs far deeper than a
host's call stack (Python stops near 1,000 frames, JavaScript near 10,000).
leanto emits them as recursion (docs/limitations.md, "Recursion depth");
Fixtures.Cases runs them at depth 1,000 and 20,000 (tests/vectors/Cases.lean),
where a host may raise leanto's "recursion too deep" error instead. -/

namespace Fixtures.Deep

/-- The call inside an expression: `x + sum xs`. -/
@[leanto] def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

/-- Building a list on the way back: `f x :: map xs`. -/
@[leanto] def doubleAll : List Nat → List Nat
  | [] => []
  | x :: xs => 2 * x :: doubleAll xs

/-- A `let` and a branch after the call. -/
@[leanto] def maxList : List Nat → Nat
  | [] => 0
  | x :: xs =>
    let m := maxList xs
    if x > m then x else m

/-- Two call sites, one per branch. -/
@[leanto] def alternate : List Nat → Bool → Nat
  | [], _ => 0
  | x :: xs, true => x + alternate xs false
  | x :: xs, false => 2 * x + alternate xs true

/-- A filter: a tail call in one branch, a non-tail call in the other. -/
@[leanto] def evens : List Nat → List Nat
  | [] => []
  | x :: xs => if x % 2 == 0 then x :: evens xs else evens xs

/-- Digit-list addition (least significant digit first), with a base case
inside an `if`: `[]` or `[carry]` (a shape the corpus caught the pass
getting wrong). -/
@[leanto] def addDigits : List Nat → List Nat → Nat → List Nat
  | [], [], carry => if carry = 0 then [] else [carry]
  | x :: xs, [], carry => (x + carry) % 10 :: addDigits xs [] ((x + carry) / 10)
  | [], y :: ys, carry => (y + carry) % 10 :: addDigits [] ys ((y + carry) / 10)
  | x :: xs, y :: ys, carry => (x + y + carry) % 10 :: addDigits xs ys ((x + y + carry) / 10)

/-- Recursion on a number. -/
@[leanto] def triangle : Nat → Nat
  | 0 => 0
  | n + 1 => (n + 1) + triangle n

/-- Insertion sort: both `insert` and `isort` recurse. -/
@[leanto] def insert (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insert x ys

@[leanto] def isort : List Nat → List Nat
  | [] => []
  | x :: xs => insert x (isort xs)

/-- Strings, and a second base case. -/
@[leanto, leanto_cost_lint "deliberate deep-recursion join case over test strings"] def joinWith (sep : String) : List String → String
  | [] => ""
  | [x] => x
  | x :: xs => x ++ sep ++ joinWith sep xs

/-- A list's length, sum and ends, for comparing results. -/
@[leanto] def describe (xs : List Nat) : String :=
  s!"len={xs.length} sum={xs.foldl (· + ·) 0} first={xs.headD 0} last={xs.getLastD 0}"

end Fixtures.Deep
