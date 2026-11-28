import Leanto

/-!
# Regressions found by the VERINA corpus (corpus/REPORT.md)

The minimal shape of each correctness bug the corpus measurement found, so
every backend's snapshots and test suite cover it:

1. `Decidable` values (`≠`, `¬`, `decide` of a negation): `Decidable.isTrue`/
   `isFalse` and `instDecidableNot` were translated as a structure where the
   IR types them as `Bool` (verina_basic_45, verina_advanced_23).
2. `=` on lists (`instDecidableEqList`): the `cons`/`cons` case lowered to
   `unreachable` (verina_basic_21).
3. Names that collide after a backend's renaming (Ruby/Python snake_case):
   `CountBelow` vs `countBelow` (verina_basic_57), parameter `N` vs a local
   `n` (verina_basic_65).
4. Ruby `Data.define` inside `module Init` resolving to the generated
   `Init::Data` module (verina_basic_37): covered by the Ruby snapshot and test.
5. `xs[i]!` on an array of arrays: the `Inhabited` default had no element
   type in Java and Go (verina_basic_77).
-/

namespace Examples.Regress

/-! ### 1. `Decidable` -/

@[leanto] def isOdd (n : Int) : Bool := n % 2 ≠ 0

@[leanto] def notBelow (a b : Nat) : Bool := ¬ (a < b)

@[leanto] def differ (a b : String) : Bool := decide (a ≠ b)

/-- `≠` as an `if` condition, in a loop (verina_advanced_23). -/
@[leanto] def isPow2 (n : Int) : Bool :=
  if n ≤ 0 then false
  else
    let rec aux (m : Int) (fuel : Nat) : Bool :=
      if fuel = 0 then false
      else if m = 1 then true
      else if m % 2 ≠ 0 then false
      else aux (m / 2) (fuel - 1)
    aux n n.natAbs

/-- `findIdx?` with a `≠` predicate (verina_basic_45). -/
@[leanto] def firstOdd (xs : List Int) : Option Nat := xs.findIdx? isOdd

/-! ### 2. `=` on lists -/

structure Pt where
  x : Nat
  y : Int
  deriving DecidableEq

@[leanto] def sameList (a b : List Int) : Bool := a = b

@[leanto] def samePts (a b : List Pt) : Bool := a = b

@[leanto] def sameNested (a b : List (List Nat)) : Bool := a = b

/-- verina_basic_21. -/
@[leanto] def isSublist (sub main : List Int) : Bool :=
  let n := sub.length
  let rec check (i : Nat) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => false
    | fuel + 1 =>
      if i + n > main.length then false
      else if sub = (main.drop i).take n then true
      else check (i + 1) fuel
  check 0 (main.length + 1)

/-! ### 3. Names that collide after renaming -/

def countBelow (xs : Array Int) (t : Int) : Nat :=
  xs.foldl (fun acc x => if x < t then acc + 1 else acc) 0

@[leanto] def CountBelow (xs : Array Int) (t : Int) : Nat := countBelow xs t + 0

/-- The parameter `N` and the local `n` (verina_basic_65). -/
@[leanto] def SquareRoot (N : Nat) : Nat :=
  let rec loop : Nat → Nat → Nat
    | 0, r => r
    | n + 1, r => if (r + 1) * (r + 1) ≤ N then loop n (r + 1) else r
  loop (N + 1) 0

/-- Two parameters that differ only in case. -/
@[leanto] def caseParams (aB : Nat) (a_b : Nat) : Nat := aB * 10 + a_b

/-! ### 5. `xs[i]!` on an array of arrays -/

@[leanto] def setCell (a : Array (Array Nat)) (i j v : Nat) : Array (Array Nat) :=
  a.set! i (a[i]!.set! j v)

@[leanto] def cell (a : Array (Array Nat)) (i j : Nat) : Nat := a[i]![j]!

@[leanto] def row (a : List (List Int)) (i : Nat) : List Int := a[i]!

end Examples.Regress
