import Leanto
/-! Foldr-shaped recursion in user code: these rewrite to `List.foldr`
(stack-safe) instead of being refused. The Ops copies run at 100,000
elements against Lean's answers in every language; these cover the
user namespace in the fixtures lane. -/
namespace Small.Fixtures.Foldr

@[leanto] def sumR : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumR xs

@[leanto] def dblR : List Nat → List Nat
  | [] => []
  | x :: xs => (2 * x) :: dblR xs

@[leanto] def filterBigR : List Nat → List Nat
  | [] => []
  | x :: xs => if 50000 < x then x :: filterBigR xs else filterBigR xs

/-- Foldr shape with a pass-through parameter. -/
@[leanto] def idsR (suffix : String) : List (Nat × String) → List String
  | [] => []
  | p :: ps => (p.2 ++ suffix) :: idsR suffix ps

@[leanto] def bigSumR : Nat := sumR (List.range 100000)

@[leanto] def bigDblR : List Nat := dblR (List.range 100000)

@[leanto] def bigFilterR : List Nat := filterBigR (List.range 100000)

@[leanto] def bigIdsR : List String :=
  idsR "!" ((List.range 100000).map (fun i => (i, Nat.repr i)))


end Small.Fixtures.Foldr
