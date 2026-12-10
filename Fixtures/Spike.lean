import Leanto

/-! Spike inputs for the M0 LCNF investigation (docs/archive/findings-2026-11-27_2026-12-06.md). -/

namespace Fixtures.Spike

@[leanto] def firstOr {α : Type} (xs : List α) (d : α) : α :=
  match xs with
  | [] => d
  | x :: _ => x

@[leanto] structure Pair (α : Type) where
  fst : α
  snd : α

@[leanto] def swap {α : Type} (p : Pair α) : Pair α := { fst := p.snd, snd := p.fst }

/-- Uses `@[extern]`/`implemented_by` stdlib ops. -/
@[leanto] def stdOps (s : String) (n : Nat) (xs : List Nat) (a : Array Nat) : Nat × Array Nat :=
  (s.length + (n - 3) + xs.length, a.push n)

@[leanto] inductive Shape
  | circle (r : Nat)
  | rect (w h : Nat)
  | empty

@[leanto] def area : Shape → Nat
  | .circle r => 3 * r * r
  | .rect w h => w * h
  | .empty => 0

@[leanto] def pairFst (p : Pair Nat) : Nat := p.fst + 1

/-- Self tail recursion (structural). -/
@[leanto] def sumAcc : List Nat → Nat → Nat
  | [], acc => acc
  | x :: xs, acc => sumAcc xs (acc + x)

/-- A `match` with a shared continuation, to see join points. -/
@[leanto] def classify (n : Nat) (s : String) : String :=
  let k := if n > 10 then "big" else "small"
  k ++ s

/-- A structure with a proof field (erased). -/
@[leanto] structure PosNat where
  val : Nat
  pos : val > 0

@[leanto] def PosNat.one : PosNat := ⟨1, by decide⟩

@[leanto] def PosNat.pred (p : PosNat) : Nat := p.val - 1

/-- A `Prop` argument and a dependent use. -/
@[leanto] def safeHead {α : Type} (xs : List α) (h : xs ≠ []) : α :=
  match xs, h with
  | x :: _, _ => x

/-- A shared continuation large enough to stay a join point. -/
@[leanto] def joinPt (b : Bool) (x y : Nat) : Nat :=
  let z := if b then x + 1 else y * 2
  z * z + z * x + y * z + x * y * z

/-- Calls to small user functions: do they survive or get inlined? -/
@[leanto] def double (n : Nat) : Nat := n + n
@[leanto] def quad (n : Nat) : Nat := double (double n)

/-- Recursion over a list that also returns a tail: a cursor loop that
materialises the tail only where it escapes. -/
@[leanto] def dropSmall : List Nat → List Nat
  | [] => []
  | x :: xs => if x < 10 then dropSmall xs else x :: xs

/-- A lambda captures a parameter that a loop would rebind (`k`), so this
stays recursive. -/
@[leanto] def adders : List Nat → Nat → List (Nat → Nat) → List (Nat → Nat)
  | [], _, acc => acc
  | x :: xs, k, acc => adders xs (k + 1) ((fun y => y + x + k) :: acc)

/-- Matches two elements deep and passes the tail of the tail back. -/
@[leanto] def pairProducts : List Nat → Nat → Nat
  | x :: y :: rest, acc => pairProducts rest (acc + x * y)
  | _, acc => acc

/-- Matches the tail to find the last element. -/
@[leanto] def lastOr (d : Nat) : List Nat → Nat
  | [] => d
  | [x] => x
  | _ :: xs => lastOr d xs

end Fixtures.Spike
