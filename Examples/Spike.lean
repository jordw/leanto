import Leanto

/-! Spike inputs for the M0 LCNF investigation (plan.md §8). -/

namespace Examples.Spike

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

/-- Type class argument. -/
@[leanto] def countEq {α : Type} [BEq α] (x : α) (xs : List α) : Nat :=
  xs.foldl (fun n y => if x == y then n + 1 else n) 0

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

/-- Higher-order, `Option`, `Except`. -/
@[leanto] def findPrice (items : List (String × Nat)) (sku : String) : Except String Nat :=
  match items.find? (fun p => p.1 == sku) with
  | some (_, c) => .ok c
  | none => .error s!"unknown sku {sku}"

/-- A shared continuation large enough to stay a join point. -/
@[leanto] def joinPt (b : Bool) (x y : Nat) : Nat :=
  let z := if b then x + 1 else y * 2
  z * z + z * x + y * z + x * y * z

/-- Dependent type: `Fin n`. -/
@[leanto] def finVal {n : Nat} (i : Fin n) : Nat := i.val + n

/-- Calls to small user functions: do they survive or get inlined? -/
@[leanto] def double (n : Nat) : Nat := n + n
@[leanto] def quad (n : Nat) : Nat := double (double n)

/-- `xs.map f |>.sum`, `x :: xs` construction, and a `String` literal. -/
@[leanto] def totals (items : List Nat) : Nat × List Nat :=
  let ys := items.map double
  (ys.sum, 0 :: ys)

/-- `Except` do-block with `for`/`let mut`/`throw` (M3 preview). -/
@[leanto] def checkAll (xs : List Nat) : Except String Nat := do
  let mut acc := 0
  for x in xs do
    if x == 0 then throw "zero"
    acc := acc + x
  return acc

end Examples.Spike
