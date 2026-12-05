import Leanto

/-! What host code can do to generated values. -/
namespace Probe.Host

/-- `List.take`. -/
@[leanto] def firstThree (xs : List Nat) : List Nat := xs.take 3

/-- A value whose invariant (sorted) a smart constructor checks. -/
@[leanto] structure Sorted where
  xs : List Nat

@[leanto] def sortedOk (xs : List Nat) : Bool := xs.zip xs.tail |>.all fun (a, b) => a ≤ b

@[leanto] def mkSorted (xs : List Nat) : Option Sorted := if sortedOk xs then some ⟨xs⟩ else none

/-- The minimum of a `Sorted`: its head. -/
@[leanto] def sMin (s : Sorted) : Nat := s.xs.headD 0

/-- An array built by `push` in a loop (owned, updated in place). -/
@[leanto] def build (n : Nat) : Array Nat := Id.run do
  let mut a := #[]
  for i in [0:n] do
    a := a.push i
  return a

/-- A list built by cons in a loop. -/
@[leanto] def buildRev (n : Nat) : List Nat := Id.run do
  let mut a := []
  for i in [0:n] do
    a := i :: a
  return a

/-- Facts Lean proves for every `Nat`/`UInt8`/`Char` that the generated API lets host code violate. -/
@[leanto] def natFact (n : Nat) : Bool := n - 1 ≤ n
@[leanto] def u8Fact (x : UInt8) : Bool := x.toNat < 256
@[leanto] def charFact (c : Char) : Bool := c.toNat < 0xD800 || c.toNat > 0xDFFF

@[leanto] structure Fin3 where
  i : Fin 3

@[leanto] def finFact (f : Fin3) : Bool := f.i.val < 3

/-- A sum by index over an array. -/
@[leanto] def sumIdx (xs : Array Nat) : Nat := Id.run do
  let mut s := 0
  for h : i in [0:xs.size] do
    s := s + xs[i]
  return s

/-- A sum by `match` on a list (a loop over its tail). -/
@[leanto] def sumRec : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumRec xs

/-- A table whose index type and size are part of its type. -/
@[leanto] structure Table where
  cells : Vector Nat 3
  cursor : Fin 3

/-- Reading at the cursor: no bounds check is needed (Lean proves it in bounds). -/
@[leanto] def atCursor (t : Table) : Nat := t.cells[t.cursor]

/-- A positive number: a proof field. -/
@[leanto] structure Pos where
  n : Nat
  pos : n > 0

@[leanto] def posFact (p : Pos) : Bool := p.n > 0

#eval atCursor ⟨#v[10, 20, 30], 2⟩
#eval firstThree [1, 2, 3, 4]
#eval (mkSorted [1, 2, 3]).map sMin
#eval build 3
#eval buildRev 3
#eval natFact 5
#eval sumIdx #[1, 2, 3]

end Probe.Host
