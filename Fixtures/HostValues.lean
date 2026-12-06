import Leanto
import Std.Data.HashMap

/-!
# Host values

Values host code builds and passes in (docs/guide.md, "Values host code
makes"). Python checks them where they enter, nested values included, and
copies a host map it keeps (tests/py/host_values_test.py); Lean's answers
for valid inputs are in tests/vectors/HostValues.lean. Also recursion
through a lambda and through `List.map` over a nested inductive, which
Python runs without the C stack (tests/py/recursion_test.py), and a field
named like a Python builtin (`str`).
-/

namespace Fixtures.HostValues

open Std

@[leanto] structure Item where
  name : String
  qty : Nat
  deriving Repr, BEq

@[leanto] inductive Color where
  | red | green
  deriving Repr, BEq

@[leanto] structure Order where
  items : List Item
  counts : List Nat
  extra : Option (List Nat)
  color : Color
  stock : HashMap String Nat
  /-- maps inside pairs inside a list -/
  shelves : List (String × HashMap String Nat)

@[leanto] structure Box (α : Type) where
  val : α

@[leanto] def half (n : Nat) : Nat := n / 2

@[leanto] def total (xs : List Nat) : Nat := xs.foldl (· + ·) 0

@[leanto] def itemQty (i : Item) : Nat := i.qty

@[leanto] def optTotal (o : Option (List Nat)) : Nat := (o.getD []).foldl (· + ·) 0

@[leanto] def colorCode (c : Color) : Nat := match c with
  | .red => 1
  | .green => 2

@[leanto] def shout (s : String) : String := s ++ "!"

@[leanto] def boxBump (b : Box Nat) : Nat := b.val + 1

@[leanto] def orderSize (o : Order) : Nat :=
  o.items.length + total o.counts + o.stock.size + o.shelves.length

/-- A map inside a pair: the result holds it. -/
@[leanto] def keepPair (p : Nat × HashMap String Nat) : Nat × HashMap String Nat := p

@[leanto] def pairGet (p : Nat × HashMap String Nat) (k : String) : Nat := p.2.getD k 0

/-- A map under a type parameter: the result holds it. -/
@[leanto] def keepBox (b : Box (HashMap String Nat)) : Box (HashMap String Nat) := b

@[leanto] def boxGet (b : Box (HashMap String Nat)) (k : String) : Nat := b.val.getD k 0

@[leanto] def shelfGet (o : Order) (i : Nat) (k : String) : Nat :=
  match o.shelves[i]? with
  | some (_, m) => m.getD k 0
  | none => 0

@[leanto] def sample : Order :=
  { items := [{ name := "pen", qty := 2 }], counts := [1, 2], extra := none, color := .green,
    stock := (({} : HashMap String Nat).insert "pen" 5), shelves := [("top", ({} : HashMap String Nat).insert "pen" 3)] }

/-- Recursion inside a lambda (audit/py F2). -/
@[leanto] def depthVia : Nat → Nat
  | 0 => 0
  | k + 1 => ([k].attach.map fun ⟨j, _⟩ => depthVia j).sum + 1
decreasing_by simp_all

/-- Recursion through `List.map` over a nested inductive (a rose tree). -/
@[leanto] inductive Rose where
  | mk (v : Nat) (kids : List Rose)

@[leanto] def Rose.total : Rose → Nat
  | .mk v kids => v + (kids.attach.map fun ⟨k, _⟩ => k.total).sum

@[leanto] def Rose.depth : Rose → Nat
  | .mk _ kids => (kids.attach.foldl (fun acc ⟨k, _⟩ => max acc k.depth) 0) + 1

@[leanto] def spine (n : Nat) : Rose := Id.run do
  let mut r := Rose.mk 0 []
  for i in [0:n] do
    r := .mk (i + 1) [r]
  return r

/-- A field named like a Python builtin that annotations use. -/
@[leanto] structure Named where
  str : String
  int : Nat

@[leanto] def namedLen (n : Named) : Nat := n.str.length + n.int

end Fixtures.HostValues
