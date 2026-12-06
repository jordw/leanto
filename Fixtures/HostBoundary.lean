import Leanto
import Std.Data.HashMap

/-! Functions a host calls with values it built itself rather than decoded
with a codec (docs/limitations.md, "Unchecked host values" and "Maps from
host code"; TS audit #3 and #15). Lean's results are in
tests/vectors/HostBoundary.lean; tests/ts/hostboundary.test.ts calls these
with keys that carry extra properties (a structure literal of a wider host
type) and with invalid arguments (a `number` for a `Nat`, a negative `Nat`,
`300n` for a `UInt8`, an unknown constructor tag, …). -/

namespace Fixtures.HostBoundary

open Std

structure Pt where
  x : Int
  y : Int
  deriving BEq, Hashable

inductive Shape where
  | circle (r : Nat)
  | square (s : Nat)
  deriving BEq, Hashable

inductive Color | red | green | blue
  deriving BEq, Hashable

/-- A key with a structure, an enum and a string inside. -/
structure Tagged where
  pt : Pt
  color : Color
  name : String
  deriving BEq, Hashable

structure Item where
  sku : String
  qty : Nat
  code : UInt8
  deriving BEq

structure Order where
  items : List Item
  note : Option String
  discount : Option Nat
  first : Item
  deriving BEq

@[leanto] def lookup (m : HashMap Pt Nat) (k : Pt) : Option Nat := m.get? k
@[leanto] def bump (m : HashMap Pt Nat) (k : Pt) : HashMap Pt Nat := m.insert k (m.getD k 0 + 1)
@[leanto] def size (m : HashMap Pt Nat) : Nat := m.size
@[leanto] def has (m : HashMap Pt Nat) (k : Pt) : Bool := m.contains k
@[leanto] def drop (m : HashMap Pt Nat) (k : Pt) : HashMap Pt Nat := m.erase k
@[leanto] def ptEq (a b : Pt) : Bool := a == b
/-- A structure update keeps the argument's other properties in TS (`{...p, x}`). -/
@[leanto] def shift (p : Pt) : Pt := { p with x := p.x + 1 }

/-- How many distinct keys, and the count of `k`, after inserting `ks` one by one. -/
@[leanto] def tally (ks : List Pt) (k : Pt) : Nat × Nat :=
  let m := ks.foldl (fun (m : HashMap Pt Nat) p => m.insert p (m.getD p 0 + 1)) ∅
  (m.size, m.getD k 0)

@[leanto] def bumpTagged (m : HashMap Tagged Nat) (k : Tagged) : HashMap Tagged Nat :=
  m.insert k (m.getD k 0 + 1)
@[leanto] def lookupTagged (m : HashMap Tagged Nat) (k : Tagged) : Option Nat := m.get? k
@[leanto] def sizeTagged (m : HashMap Tagged Nat) : Nat := m.size

@[leanto] def bumpPair (m : HashMap (Pt × Nat) Nat) (k : Pt × Nat) : HashMap (Pt × Nat) Nat :=
  m.insert k (m.getD k 0 + 1)
@[leanto] def sizePair (m : HashMap (Pt × Nat) Nat) : Nat := m.size

/-- Keys taken from a list the host built, through a structure update. -/
@[leanto] def tallyShifted (ks : List Pt) : Nat :=
  (ks.foldl (fun (m : HashMap Pt Nat) p => m.insert (shift p) 1) ∅).size

@[leanto] def area (s : Shape) : Nat := match s with
  | .circle r => 3 * r * r
  | .square s => s * s
/-- `area` on each element: an element with an unknown tag reaches `area`'s
`match`, which must throw rather than fall through. -/
@[leanto] def totalArea (ss : List Shape) : Nat := ss.foldl (fun n s => n + area s) 0
@[leanto] def colorCode (c : Color) : Nat := match c with
  | .red => 1
  | .green => 2
  | .blue => 3
@[leanto] def dec (a : Nat) : Nat := a - 1
@[leanto] def isZero (a : Nat) : Bool := a == 0
@[leanto] def negate (a : Int) : Int := -a
@[leanto] def u8inc (a : UInt8) : UInt8 := a + 1
@[leanto] def len (s : String) : Nat := s.length
@[leanto] def total (xs : List Nat) : Nat := xs.foldl (· + ·) 0
@[leanto] def orZero (o : Option Nat) : Nat := o.getD 0
@[leanto] def flip (b : Bool) : Bool := !b
@[leanto] def units (o : Order) : Nat :=
  o.items.foldl (fun n i => n + i.qty) o.first.qty + o.discount.getD 0
@[leanto] def codes (o : Order) : Nat :=
  o.items.foldl (fun n i => n + i.code.toNat) o.first.code.toNat
@[leanto] def firstSku (o : Order) : String := o.first.sku
@[leanto] def pairSum (p : Nat × UInt8) : Nat := p.1 + p.2.toNat

/-- `k` inserts and `k` lookups with structure keys, and with `Nat` keys
(TS audit #18: what a structure key costs; tests/ts/hostboundary.test.ts). -/
@[leanto] def ptMap (k : Nat) : Nat := Id.run do
  let mut m : HashMap Pt Nat := {}
  for i in [0:k] do m := m.insert ⟨i, i + 1⟩ i
  let mut s := 0
  for i in [0:k] do s := s + m.getD ⟨i, i + 1⟩ 0
  return s
@[leanto] def natMap (k : Nat) : Nat := Id.run do
  let mut m : HashMap Nat Nat := {}
  for i in [0:k] do m := m.insert i i
  let mut s := 0
  for i in [0:k] do s := s + m.getD i 0
  return s

end Fixtures.HostBoundary
