import Leanto

/-! Refined types in JSON codecs (audit finding H5): `Fin n`, `Vector α n`,
subtypes and proof fields are erased from the generated types, so the
decoders check them (docs/limitations.md, "JSON codecs"). Valid values keep
the JSON shape of the erased type; tests/vectors/Refined.lean has the JSON
each language must accept and reject. -/

namespace Fixtures.Refined

/-- A cursor into three cells: `t.cells[t.cursor]` is in bounds for every `Table`. -/
@[leanto] structure Table where
  cells : Vector Nat 3
  cursor : Fin 3

@[leanto] def atCursor (t : Table) : Nat := t.cells[t.cursor]

@[leanto] def Table.mk3 (a b c : Nat) (i : Fin 3) : Table := ⟨#v[a, b, c], i⟩

/-- A proof field: `posFact` is `true` for every `Pos`. -/
@[leanto] structure Pos where
  n : Nat
  pos : n > 0

@[leanto] def posFact (p : Pos) : Bool := p.n > 0

@[leanto] def Pos.ofNat (n : Nat) : Pos := ⟨n + 1, by omega⟩

/-- Refinements inside other types. -/
@[leanto] structure Grid where
  picks : List (Fin 4)
  pair : Option (Vector (Fin 2) 2)
  rows : Array (Vector Nat 2)
  tagged : Fin 3 × String

@[leanto] def Grid.sample (k : Nat) : Grid :=
  { picks := (List.range k).map (Fin.ofNat 4), pair := if k % 2 == 0 then some #v[0, 1] else none,
    rows := (Array.range k).map fun i => #v[i, i * i], tagged := (Fin.ofNat 3 k, s!"k{k}") }

/-- A proof field over two fields. -/
@[leanto] structure Range where
  lo : Nat
  hi : Nat
  ok : lo ≤ hi

@[leanto] def Range.width (r : Range) : Nat := r.hi - r.lo

@[leanto] def Range.of (a b : Nat) : Range := if h : a ≤ b then ⟨a, b, h⟩ else ⟨b, a, by omega⟩

/-- A bound that depends on another field. -/
@[leanto] structure Cursor where
  len : Nat
  pos : Fin len

@[leanto] def Cursor.at (xs : List Nat) (c : Cursor) : Nat := xs.getD c.pos 0

@[leanto] def Cursor.last (n : Nat) : Cursor := ⟨n + 1, Fin.last n⟩

/-- A subtype field. -/
@[leanto] structure Evens where
  e : { n : Nat // n % 2 = 0 }

@[leanto] def Evens.of (n : Nat) : Evens := ⟨⟨2 * n, by omega⟩⟩

/-- Proof fields in the constructors of an inductive. -/
@[leanto] inductive Shape where
  | circle (r : Nat) (pos : r > 0)
  | rect (w h : Nat) (wide : w > h)
  | dot

@[leanto] def Shape.area : Shape → Nat
  | .circle r _ => 3 * r * r
  | .rect w h _ => w * h
  | .dot => 0

@[leanto] def Shape.samples : List Shape := [.circle 2 (by decide), .rect 3 2 (by decide), .dot]

/-- A refined type argument of a generic structure. -/
@[leanto] structure Box (α : Type) where
  v : α

@[leanto] structure Boxes where
  b : Box (Fin 5)
  bs : List (Box (Vector String 1))

@[leanto] def Boxes.sample : Boxes := ⟨⟨4⟩, [⟨#v["a"]⟩, ⟨#v["b"]⟩]⟩

end Fixtures.Refined
