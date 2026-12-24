import Leanto
/-! Whether two characters or numbers of fixed width are the same, wherever they are: in a language that keeps some of them in
objects, `==` may ask whether they are one object. -/
namespace Small.Fixtures.SameFields

structure Pixel where
  red : UInt8
  green : UInt8
  mark : Char
  place : UInt64
inductive Cell where
  | byte (b : UInt8) (w : UInt64)
  | letter (c : Char)
  | empty
/-- A field of a type's parameter. -/
structure Box (α : Type) where
  item : α
  spare : Option α

@[leanto] def gray (p : Pixel) : Bool := p.red == p.green
@[leanto] def alike (p q : Pixel) : Bool := p.red == q.red && p.mark == q.mark && p.place == q.place
@[leanto] def differ (p q : Pixel) : Bool := p.green != q.green || p.mark != q.mark
@[leanto] def cells : Cell → Cell → Bool
  | .byte b w, .byte c x => b == c && w == x
  | .letter c, .letter d => c == d
  | .empty, .empty => true
  | _, _ => false
@[leanto] def boxes (a b : Box UInt64) : Bool := a.item == b.item
@[leanto] def letters (a b : Box Char) : Bool := a.item == b.item
@[leanto] def spares (a b : Box UInt64) : Bool := match a.spare, b.spare with
  | some x, some y => x == y
  | _, _ => false
@[leanto] def pairs (p q : UInt64 × Char) : Bool := p.1 == q.1 && p.2 == q.2
@[leanto] def firsts : List UInt64 → List UInt64 → Bool
  | x :: _, y :: _ => x == y
  | _, _ => false
@[leanto] def held (b : Box UInt64) (p : Pixel) : Bool := b.item == p.place

def yes (b : Bool) : String := if b then "y" else "n"
/-- Every function, of values that are made twice: numbers that are too large to be kept in one object. -/
@[leanto] def report (n : Nat) : String :=
  let w := UInt64.ofNat (n * 1000)
  let v := UInt64.ofNat (n * 1000 + n % 2)
  let c := Char.ofNat (1000 + n)
  let d := Char.ofNat (1000 + n + n % 2)
  let p : Pixel := ⟨UInt8.ofNat n, UInt8.ofNat 200, c, w⟩
  let q : Pixel := ⟨UInt8.ofNat (n + n % 3), UInt8.ofNat n, d, v⟩
  yes (gray p) ++ yes (gray q) ++ yes (alike p q) ++ yes (alike p p) ++ yes (differ p q) ++
    yes (cells (.byte p.red w) (.byte q.red v)) ++ yes (cells (.letter c) (.letter d)) ++ yes (cells .empty (.letter c)) ++
    yes (boxes ⟨w, none⟩ ⟨v, none⟩) ++ yes (letters ⟨c, none⟩ ⟨d, none⟩) ++ yes (spares ⟨w, some w⟩ ⟨w, some v⟩) ++
    yes (pairs (w, c) (v, d)) ++ yes (firsts [w, 1] [v]) ++ yes (held ⟨v, none⟩ p)

end Small.Fixtures.SameFields
