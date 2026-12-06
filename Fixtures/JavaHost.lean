import Leanto

/-! Values host code passes in (audit/java H4, H2, S2): Lean's types promise
more than Java's (a `Nat` is never negative, a `UInt8` is below 256, a
`Char` is not a surrogate, a `String` is valid UTF-8, a `Fin 3` is below 3,
nothing is null), so the generated Java checks what host code passes, at any
depth (tests/java/HostChecksTest.java). Every function here is true, or
total, for every Lean value; tests/vectors/JavaHost.lean has Lean's results. -/

namespace Fixtures.JavaHost

/-- True for every `Nat` (`n - 1` truncates at 0). -/
@[leanto] def natFact (n : Nat) : Bool := n - 1 ≤ n

/-- True for every `UInt8` (below 256: `toUInt8` keeps it). -/
@[leanto] def u8Fact (x : UInt8) : Bool := x.toNat.toUInt8 == x

/-- True for every `UInt16`. -/
@[leanto] def u16Fact (x : UInt16) : Bool := x.toNat.toUInt16 == x

/-- True for every `Char`: a scalar value (`Char.ofNat` of a surrogate is `'\0'`). -/
@[leanto] def charFact (c : Char) : Bool := Char.ofNat c.toNat == c

/-- The length of a string, in code points. -/
@[leanto] def strLen (s : String) : Nat := s.length

/-- Nested values: the `Nat`s and `UInt8`s inside lists, options and pairs. -/
@[leanto] def nestedSum (xs : List (Option (Nat × UInt8))) : Nat :=
  xs.foldl (fun acc o => match o with
    | some (n, b) => acc + n + b.toNat
    | none => acc) 0

/-- Values of a map. -/
@[leanto] def mapSum (m : Std.HashMap String Nat) : Nat := m.getD "a" 0 + m.getD "b" 0

/-- A structure with a refined field and nested scalars. -/
@[leanto] structure Reading where
  slot : Fin 3
  sensor : String
  values : List UInt16
  mark : Option Char

/-- True for every `Reading`. -/
@[leanto] def readingFact (r : Reading) : Bool := r.slot.val < 3 && r.values.all fun x => x.toNat.toUInt16 == x

/-- A generic structure: the generated code cannot know `α`. -/
@[leanto] structure Box (α : Type) where
  val : α

@[leanto] def boxNats (xs : List Nat) : Box (List Nat) := ⟨xs⟩

/-- Generic: whatever host code passes is kept in the result. -/
@[leanto] def keepBox {α : Type} (b : Box α) : Box α := b

/-- Generic pair: the first component, kept. -/
@[leanto] def firstOf {α β : Type} (p : α × β) : α := p.1

@[leanto] def boxSum (b : Box (List Nat)) : Nat := b.val.foldl (· + ·) 0

/-- A curried result (audit/java S2): `adder k` is a function. -/
@[leanto] def adder (k : Nat) : Nat → Nat := fun x => x + k

/-- The same, in two curried steps. -/
@[leanto] def adder2 (k : Nat) : Nat → UInt8 → Nat := fun x y => x + y.toNat + k

/-- By pattern matching: an ordinary function of its argument. -/
@[leanto] def halve : Nat → Nat
  | 0 => 0
  | n + 1 => (n + 1) / 2

/-- Uses `adder` internally, at full application. -/
@[leanto] def addAll (k : Nat) (xs : List Nat) : List Nat := xs.map (adder k)

/-- Collatz steps of `x`, at most `fuel` (audit/java P1: `Nat` arithmetic in a loop). -/
def collatzSteps (fuel x acc : Nat) : Nat :=
  match fuel with
  | 0 => acc
  | f + 1 => if x ≤ 1 then acc else collatzSteps f (if x % 2 == 0 then x / 2 else 3 * x + 1) (acc + 1)

/-- Collatz steps summed over `1..n`. -/
@[leanto] def collatz (n : Nat) : Nat := Id.run do
  let mut total := 0
  for i in [1:n+1] do
    total := total + collatzSteps 1000 i 0
  return total

end Fixtures.JavaHost
