/-!
# Text helpers for the examples

On lists of characters, with plain recursion: the UTF-8 bytes of a text, and
cutting it at a separator.
-/

namespace Examples.Text

/-- FNV-1a: one more byte, a number below 256. -/
def fnvByte (h : UInt32) (b : Nat) : UInt32 := (h ^^^ UInt32.ofNat b) * 16777619

/-- FNV-1a: the UTF-8 bytes of one more character. -/
def fnvChar (h : UInt32) (c : Char) : UInt32 :=
  let n := c.toNat
  if n < 0x80 then fnvByte h n
  else if n < 0x800 then fnvByte (fnvByte h (0xc0 + n / 0x40)) (0x80 + n % 0x40)
  else if n < 0x10000 then fnvByte (fnvByte (fnvByte h (0xe0 + n / 0x1000)) (0x80 + n / 0x40 % 0x40)) (0x80 + n % 0x40)
  else fnvByte (fnvByte (fnvByte (fnvByte h (0xf0 + n / 0x40000)) (0x80 + n / 0x1000 % 0x40)) (0x80 + n / 0x40 % 0x40)) (0x80 + n % 0x40)

/-- 32-bit FNV-1a over the UTF-8 bytes of a string (offset basis 2166136261, prime 16777619). -/
def fnv1a (s : String) : UInt32 := s.toList.foldl fnvChar 2166136261

/-- `splitChar`, inside a part: `part` is what it has so far, last character first. -/
def splitCharGo (sep : Char) (part : List Char) : List Char → List (List Char)
  | [] => [part.reverse]
  | c :: cs => if c = sep then part.reverse :: splitCharGo sep [] cs else splitCharGo sep (c :: part) cs

/-- The parts of `cs` between the characters `sep`: one more part than there are `sep`s. -/
def splitChar (sep : Char) (cs : List Char) : List (List Char) := splitCharGo sep [] cs

/-- `splitPair`, inside a part: `part` is what it has so far, last character first. -/
def splitPairGo (sep : Char) (part : List Char) : List Char → List (List Char)
  | [] => [part.reverse]
  | [c] => [(c :: part).reverse]
  | c :: d :: cs =>
    if c = sep ∧ d = sep then part.reverse :: splitPairGo sep [] cs
    else splitPairGo sep (c :: part) (d :: cs)

/-- The parts of `cs` between the pairs of characters `sep` `sep`, read from the left. -/
def splitPair (sep : Char) (cs : List Char) : List (List Char) := splitPairGo sep [] cs

/-- `f` of every element, if it has a value for each. -/
def mapAll {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | x :: xs =>
    match f x with
    | none => none
    | some y =>
      match mapAll f xs with
      | none => none
      | some ys => some (y :: ys)

end Examples.Text
