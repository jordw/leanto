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

/-- `splitChar`, in a part: `part` is what it has so far and `parts` the parts before it, the last one first. -/
def splitCharGo (sep : Char) (parts : List (List Char)) (part : List Char) : List Char → List (List Char)
  | [] => (part.reverse :: parts).reverse
  | c :: cs => if c = sep then splitCharGo sep (part.reverse :: parts) [] cs else splitCharGo sep parts (c :: part) cs

/-- The parts of `cs` between the characters `sep`: one more part than there are `sep`s. -/
def splitChar (sep : Char) (cs : List Char) : List (List Char) := splitCharGo sep [] [] cs

/-- `splitPair`, in a part, as `splitCharGo`; `half`: its last character is a `sep` that may be the first of a pair. -/
def splitPairGo (sep : Char) (parts : List (List Char)) (part : List Char) (half : Bool) : List Char → List (List Char)
  | [] => (part.reverse :: parts).reverse
  | c :: cs =>
    if c = sep then
      if half then splitPairGo sep (part.tail.reverse :: parts) [] false cs
      else splitPairGo sep parts (c :: part) true cs
    else splitPairGo sep parts (c :: part) false cs

/-- The parts of `cs` between the pairs of characters `sep` `sep`, read from the left. -/
def splitPair (sep : Char) (cs : List Char) : List (List Char) := splitPairGo sep [] [] false cs

/-- `mapAll`, with the values so far in `acc`, the last one first. -/
def mapAllGo {α β : Type} (f : α → Option β) (acc : List β) : List α → Option (List β)
  | [] => some acc.reverse
  | x :: xs =>
    match f x with
    | none => none
    | some y => mapAllGo f (y :: acc) xs

/-- `f` of every element, if it has a value for each. -/
def mapAll {α β : Type} (f : α → Option β) (xs : List α) : Option (List β) := mapAllGo f [] xs

end Examples.Text
