/-!
# Lean definitions for library functions leanto cannot translate as written

Some library functions are implemented natively in Lean (`@[extern]`) and
specified by a body leanto cannot translate (`String.compare` compares UTF-8
byte arrays); others go through types leanto does not support (`String.toNat?`
works on `String.Slice`, whose positions depend on the string). Lower
redirects a call of one of them to the definition here, which has the same
meaning and is translated like any library code. tests/vectors/Semantics.lean
checks each against the original.
-/

namespace Leanto.Impl

/-- `String.compare`: lexicographic order by code point (which is the order
of the UTF-8 bytes that Lean compares). -/
def stringCompare (a b : String) : Ordering :=
  if a < b then .lt else if a = b then .eq else .gt

/-- `String.isNat`: at least one digit; `_` only between digits. -/
def stringIsNat (s : String) : Bool := go s.toList false
where
  go : List Char → Bool → Bool
    | [], lastWasDigit => lastWasDigit
    | c :: cs, lastWasDigit =>
      if c = '_' then (if lastWasDigit then go cs false else false)
      else if c.isDigit then go cs true
      else false

/-- `String.toNat?`: decimal digits, `_` separators ignored. -/
def stringToNat? (s : String) : Option Nat :=
  if stringIsNat s then
    some (s.toList.foldl (fun n c => if c = '_' then n else n * 10 + (c.toNat - '0'.toNat)) 0)
  else none

/-- `String.isInt`: a natural number, optionally after one `-`. -/
def stringIsInt (s : String) : Bool :=
  match s.toList with
  | '-' :: rest => stringIsNat (String.ofList rest)
  | _ => stringIsNat s

/-- `String.toInt?`. -/
def stringToInt? (s : String) : Option Int :=
  match s.toList with
  | '-' :: rest => (stringToNat? (String.ofList rest)).map fun n => -(n : Int)
  | _ => (stringToNat? s).map Int.ofNat

/-- `String.startsWith`. -/
def stringStartsWith (s pre : String) : Bool := pre.toList.isPrefixOf s.toList

/-- `String.endsWith`. -/
def stringEndsWith (s suf : String) : Bool := suf.toList.reverse.isPrefixOf s.toList.reverse

/-- `String.startsWith` with a `Char` pattern. -/
def stringStartsWithChar (s : String) (c : Char) : Bool := s.toList.head? == some c

/-- `String.endsWith` with a `Char` pattern. -/
def stringEndsWithChar (s : String) (c : Char) : Bool := s.toList.getLast? == some c

/-! ### Slicing and patterns

Lean's `String.take`, `dropWhile`, `dropPrefix?`, `trimAscii`, `contains`,
`replace` and the rest work on `String.Slice` (byte positions into a
string) and on patterns: a `Char`, a `Char → Bool` predicate or a `String`.
leanto represents a slice by its contents, so each is defined here over the
list of code points, one per pattern kind (`…P` a predicate, `…S` a
string; a `Char` pattern is the predicate `(· == c)`). `contains` and
`replace` with a string pattern are runtime primitives instead (the host's
substring search). An empty string pattern matches without consuming
anything: the repeating functions stop at once (`"abc".dropWhile "" =
"abc"`). -/

/-- `String.take`: the first `n` code points. -/
def stringTake (s : String) (n : Nat) : String := String.ofList (s.toList.take n)

/-- `String.drop`. -/
def stringDrop (s : String) (n : Nat) : String := String.ofList (s.toList.drop n)

/-- `String.takeEnd`: the last `n` code points. -/
def stringTakeEnd (s : String) (n : Nat) : String :=
  let l := s.toList
  String.ofList (l.drop (l.length - n))

/-- `String.dropEnd`. -/
def stringDropEnd (s : String) (n : Nat) : String :=
  let l := s.toList
  String.ofList (l.take (l.length - n))

/-- `String.takeWhile` with a predicate. -/
def stringTakeWhileP (s : String) (p : Char → Bool) : String := String.ofList (s.toList.takeWhile p)

/-- `String.dropWhile` with a predicate. -/
def stringDropWhileP (s : String) (p : Char → Bool) : String := String.ofList (s.toList.dropWhile p)

/-- `String.takeEndWhile` with a predicate. -/
def stringTakeEndWhileP (s : String) (p : Char → Bool) : String :=
  String.ofList (s.toList.reverse.takeWhile p).reverse

/-- `String.dropEndWhile` with a predicate. -/
def stringDropEndWhileP (s : String) (p : Char → Bool) : String :=
  String.ofList (s.toList.reverse.dropWhile p).reverse

/-- `String.dropPrefix?` with a predicate: the first code point, if it
satisfies `p`. -/
def stringDropPrefix?P (s : String) (p : Char → Bool) : Option String :=
  match s.toList with
  | c :: cs => if p c then some (String.ofList cs) else none
  | [] => none

/-- `String.dropSuffix?` with a predicate. -/
def stringDropSuffix?P (s : String) (p : Char → Bool) : Option String :=
  match s.toList.reverse with
  | c :: cs => if p c then some (String.ofList cs.reverse) else none
  | [] => none

/-- `String.startsWith` with a predicate. -/
def stringStartsWithP (s : String) (p : Char → Bool) : Bool := (stringDropPrefix?P s p).isSome

/-- `String.endsWith` with a predicate. -/
def stringEndsWithP (s : String) (p : Char → Bool) : Bool := (stringDropSuffix?P s p).isSome

/-- `String.contains`/`any` with a predicate. -/
def stringContainsP (s : String) (p : Char → Bool) : Bool := s.toList.any p

/-- `String.all` with a predicate. -/
def stringAllP (s : String) (p : Char → Bool) : Bool := s.toList.all p

/-- `String.replace` with a predicate: each code point satisfying `p`
becomes `r`. -/
def stringReplaceP (s : String) (p : Char → Bool) (r : String) : String :=
  s.toList.foldl (fun acc c => if p c then acc ++ r else acc.push c) ""

/-- `l` without as many leading copies of `pl` as it has (`pl` not empty;
`fuel` at least the number of copies). -/
def dropCopies (pl : List Char) : Nat → List Char → List Char
  | 0, l => l
  | fuel + 1, l => if pl.isPrefixOf l then dropCopies pl fuel (l.drop pl.length) else l

/-- `l` without its leading copies of `pl`; an empty `pl` drops nothing. -/
def dropRepeats (l pl : List Char) : List Char :=
  if pl.isEmpty then l else dropCopies pl l.length l

/-- `String.dropWhile` with a string pattern: the leading copies of `p` removed. -/
def stringDropWhileS (s p : String) : String := String.ofList (dropRepeats s.toList p.toList)

/-- `String.takeWhile` with a string pattern: the leading copies of `p`. -/
def stringTakeWhileS (s p : String) : String :=
  let l := s.toList
  String.ofList (l.take (l.length - (dropRepeats l p.toList).length))

/-- `String.dropEndWhile` with a string pattern. -/
def stringDropEndWhileS (s p : String) : String :=
  String.ofList (dropRepeats s.toList.reverse p.toList.reverse).reverse

/-- `String.takeEndWhile` with a string pattern. -/
def stringTakeEndWhileS (s p : String) : String :=
  let l := s.toList
  String.ofList (l.drop (dropRepeats l.reverse p.toList.reverse).length)

/-- `String.all` with a string pattern: `s` is copies of `p`. -/
def stringAllS (s p : String) : Bool := (dropRepeats s.toList p.toList).isEmpty

/-- `String.dropPrefix?` with a string pattern. -/
def stringDropPrefix?S (s p : String) : Option String :=
  if stringStartsWith s p then some (String.ofList (s.toList.drop p.length)) else none

/-- `String.dropSuffix?` with a string pattern. -/
def stringDropSuffix?S (s p : String) : Option String :=
  if stringEndsWith s p then
    let l := s.toList
    some (String.ofList (l.take (l.length - p.length)))
  else none

/-- `String.dropPrefix` with a predicate (`s` if it does not match). -/
def stringDropPrefixP (s : String) (p : Char → Bool) : String := (stringDropPrefix?P s p).getD s

/-- `String.dropSuffix` with a predicate. -/
def stringDropSuffixP (s : String) (p : Char → Bool) : String := (stringDropSuffix?P s p).getD s

/-- `String.dropPrefix` with a string pattern. -/
def stringDropPrefixS (s p : String) : String := (stringDropPrefix?S s p).getD s

/-- `String.dropSuffix` with a string pattern. -/
def stringDropSuffixS (s p : String) : String := (stringDropSuffix?S s p).getD s

/-! A `Char` pattern `c` is the predicate `(· == c)`. -/

/-- `takeWhile` with a `Char` pattern. -/
def stringTakeWhileC (s : String) (c : Char) : String := stringTakeWhileP s (· == c)

/-- `dropWhile` with a `Char` pattern. -/
def stringDropWhileC (s : String) (c : Char) : String := stringDropWhileP s (· == c)

/-- `takeEndWhile` with a `Char` pattern. -/
def stringTakeEndWhileC (s : String) (c : Char) : String := stringTakeEndWhileP s (· == c)

/-- `dropEndWhile` with a `Char` pattern. -/
def stringDropEndWhileC (s : String) (c : Char) : String := stringDropEndWhileP s (· == c)

/-- `dropPrefix?` with a `Char` pattern. -/
def stringDropPrefix?C (s : String) (c : Char) : Option String := stringDropPrefix?P s (· == c)

/-- `dropSuffix?` with a `Char` pattern. -/
def stringDropSuffix?C (s : String) (c : Char) : Option String := stringDropSuffix?P s (· == c)

/-- `dropPrefix` with a `Char` pattern. -/
def stringDropPrefixC (s : String) (c : Char) : String := stringDropPrefixP s (· == c)

/-- `dropSuffix` with a `Char` pattern. -/
def stringDropSuffixC (s : String) (c : Char) : String := stringDropSuffixP s (· == c)

/-- `contains` with a `Char` pattern. -/
def stringContainsC (s : String) (c : Char) : Bool := stringContainsP s (· == c)

/-- `all` with a `Char` pattern. -/
def stringAllC (s : String) (c : Char) : Bool := stringAllP s (· == c)

/-- `replace` with a `Char` pattern. -/
def stringReplaceC (s : String) (c : Char) (r : String) : String := stringReplaceP s (· == c) r

/-- `String.trimAsciiStart`: leading `Char.isWhitespace` removed. -/
def stringTrimAsciiStart (s : String) : String := stringDropWhileP s Char.isWhitespace

/-- `String.trimAsciiEnd`. -/
def stringTrimAsciiEnd (s : String) : String := stringDropEndWhileP s Char.isWhitespace

/-- `String.trimAscii`. -/
def stringTrimAscii (s : String) : String := stringTrimAsciiEnd (stringTrimAsciiStart s)

/-! ### Positions

A position (`String.Pos.Raw`, `String.Pos s`, `String.Slice.Pos s`) is its
UTF-8 byte offset, a `Nat`: the proof that it is valid is erased, and a
slice's positions count from the slice's start, which is consistent with a
slice being its contents. Five functions are runtime primitives, on each
host's own strings (docs/design.md §3.4, "String positions"):
`String.utf8ByteSize`, `Pos.Raw.get`, `Pos.Raw.isValid`, `Pos.Raw.prev`
and `Pos.Raw.extract`. Everything else is defined here, over those, with
Lean's meaning on any offset (mid-character, past the end). -/

/-- `String.Pos.Raw.get?`: the character starting at byte `p`. -/
def rawGet? (s : String) (p : Nat) : Option Char :=
  if p < s.utf8ByteSize && String.Pos.Raw.isValid s ⟨p⟩ then some (String.Pos.Raw.get s ⟨p⟩) else none

/-- `String.Pos.Raw.get!`: `get`, which is `default` where `get?` is `none`,
after a message. -/
def rawGetBang (s : String) (p : Nat) : Char :=
  if p < s.utf8ByteSize && String.Pos.Raw.isValid s ⟨p⟩ then String.Pos.Raw.get s ⟨p⟩
  else panic! "invalid `String.Pos` at `String.get!`"

/-- `String.Pos.Raw.next`: past the character at `p` (one byte past `p`
where there is none). Lower writes it out where it is called. -/
def rawNext (s : String) (p : Nat) : Nat := p + (String.Pos.Raw.get s ⟨p⟩).utf8Size

/-- `String.Pos.get?` and `String.Slice.Pos.get?` (`p` valid). -/
def posGet? (s : String) (p : Nat) : Option Char :=
  if p = s.utf8ByteSize then none else some (String.Pos.Raw.get s ⟨p⟩)

/-- `String.Pos.get!`. -/
def posGetBang (s : String) (p : Nat) : Char :=
  if p = s.utf8ByteSize then panic! "Cannot retrieve character at end position"
  else String.Pos.Raw.get s ⟨p⟩

/-- `String.Pos.next?`. -/
def posNext? (s : String) (p : Nat) : Option Nat :=
  if p = s.utf8ByteSize then none else some (rawNext s p)

/-- `String.Pos.next!`. -/
def posNextBang (s : String) (p : Nat) : Nat :=
  if p = s.utf8ByteSize then panic! "Cannot advance the end position" else rawNext s p

/-- `String.Pos.prev` (`p` valid, not the start): `Pos.Raw.prev`. -/
def posPrev (s : String) (p : Nat) : Nat := (String.Pos.Raw.prev s ⟨p⟩).byteIdx

/-- `String.Pos.prev?`. -/
def posPrev? (s : String) (p : Nat) : Option Nat := if p = 0 then none else some (posPrev s p)

/-- `String.Pos.prev!`. -/
def posPrevBang (s : String) (p : Nat) : Nat :=
  if p = 0 then panic! "The start position has no previous position" else posPrev s p

/-- `String.pos?`, `String.Slice.pos?`: `p` if it is a valid position. -/
def pos? (s : String) (p : Nat) : Option Nat := if String.Pos.Raw.isValid s ⟨p⟩ then some p else none

/-- `String.pos!`. -/
def posBang (s : String) (p : Nat) : Nat :=
  if String.Pos.Raw.isValid s ⟨p⟩ then p else panic! "Offset is not at a valid UTF-8 character boundary"

/-- `String.extract` and `String.Slice.slice` (valid positions): the bytes
from `b` to `e`, nothing if `e ≤ b`. -/
def extract (s : String) (b e : Nat) : String := String.Pos.Raw.extract s ⟨b⟩ ⟨e⟩

/-- `String.sliceFrom`, `String.Slice.sliceFrom`. -/
def sliceFrom (s : String) (p : Nat) : String := extract s p s.utf8ByteSize

/-- `String.sliceTo`, `String.Slice.sliceTo`. -/
def sliceTo (s : String) (p : Nat) : String := extract s 0 p

/-- `String.slice?`, `String.Slice.slice?`. -/
def slice? (s : String) (b e : Nat) : Option String := if b ≤ e then some (extract s b e) else none

/-- `String.slice!`, `String.Slice.slice!`. -/
def sliceBang (s : String) (b e : Nat) : String :=
  if b ≤ e then extract s b e else panic! "Starting position must be less than or equal to end position."

/-! Searching (`find?`, `find`, `revFind?`, `Pos.find`, `Pos.revFind?`)
is done by runtime primitives (`string_find`, `string_rev_find`,
`string_find_str`), which walk the string from the starting position
where it is: a search costs what it skips, as in Lean. -/

/-! Splitting: `split` and `splitInclusive` give an iterator of slices,
which leanto supports only through its `toList` or `toArray`: the list of
the pieces. -/

/-- The pieces of `l` between the code points satisfying `p` (`cur` is the
current piece, reversed); with `incl`, each piece keeps the code point that
ends it, and a last piece that is empty is dropped. -/
def splitFrom (p : Char → Bool) (incl : Bool) : List Char → List Char → List String → List String
  | [], cur, acc => (if incl && cur.isEmpty then acc else String.ofList cur.reverse :: acc).reverse
  | c :: cs, cur, acc =>
    if p c then splitFrom p incl cs [] (String.ofList (if incl then (c :: cur).reverse else cur.reverse) :: acc)
    else splitFrom p incl cs (c :: cur) acc

/-- `String.split` with a predicate. -/
def stringSplitP (s : String) (p : Char → Bool) : List String := splitFrom p false s.toList [] []

/-- `String.split` with a `Char`. -/
def stringSplitC (s : String) (c : Char) : List String := stringSplitP s (· == c)

/-- `String.split` with a string: `splitOn`, except that the empty string
matches before every code point and at the end. -/
def stringSplitS (s p : String) : List String :=
  if p.isEmpty then "" :: (s.toList.map String.singleton ++ [""]) else s.splitOn p

/-- `String.splitInclusive` with a predicate. -/
def stringSplitInclusiveP (s : String) (p : Char → Bool) : List String := splitFrom p true s.toList [] []

/-- `String.splitInclusive` with a `Char`. -/
def stringSplitInclusiveC (s : String) (c : Char) : List String := stringSplitInclusiveP s (· == c)

/-- `String.splitInclusive` with a string. -/
def stringSplitInclusiveS (s p : String) : List String :=
  if p.isEmpty then "" :: s.toList.map String.singleton else
  let parts := s.splitOn p
  let last := parts.getLast?.getD ""
  (parts.take (parts.length - 1)).map (· ++ p) ++ (if last.isEmpty then [] else [last])

/-! ### Array searches

`Array.findSome?`, `findRev?` and `findSomeRev?` are written over `Id`
monads (`findSomeM?`, `findSomeRevM?`), whose instance leanto cannot pass
as a value. These are the same searches as plain loops over indices.
(`Array.find?` maps to the list primitive `list_find`.) -/

/-- `Array.findSome?`: the first `some` that `f` gives, from the front. -/
def arrayFindSome? {α β} (f : α → Option β) (as : Array α) : Option β := go 0
where
  go (i : Nat) : Option β :=
    if h : i < as.size then
      match f as[i] with
      | some b => some b
      | none => go (i + 1)
    else none
  termination_by as.size - i

/-- `Array.findSomeRev?`: the first `some` that `f` gives, from the back. -/
def arrayFindSomeRev? {α β} (f : α → Option β) (as : Array α) : Option β := go as.size (Nat.le_refl _)
where
  go : (i : Nat) → i ≤ as.size → Option β
    | 0, _ => none
    | i + 1, h =>
      match f (as[i]'(by omega)) with
      | some b => some b
      | none => go i (by omega)

/-- `Array.findRev?`: the last element satisfying `p`. -/
def arrayFindRev? {α} (p : α → Bool) (as : Array α) : Option α := go as.size (Nat.le_refl _)
where
  go : (i : Nat) → i ≤ as.size → Option α
    | 0, _ => none
    | i + 1, h =>
      let x := as[i]'(by omega)
      if p x then some x else go i (by omega)

/-! ### List indexing

`xs[i]?` on a `List` is `List.get?Internal`, which the library defines by
walking the list: translated as written, it is a loop that counts `i` down
(a big-integer subtraction per element). Generated code holds a list as an
array, so this definition, which indexes it, is O(1). -/

/-- `List.get?Internal` (`xs[i]?`): the element at `i`, if there is one. -/
def listGet? {α} (as : List α) (i : Nat) : Option α :=
  if h : i < as.length then some (as.toArray[i]'(by simpa using h)) else none

end Leanto.Impl
