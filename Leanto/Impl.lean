/-!
# Lean's string functions over lists of characters

`String.toNat?`, `takeEnd`, `trimAscii` and others go through `String.Slice`, whose positions depend on the string. Here are
definitions with the same meaning over the characters. Leanto/ImplProofs.lean proves some of them to be Lean's, and
Leanto/Core/Strings.lean, which proves the operations of the core, uses them.
-/

namespace Leanto.Impl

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

/-- `String.toInt?`. -/
def stringToInt? (s : String) : Option Int :=
  match s.toList with
  | '-' :: rest => (stringToNat? (String.ofList rest)).map fun n => -(n : Int)
  | _ => (stringToNat? s).map Int.ofNat

/-- `String.startsWith`. -/
def stringStartsWith (s pre : String) : Bool := pre.toList.isPrefixOf s.toList

/-- `String.endsWith`. -/
def stringEndsWith (s suf : String) : Bool := suf.toList.reverse.isPrefixOf s.toList.reverse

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

/-- `String.dropEndWhile` with a predicate. -/
def stringDropEndWhileP (s : String) (p : Char → Bool) : String :=
  String.ofList (s.toList.reverse.dropWhile p).reverse

/-- `String.dropPrefix?` with a predicate: the first code point, if it
satisfies `p`. -/
def stringDropPrefix?P (s : String) (p : Char → Bool) : Option String :=
  match s.toList with
  | c :: cs => if p c then some (String.ofList cs) else none
  | [] => none

/-! A `Char` pattern `c` is the predicate `(· == c)`. -/

/-- `dropPrefix?` with a `Char` pattern. -/
def stringDropPrefix?C (s : String) (c : Char) : Option String := stringDropPrefix?P s (· == c)

/-- `String.trimAsciiStart`: leading `Char.isWhitespace` removed. -/
def stringTrimAsciiStart (s : String) : String := stringDropWhileP s Char.isWhitespace

/-- `String.trimAsciiEnd`. -/
def stringTrimAsciiEnd (s : String) : String := stringDropEndWhileP s Char.isWhitespace

/-- `String.trimAscii`. -/
def stringTrimAscii (s : String) : String := stringTrimAsciiEnd (stringTrimAsciiStart s)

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

end Leanto.Impl
