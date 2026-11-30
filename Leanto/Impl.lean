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

end Leanto.Impl
