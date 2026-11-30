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

end Leanto.Impl
