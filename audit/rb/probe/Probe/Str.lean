import Leanto
namespace Probe.Str

@[leanto] def trim (s : String) : String := s.trimAscii.copy
@[leanto] def trimL (s : String) : String := s.trimAsciiStart.copy
@[leanto] def len (s : String) : Nat := s.length
@[leanto] def bytes (s : String) : Nat := s.utf8ByteSize
@[leanto] def split (s sep : String) : List String := s.splitOn sep
@[leanto] def repl (s p r : String) : String := s.replace p r
@[leanto] def lt (a b : String) : Bool := a < b
@[leanto] def le (a b : String) : Bool := a ≤ b
@[leanto] def cmp (a b : String) : Ordering := compare a b
@[leanto] def eq (a b : String) : Bool := a == b
@[leanto] def toNat? (s : String) : Option Nat := s.toNat?
@[leanto] def toInt? (s : String) : Option Int := s.toInt?
@[leanto] def isNat (s : String) : Bool := s.isNat
@[leanto] def take (s : String) (n : Nat) : String := (s.take n).copy
@[leanto] def drop (s : String) (n : Nat) : String := (s.drop n).copy
@[leanto] def dropRight (s : String) (n : Nat) : String := (s.dropEnd n).copy
@[leanto] def startsWith (s p : String) : Bool := s.startsWith p
@[leanto] def endsWith (s p : String) : Bool := s.endsWith p
@[leanto] def revChars (s : String) : String := String.ofList s.toList.reverse
@[leanto] def contains (s : String) (c : Char) : Bool := s.contains c
@[leanto] def front (s : String) : Char := s.front
@[leanto] def back (s : String) : Char := s.back
@[leanto] def push (s : String) (c : Char) : String := s.push c
@[leanto] def isEmpty (s : String) : Bool := s.isEmpty
@[leanto] def words (s : String) : List String := (s.splitOn " ").filter (· ≠ "")
@[leanto] def intercalate (sep : String) (xs : List String) : String := sep.intercalate xs
@[leanto] def byteAt (s : String) (i : Nat) : Char := String.Pos.Raw.get s ⟨i⟩
@[leanto] def findComma (s : String) : Nat := (s.find ',').offset.byteIdx

@[leanto] def cUp (c : Char) : Char := c.toUpper
@[leanto] def cLow (c : Char) : Char := c.toLower
@[leanto] def cAlpha (c : Char) : Bool := c.isAlpha
@[leanto] def cDigit (c : Char) : Bool := c.isDigit
@[leanto] def cSpace (c : Char) : Bool := c.isWhitespace
@[leanto] def cUpper (c : Char) : Bool := c.isUpper
@[leanto] def cAlnum (c : Char) : Bool := c.isAlphanum
@[leanto] def cNat (c : Char) : Nat := c.toNat
@[leanto] def cOfNat (n : Nat) : Char := Char.ofNat n
@[leanto] def cLt (a b : Char) : Bool := a < b
@[leanto] def cRepr (c : Char) : String := c.quote
@[leanto] def cToString (c : Char) : String := c.toString
@[leanto] def cUtf8 (c : Char) : Nat := c.utf8Size

@[leanto] def interp (n : Nat) (s : String) : String := s!"n={n}, s={s}, l={[n, n]}"
@[leanto] def mapUp (s : String) : String := String.ofList (s.toList.map Char.toUpper)

end Probe.Str
