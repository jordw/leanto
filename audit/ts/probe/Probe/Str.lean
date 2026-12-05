import Probe.Common
/-! Strings and characters: code points vs UTF-16, case mapping, trimming,
ordering, splitting, conversions. -/
namespace Probe.Str
open Probe

@[leanto] def len (s : String) : Nat := s.length
@[leanto] def chars (s : String) : List Char := s.toList
@[leanto] def trim (s : String) : String := s.trimAscii.toString
@[leanto] def lt (a b : String) : Bool := a < b
@[leanto] def le (a b : String) : Bool := decide (a ≤ b)
@[leanto] def cmp (a b : String) : Ordering := compare a b
@[leanto] def split (s sep : String) : List String := s.splitOn sep
@[leanto] def repl (s p r : String) : String := s.replace p r
@[leanto] def takeN (s : String) (n : Nat) : String := (s.take n).toString
@[leanto] def dropN (s : String) (n : Nat) : String := (s.drop n).toString
@[leanto] def revStr (s : String) : String := String.ofList s.toList.reverse
@[leanto] def isAlphaAll (s : String) : Bool := s.all Char.isAlpha
@[leanto] def isWsAll (s : String) : Bool := s.all Char.isWhitespace
@[leanto] def toNatQ (s : String) : Option Nat := s.toNat?
@[leanto] def toIntQ (s : String) : Option Int := s.toInt?
@[leanto] def startsW (s p : String) : Bool := s.startsWith p
@[leanto] def contains (s p : String) : Bool := s.contains p
@[leanto] def containsC (s : String) (c : Char) : Bool := s.contains c
@[leanto] def intercal (sep : String) (xs : List String) : String := sep.intercalate xs
@[leanto] def pushC (s : String) (c : Char) : String := s.push c
@[leanto] def charOf (n : Nat) : Char := Char.ofNat n
@[leanto] def charNat (c : Char) : Nat := c.toNat
@[leanto] def charLt (a b : Char) : Bool := a < b
@[leanto] def charLe (a b : Char) : Bool := a ≤ b
@[leanto] def charUp (c : Char) : Char := c.toUpper
@[leanto] def charIsUpper (c : Char) : Bool := c.isUpper
@[leanto] def charIsDigit (c : Char) : Bool := c.isDigit
@[leanto] def charStr (c : Char) : String := c.toString
@[leanto] def strOfNat (n : Nat) : String := toString n ++ "/" ++ toString (n : Int)
@[leanto] def sortStrs (xs : List String) : List String := xs.mergeSort (fun a b => decide (a ≤ b))
@[leanto] def maxStr (a b : String) : String := max a b
@[leanto] def isEmptyS (s : String) : Bool := s.isEmpty
@[leanto] def joinS (xs : List String) : String := String.join xs
@[leanto] def anyDigit (s : String) : Bool := s.any Char.isDigit
@[leanto] def strEq (a b : String) : Bool := a == b

def strs : List String := ["", "a", "abc", "Abc", "é", "É", "ß", "ǆ", "ı", "😀", "a😀b", .singleton (.ofNat 0xE000),
  .singleton (.ofNat 0xFFFF), .singleton (.ofNat 0x10000), "𝄞x", " a ", "\t\n\r a " ++ .ofList [.ofNat 11, .ofNat 12],
  "\u00a0a\u00a0", "\u2003x", "a,b,,c", ",", "١٢٣", "12", "-12", "+1", "0x1F", "٣", "İ", "ﬀ", "a\u0301", "Ω", "ω",
  "ΣΑΣ", "\u0000", "a\x00b", "\u00e9", "e\u0301"]
def chs : List Char := ['a', 'Z', 'é', 'ß', 'ı', '😀', (Char.ofNat 0xE000), (Char.ofNat 0xFFFF), (Char.ofNat 0x10000), (Char.ofNat 0x10FFFF), '٣', '0', ' ', ' ', 'ǅ']
def pairs {α β} (xs : List α) (ys : List β) : List (α × β) := xs.flatMap fun a => ys.map (a, ·)

def cases : List String :=
  strs.flatMap (fun s => [case "len" [j s] (len s), case "chars" [j s] (chars s),
    case "trim" [j s] (trim s),
    case "revStr" [j s] (revStr s), case "isAlphaAll" [j s] (isAlphaAll s),
    case "isWsAll" [j s] (isWsAll s), case "toNatQ" [j s] (toNatQ s), case "toIntQ" [j s] (toIntQ s),
    case "isEmptyS" [j s] (isEmptyS s), case "anyDigit" [j s] (anyDigit s)]) ++
  (pairs strs strs).flatMap (fun (a, b) => [case "lt" [j a, j b] (lt a b), case "le" [j a, j b] (le a b),
    case "cmp" [j a, j b] (cmp a b), case "split" [j a, j b] (split a b), case "startsW" [j a, j b] (startsW a b),
    case "contains" [j a, j b] (contains a b), case "maxStr" [j a, j b] (maxStr a b), case "strEq" [j a, j b] (strEq a b),
    case "repl" [j a, j b, j "<>"] (repl a b "<>")]) ++
  (pairs strs [0, 1, 2, 3, 100]).flatMap (fun (s, k) => [case "takeN" [j s, j k] (takeN s k), case "dropN" [j s, j k] (dropN s k)]) ++
  (pairs strs chs).flatMap (fun (s, c) => [case "containsC" [j s, j c] (containsC s c), case "pushC" [j s, j c] (pushC s c)]) ++
  [case "intercal" [j ", ", j strs] (intercal ", " strs), case "sortStrs" [j strs] (sortStrs strs), case "joinS" [j strs] (joinS strs)] ++
  ([0, 65, 0xD7FF, 0xD800, 0xDFFF, 0xE000, 0x10FFFF, 0x110000, 2^64] : List Nat).map (fun k => case "charOf" [j k] (charOf k)) ++
  chs.flatMap (fun c => [case "charNat" [j c] (charNat c), case "charUp" [j c] (charUp c), case "charIsUpper" [j c] (charIsUpper c),
    case "charIsDigit" [j c] (charIsDigit c), case "charStr" [j c] (charStr c)]) ++
  (pairs chs chs).flatMap (fun (a, b) => [case "charLt" [j a, j b] (charLt a b), case "charLe" [j a, j b] (charLe a b)]) ++
  ([0, 7, 2^64] : List Nat).map (fun k => case "strOfNat" [j k] (strOfNat k))

#eval emit "Str" cases
end Probe.Str
