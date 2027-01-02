import Lean.Data.Json
import Leanto.Backend.Letters
/-!
# What the tests of the printers share

A printer's test (`tests/printer/<Lang>.lean`) writes one JSON line for each tree: what the printer wrote, the tree's own JSON, and what is
expected of the language's parser. Here: the values at the boundaries, and the numbers that random trees are made with.
-/
namespace PrinterTest
open Lean

/-! ## Strings and numbers at the boundaries -/

def special : List Nat := [0x80, 0x2028, 0x2029, 0xD7FF, 0xE000, 0xFFFF, 0x10000, 0x10FFFF]
/-- Every ASCII character, and the others at a boundary. -/
def chars : List Nat := List.range 128 ++ special
def str (n : Nat) : String := String.singleton (Char.ofNat n)
/-- Each character alone, before a digit (which could end up in an escape), and between letters; and what could mean something. -/
def strings : List String :=
  (chars.flatMap fun n => [str n, str n ++ "1", "a" ++ str n ++ "b"]) ++
  ["", "#{x}", "${x}", "#$x", "#@x", "\\", "\\\\", "\"", "'", "\"\"\"", "'''", "`", "*/", "/*", "/* */", "//", "<!--", "-->", "#", "=begin", "=end",
   "__END__", "\\u0041", "\\u{41}", "\\x41", "\\101", "\\N{DASH}", "\\0", "a\\", "\r\n", "??=", "</script>", "é", "z\u0301", "😀", "\uFEFF"]

/-- Names of every letter beyond ASCII that a name may have, two hundred at a time: as its first character, and as its last. -/
partial def letters : List (List String) :=
  let all := (List.range 0x110000).filterMap fun n => if n.isValidChar && Leanto.Backend.letter (Char.ofNat n) then some (str n) else none
  let rec go (l : List String) : List (List String) := if l.isEmpty then [] else (l.take 200).flatMap (fun c => [c ++ "x", "x" ++ c]) :: go (l.drop 200)
  go all

/-- 0, 1, and 2^k-1, 2^k, 2^k+1, and their negatives. -/
def numbers : List Int :=
  let up : List Nat := [0, 1] ++ [8, 16, 31, 32, 53, 63, 64, 128].flatMap fun k => [2 ^ k - 1, 2 ^ k, 2 ^ k + 1]
  up.map Int.ofNat ++ (up.filter (· != 0)).map fun n => -Int.ofNat n

/-- A string as its characters' numbers: what a value is compared as, with no escaping on the way. -/
def codes (s : String) : Json := .arr (s.toList.map fun c => (c.toNat : Json)).toArray

/-! ## Random choices -/

abbrev R := StateM StdGen
def upto (n : Nat) : R Nat := do let (k, g) := randNat (← get) 0 (n - 1); set g; return k
def chance (n : Nat) : R Bool := return (← upto n) == 0
def pick {α} [Inhabited α] (xs : List α) : R α := return xs[← upto xs.length]!
/-- Fewer than `n` of `g`. -/
def few {α} (n : Nat) (g : R α) : R (List α) := do (List.range (← upto n)).mapM fun _ => g

/-! ## The lines -/

def emit (fields : List (String × Json)) : IO Unit := do IO.println (Json.mkObj fields).compress
/-- The last line, so that output that breaks off is noticed. -/
def done (lines : Nat) : IO Unit := emit [("end", (lines : Json))]

end PrinterTest
