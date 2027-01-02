/-! Letters beyond ASCII in the names of generated code, and what in a comment is more than a comment. -/
namespace Leanto.Backend

/-- Whether every language takes this letter in a name as it is written: of others some may be another letter (NFC, NFKC), or none. -/
def letter (c : Char) : Bool :=
  let n := c.toNat
  (0xc0 ≤ n && n ≤ 0x17f && ![0xd7, 0xf7, 0x132, 0x133, 0x13f, 0x140, 0x149, 0x17f].contains n) || (0x391 ≤ n && n ≤ 0x3c9 && n != 0x3a2) ||
    (0x400 ≤ n && n ≤ 0x481) || (0x4e00 ≤ n && n ≤ 0x9fa5)

/-- A line of a comment of Lean's that only is a comment in the languages too. What turns the text around it, which Rust refuses, is written as its
number, as control characters are, and a tab as spaces; and a line that a tool would take for an order (`+build` of Go's, `type: ignore` of mypy's, `@ts-ignore`) has something between its first
characters that isn't seen. -/
def commentLine (l : String) : String :=
  let turns (c : Char) : Bool := let n := c.toNat; 0x202a ≤ n && n ≤ 0x202e || 0x2066 ≤ n && n ≤ 0x2069 || n < 32 || n == 127
  let l := l.replace "\t" "    "
  let l := String.join (l.toList.map fun c => if turns c then s!"U+{String.ofList ((Nat.toDigits 16 c.toNat).map Char.toUpper)}" else c.toString)
  let cs := l.toList; let space := cs.takeWhile (· == ' '); let rest := String.ofList (cs.drop space.length)
  if ["+build", "type:", "mypy:", "pyright:", "@ts-", "shareable_constant_value:", "warn_indent:"].any (rest.startsWith ·) then
    String.ofList (space ++ cs.drop space.length |>.take (space.length + 1)) ++ "\u200b" ++ (rest.drop 1).toString
  else l
#guard commentLine "  +build ignore" == "  +\u200bbuild ignore"
#guard commentLine "\ttype: ignore" == "    t\u200bype: ignore"
#guard commentLine "a type: b" == "a type: b"
#guard commentLine "a\u202eb" == "aU+202Eb"

end Leanto.Backend
