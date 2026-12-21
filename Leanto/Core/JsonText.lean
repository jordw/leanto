import Leanto.Json
/-!
# The parts of JSON that each language does with its own string functions

`tokens` cuts JSON text into pieces, and `Leanto.EncodeJson.str` writes a string in quotes. They are
operations of the core (Leanto/Core/Core.lean): what they do is this Lean, and that each language's own
does the same is tested (tests/fixtures/small/Vectors.lean).
-/
namespace Leanto.Core.Json

def isSpace (c : Char) : Bool := c = ' ' || c = '\n' || c = '\r' || c = '\t'
def isPunct (c : Char) : Bool := c = ',' || c = ':' || c = '{' || c = '}' || c = '[' || c = ']'
def hexDigit (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 55) else none
def escaped (c : Char) : Option Char :=
  if c = '"' || c = '\\' || c = '/' then some c
  else if c = 'n' then some '\n' else if c = 't' then some '\t' else if c = 'r' then some '\r'
  else if c = 'b' then some '\x08' else if c = 'f' then some '\x0c' else none

/-- What is being read. `rev` is the text so far, last first. -/
inductive Lexer where
  | top
  | word (rev : List Char)
  | str (rev : List Char)
  /-- after `\` -/
  | esc (rev : List Char)
  /-- after `\u` and `count` digits, with value `n`; `high` is the first half of a pair, or 0 -/
  | hex (rev : List Char) (high n count : Nat)
  /-- between the halves of a pair, before or after the second `\` -/
  | pair (rev : List Char) (high : Nat) (slash : Bool)

/-- The pieces so far, last first, and what is being read; `none` after a malformed string. -/
def step (s : Option (Lexer × List String)) (c : Char) : Option (Lexer × List String) := do
  let (st, out) ← s
  let top (out : List String) : Lexer × List String :=
    if c = '"' then (.str [], out) else if isSpace c then (.top, out)
    else if isPunct c then (.top, String.singleton c :: out) else (.word [c], out)
  match st with
  | .top => some (top out)
  | .word rev =>
    if c = '"' || isSpace c || isPunct c then some (top (String.ofList rev.reverse :: out))
    else some (.word (c :: rev), out)
  | .str rev =>
    if c = '"' then some (.top, String.ofList rev.reverse :: "\"" :: out)
    else if c = '\\' then some (.esc rev, out)
    else if c < ' ' then none else some (.str (c :: rev), out)
  | .esc rev => if c = 'u' then some (.hex rev 0 0 0, out) else (escaped c).map fun d => (.str (d :: rev), out)
  | .hex rev high n count => do
    let n := 16 * n + (← hexDigit c)
    if count < 3 then some (.hex rev high n (count + 1), out)
    else if high = 0 then
      if n < 0xd800 || 0xdfff < n then some (.str (Char.ofNat n :: rev), out)
      else if n < 0xdc00 then some (.pair rev n false, out) else none
    else if 0xdc00 ≤ n && n ≤ 0xdfff then
      some (.str (Char.ofNat (0x10000 + (high - 0xd800) * 1024 + (n - 0xdc00)) :: rev), out)
    else none
  | .pair rev high slash =>
    if slash then if c = 'u' then some (.hex rev high 0 0, out) else none
    else if c = '\\' then some (.pair rev high true, out) else none

/-- The pieces of JSON text: `,` `:` `{` `}` `[` `]`, a run of anything else but quotes and spaces, and
for a string the two pieces `"` and what it says. `["!"]` if a string is malformed: it does not end,
or has a control character, an escape that JSON does not have, or an escaped lone surrogate. -/
def tokens (text : String) : List String :=
  match text.toList.foldl step (some (.top, [])) with
  | some (.top, out) => out.reverse
  | some (.word rev, out) => (String.ofList rev.reverse :: out).reverse
  | _ => ["!"]

end Leanto.Core.Json
