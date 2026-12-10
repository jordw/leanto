import Lean

/-!
# A JSON parser that keeps the last of a repeated key (docs/proposals/api-json.md)

Lean's `Json.parse` rejects an object with a repeated key. The API decoders
(`Leanto.DecodeApiJson`, `decodeApiJsonText`) read the text with this parser
instead, which takes the last value of a key, as `JSON.parse`, Python's
`json`, Ruby's `JSON.parse`, Go's and serde's parsers do. Everything else is
Lean's parser, copied (`Lean/Data/Json/Parser.lean`): the same numbers (a
`JsonNumber` is `mantissa / 10^exponent`, with the exponent limit of 100000),
strings and whitespace.
-/

namespace Leanto.ApiParse

open Lean Std.Internal.Parsec Std.Internal.Parsec.String

mutual
  partial def arrayCore (acc : Array Json) : Parser (Array Json) := do
    let hd ← anyCore
    let acc' := acc.push hd
    let c ← any
    if c == ']' then
      ws
      return acc'
    else if c == ',' then
      ws
      arrayCore acc'
    else
      fail "unexpected character in array"

  /-- As Lean's `objectCore`, except that a repeated key is not an error: the
  later value replaces the earlier one. -/
  partial def objectCore (kvs : Std.TreeMap.Raw String Json) :
      Parser (Std.TreeMap.Raw String Json) := do
    Lean.Json.Parser.lookahead (fun c => c == '"') "\""; skip
    let k ← Lean.Json.Parser.str; ws
    Lean.Json.Parser.lookahead (fun c => c == ':') ":"; skip; ws
    let v ← anyCore
    let c ← any
    if c == '}' then
      ws
      return kvs.insert k v
    else if c == ',' then
      ws
      objectCore (kvs.insert k v)
    else
      fail "unexpected character in object"

  partial def anyCore : Parser Json := do
    let c ← peek!
    if c == '[' then
      skip; ws
      let c ← peek!
      if c == ']' then
        skip; ws
        return Json.arr (Array.mkEmpty 0)
      else
        let a ← arrayCore (Array.mkEmpty 4)
        return Json.arr a
    else if c == '{' then
      skip; ws
      let c ← peek!
      if c == '}' then
        skip; ws
        return Json.obj ∅
      else
        let kvs ← objectCore ∅
        return Json.obj kvs
    else if c == '\"' then
      skip
      let s ← Lean.Json.Parser.str
      ws
      return Json.str s
    else if c == 'f' then
      skipString "false"; ws
      return Json.bool false
    else if c == 't' then
      skipString "true"; ws
      return Json.bool true
    else if c == 'n' then
      skipString "null"; ws
      return Json.null
    else if c == '-' || ('0' <= c && c <= '9') then
      let n ← Lean.Json.Parser.num
      ws
      return Json.num n
    else
      fail "unexpected input"
end

/-- JSON text (surrounded by optional whitespace), with a repeated object key
taking its last value. -/
def parseLast (s : String) : Except String Json :=
  Parser.run (do ws; let r ← anyCore; eof; return r) s

end Leanto.ApiParse
