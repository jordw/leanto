import Leanto.Json
import Leanto.JsonDecode
import Std.Data.TreeMap
import Fixtures.ApiJson

/-! Ground truth for the API JSON codecs (docs/proposals/api-json.md), written
by Lean: `Leanto.EncodeApiJson` and `Leanto.DecodeApiJson`, derived below
independently of leanto's IR. Every language's `apicodec` test replays this
file's output (tests/<lang>/apicodec*):

- `{"op":"encode","kind","args","json"}`: the value `kind` and `args` name
  (built the same way in each language) must encode to `json` exactly, and
  `json` must decode to that value;
- `{"op":"decode","type","json","value"}`: `json` decodes with the API
  decoder of `type` (accepted), and the decoded value encodes to `value`;
- `{"op":"reject","type","json","error"}`: `json` is rejected with `error`,
  the path and the reason word for word.

The numbers and keys that matter are the ones the decoder rules pin down:
`4.0`, `4e0`, `4E+0`, `40e-1`, `-0` are integers; `4.5`, `4.0000…01` (not an
integer, though a double rounds it to 4) and `1e-400` are not; a repeated
key takes its last value. -/

open Lean (Json)
open Leanto Fixtures.ApiJson

deriving instance EncodeApiJson for Bytes, Counts, Dict, Labels, Level, Stock, Event, Mixed
deriving instance DecodeApiJson for Bytes, Counts, Dict, Labels, Level, Stock, Event, Mixed

def sampleStock (i : Nat) : Stock :=
  if i == 0 then
    { sku := "a-1", qty := 7, total := 250, wide := 4294967295, big := 2 ^ 70,
      tags := Std.HashMap.ofList [("zeta", 1), ("alpha", 2), ("Éclair", 3)],
      byId := Std.HashMap.ofList [(10, 65535), (2, 0)],
      levels := Std.TreeMap.ofList [("b", (255 : UInt8)), ("a", (0 : UInt8))],
      note := some "x\"y\n", lvl := Level.high }
  else
    { sku := "", qty := 0, total := 0, wide := 0, big := 0, tags := {}, byId := {},
      levels := {}, note := none, lvl := Level.low }

def sampleMixed (i : Nat) : Mixed :=
  if i == 0 then
    { pair := (255, 9007199254740991), res := .ok 65535, opt := some 3, units := some (),
      list := #[0, 4294967295] }
  else
    { pair := (0, 0), res := .error "bad", opt := none, units := none, list := #[] }

def encCase [EncodeApiJson α] (kind : String) (args : List String) (v : α) : Json :=
  Json.mkObj [("op", .str "encode"), ("kind", .str kind),
    ("args", .arr (args.map Json.str).toArray), ("json", .str (encodeApiJson v))]

/-- A decoder case: accepted (`value`, the decoded value's API text) or
rejected (`error`). -/
def decCase [DecodeApiJson α] [EncodeApiJson α] (ty text : String) : Json :=
  match decodeApiJsonText (α := α) text with
  | .ok v => Json.mkObj [("op", .str "decode"), ("type", .str ty), ("json", .str text),
      ("value", .str (encodeApiJson v))]
  | .error e => Json.mkObj [("op", .str "reject"), ("type", .str ty), ("json", .str text),
      ("error", .str e)]

def encodeCases : List Json :=
  [encCase "stock" ["0"] (sampleStock 0), encCase "stock" ["1"] (sampleStock 1),
   encCase "event" ["added"] (Event.added (sampleStock 0)),
   encCase "event" ["bumped"] (Event.bumped 255), encCase "event" ["gone"] Event.gone,
   encCase "mixed" ["0"] (sampleMixed 0), encCase "mixed" ["1"] (sampleMixed 1),
   encCase "bytes" ["max"] ({ a := 255, b := 65535, c := 4294967295 } : Bytes),
   encCase "bytes" ["zero"] ({ a := 0, b := 0, c := 0 } : Bytes),
   encCase "counts" ["max"] ({ n := 9007199254740991, i := -9007199254740991 } : Counts),
   encCase "counts" ["zero"] ({ n := 0, i := 0 } : Counts),
   encCase "dict" ["0"] ({ m := Std.HashMap.ofList [("b", 1), ("a", 255), ("é", 7)] } : Dict),
   -- integer-like keys: Lean's code point order (`-1`, `007`, `10`, …), which
   -- is not JavaScript's object key order (`9`, `10`, `2147483648`, … first)
   encCase "dict" ["keys"] ({ m := Std.HashMap.ofList [("9", 1), ("10", 2), ("b", 3), ("007", 4), ("-1", 5), ("2147483648", 6)] } : Dict)]

def decodeCases : List Json :=
  [-- accepted: integers written every way they can be
   decCase (α := Bytes) "bytes" "{\"a\":4.0,\"b\":4e0,\"c\":0}",
   decCase (α := Bytes) "bytes" "{\"a\":4E+0,\"b\":65535.0,\"c\":-0,\"extra\":\"ignored\"}",
   decCase (α := Bytes) "bytes" "{\"a\":40e-1,\"b\":1.000,\"c\":4294967295.00}",
   decCase (α := Bytes) "bytes" "{\"a\":0e-3000000000,\"b\":0,\"c\":0}",
   decCase (α := Counts) "counts" "{\"n\":9007199254740991,\"i\":-9007199254740991}",
   decCase (α := Counts) "counts" "{\"n\":9007199254740990.0,\"i\":-1e3}",
   decCase (α := Dict) "dict" "{\"m\":{\"x\":1,\"x\":2}}",
   decCase (α := Dict) "dict" "{\"m\":{\"b\":255,\"a\":0}}",
   decCase (α := Event) "event" "{\"tag\":\"bumped\",\"amount\":1.0}",
   -- a lone escaped surrogate in a map key is U+FFFD, as Lean's parser reads
   -- it; a valid surrogate pair is the astral character
   decCase (α := Dict) "dict" "{\"m\":{\"\\ud800\":1}}",
   decCase (α := Dict) "dict" "{\"m\":{\"\\ud83d\\ude00\":1}}",
   decCase (α := Stock) "stock" "{\"sku\":\"s\",\"qty\":1,\"total\":0,\"wide\":0,\"big\":\"0\",\"tags\":{},\"byId\":[],\"levels\":[],\"lvl\":\"low\"}",
   -- rejected: not an integer in range, or not a number at all
   decCase (α := Bytes) "bytes" "{\"a\":4.5,\"b\":0,\"c\":0}",
   decCase (α := Bytes) "bytes" "{\"a\":256,\"b\":0,\"c\":0}",
   decCase (α := Bytes) "bytes" "{\"a\":-1,\"b\":0,\"c\":0}",
   decCase (α := Bytes) "bytes" "{\"a\":\"4\",\"b\":0,\"c\":0}",
   decCase (α := Bytes) "bytes" "{\"a\":0,\"b\":65536,\"c\":0}",
   decCase (α := Bytes) "bytes" "{\"a\":0,\"b\":0,\"c\":4294967296}",
   decCase (α := Bytes) "bytes" "{\"a\":4.0000000000000000000000001,\"b\":0,\"c\":0}",
   decCase (α := Counts) "counts" "{\"n\":9007199254740992,\"i\":0}",
   decCase (α := Counts) "counts" "{\"n\":9007199254740993,\"i\":0}",
   decCase (α := Counts) "counts" "{\"n\":1e-400,\"i\":0}",
   decCase (α := Counts) "counts" "{\"n\":0,\"i\":-9007199254740992}",
   decCase (α := Counts) "counts" "{\"n\":\"5\",\"i\":0}",
   decCase (α := Dict) "dict" "{\"m\":{\"a\":256}}",
   decCase (α := Dict) "dict" "{\"m\":[[\"a\",1]]}",
   -- a non-object where an object is expected says what the number is,
   -- in Lean's JsonNumber text (1e-400 is not 0, 1.5e300 is not 1.5e+300)
   decCase (α := Dict) "dict" "{\"m\":1e-400}",
   decCase (α := Dict) "dict" "{\"m\":-0.5}",
   decCase (α := Dict) "dict" "{\"m\":1.5e300}",
   -- a big integer and a zero with a negative exponent, named as Lean writes
   -- them (`0e-11` is `0.e-1`), in the object codec, in a structure, and in
   -- its leaf fields (a string, a Nat), not as JS writes the double
   decCase (α := Dict) "dict" "{\"m\":12345678901234567890123}",
   decCase (α := Dict) "dict" "{\"m\":0e-11}",
   decCase (α := Bytes) "bytes" "1e-400",
   decCase (α := Bytes) "bytes" "12345678901234567890123",
   decCase (α := Stock) "stock" "{\"sku\":12345678901234567890123,\"qty\":1,\"total\":0,\"wide\":0,\"big\":\"0\",\"tags\":{},\"byId\":[],\"levels\":[],\"lvl\":\"low\"}",
   decCase (α := Stock) "stock" "{\"sku\":0e-11,\"qty\":1,\"total\":0,\"wide\":0,\"big\":\"0\",\"tags\":{},\"byId\":[],\"levels\":[],\"lvl\":\"low\"}",
   decCase (α := Stock) "stock" "{\"sku\":\"s\",\"qty\":1,\"total\":0,\"wide\":0,\"big\":12345678901234567890123,\"tags\":{},\"byId\":[],\"levels\":[],\"lvl\":\"low\"}",
   decCase (α := Stock) "stock" "{\"sku\":\"s\",\"qty\":1,\"total\":0,\"wide\":0,\"big\":\"0\",\"tags\":{},\"byId\":[],\"levels\":[],\"lvl\":0e-11}",
   decCase (α := Event) "event" "{\"tag\":12345678901234567890123}",
   decCase (α := Mixed) "mixed" "{\"pair\":0e-11,\"res\":{\"ok\":0},\"opt\":null,\"units\":null,\"list\":[]}",
   decCase (α := Mixed) "mixed" "{\"pair\":[0,0],\"res\":{\"ok\":0},\"opt\":null,\"units\":null,\"list\":12345678901234567890123}",
   -- a `Unit` field (canonical in every API type): the number named as Lean
   -- writes it, not as the host's double or a JS object
   decCase (α := Mixed) "mixed" "{\"pair\":[0,0],\"res\":{\"ok\":0},\"opt\":null,\"units\":12345678901234567890123,\"list\":[]}",
   decCase (α := Mixed) "mixed" "{\"pair\":[0,0],\"res\":{\"ok\":0},\"opt\":null,\"units\":0e-11,\"list\":[]}",
   decCase (α := Mixed) "mixed" "{\"pair\":[0,0],\"res\":{\"ok\":0},\"opt\":null,\"units\":1e-400,\"list\":[]}",
   decCase (α := Mixed) "mixed" "{\"pair\":[0,0],\"res\":{\"ok\":0},\"opt\":null,\"units\":{\"some\":12345678901234567890123},\"list\":[]}",
   decCase (α := Mixed) "mixed" "{\"pair\":[0,0],\"res\":{\"ok\":0},\"opt\":null,\"units\":{\"some\":0e-11},\"list\":[]}",
   decCase (α := Mixed) "mixed" "{\"pair\":[0,0],\"res\":{\"ok\":0},\"opt\":null,\"units\":{\"some\":-0.5},\"list\":[]}",
   -- not a number: the canonical decoder's words, which are Lean's (`an object
   -- {"some": ...}` for a boxed option, `null` for Unit)
   decCase (α := Mixed) "mixed" "{\"pair\":[0,0],\"res\":{\"ok\":0},\"opt\":null,\"units\":\"x\",\"list\":[]}",
   decCase (α := Mixed) "mixed" "{\"pair\":[0,0],\"res\":{\"ok\":0},\"opt\":null,\"units\":{\"some\":\"x\"},\"list\":[]}",
   -- tree map keys out of order inside a field: the path is the field's, then the index
   decCase (α := Stock) "stock" "{\"sku\":\"\",\"qty\":0,\"total\":0,\"wide\":0,\"big\":\"0\",\"tags\":{},\"byId\":[],\"levels\":[[\"b\",1],[\"a\",0]],\"note\":null,\"lvl\":\"low\"}",
   -- a set of strings: decoded as an array, and a number in its place named
   -- in Lean's text (the API number rule), as for any other set (a duplicate
   -- element's wording differs: docs/limitations.md, API JSON)
   decCase (α := Labels) "labels" "{\"s\":[\"b\",\"a\"]}",
   decCase (α := Labels) "labels" "{\"s\":1e-400}",
   decCase (α := Labels) "labels" "{\"s\":12345678901234567890123}",
   -- a zero or nonzero mantissa over an exponent far too large to raise 10 to
   decCase (α := Bytes) "bytes" "{\"a\":0e-30000000000,\"b\":0,\"c\":0}",
   decCase (α := Bytes) "bytes" "{\"a\":1e-30000000000,\"b\":0,\"c\":0}",
   -- an `Except` is exactly one of {"ok": …} and {"error": …} (docs/design.md
   -- §3.5): both keys, in either order, or neither, or not an object, is rejected
   decCase (α := Mixed) "mixed" "{\"pair\":[0,0],\"res\":{\"ok\":1,\"error\":\"x\"},\"opt\":null,\"units\":null,\"list\":[]}",
   decCase (α := Mixed) "mixed" "{\"pair\":[0,0],\"res\":{\"error\":\"x\",\"ok\":1},\"opt\":null,\"units\":null,\"list\":[]}",
   decCase (α := Mixed) "mixed" "{\"pair\":[0,0],\"res\":{},\"opt\":null,\"units\":null,\"list\":[]}",
   decCase (α := Mixed) "mixed" "{\"pair\":[0,0],\"res\":5,\"opt\":null,\"units\":null,\"list\":[]}",
   decCase (α := Mixed) "mixed" "{\"pair\":[0,0],\"res\":\"x\",\"opt\":null,\"units\":null,\"list\":[]}",
   -- an exponent of 5000 digits: Lean prints it exactly (the exponent in
   -- `0.0000000001e-…` is the number itself minus 10, digit for digit)
   decCase (α := Dict) "dict"
     ("{\"m\":1e-" ++ String.ofList (List.replicate 5000 '9') ++ "}"),
   -- the first bad entry is the first in Lean's key order, not in the text's
   decCase (α := Dict) "dict" "{\"m\":{\"b\":256,\"a\":256}}",
   -- an exponent of more than 100000 is refused by Lean's parser, with the
   -- offset where it stops
   decCase (α := Bytes) "bytes" "{\"a\":0e100001,\"b\":0,\"c\":0}",
   decCase (α := Counts) "counts" "{\"n\":1e100001,\"i\":0}",
   -- an integer of more digits than any API type holds, still a number
   decCase (α := Bytes) "bytes"
     ("{\"a\":" ++ String.ofList (List.replicate 5000 '9') ++ ",\"b\":0,\"c\":0}"),
   decCase (α := Event) "event" "{\"tag\":\"bumped\",\"amount\":\"1\"}",
   decCase (α := Event) "event" "{\"tag\":\"bumped\",\"amount\":300}",
   decCase (α := Event) "event" "{\"tag\":\"bumped\"}",
   decCase (α := Stock) "stock" "{\"sku\":\"s\",\"qty\":1,\"total\":0,\"wide\":0,\"big\":5,\"tags\":{},\"byId\":[],\"levels\":[],\"lvl\":\"low\"}"]

def main : IO Unit :=
  IO.println (Json.arr (encodeCases ++ decodeCases).toArray).pretty
