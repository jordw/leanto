import Leanto

/-!
# The API JSON encoding (docs/proposals/api-json.md; bin/test runs this file)

`EncodeApiJson`/`DecodeApiJson` differ from the canonical pair in: `UInt8`,
`UInt16`, `UInt32` as JSON numbers; `Std.HashMap String ν` as an object with
its keys sorted; `4`, `4.0` and `4e0` all decoding to 4 (an exact integer);
a repeated key taking its last value. Everything else is the canonical text.
-/

open Leanto

namespace ApiJsonTest

structure Item where
  sku : String
  qty : UInt8
  total : Nat53
  wide : UInt32
  big : Nat
  tags : Std.HashMap String Nat
  byId : Std.HashMap Nat String
  deriving Repr, BEq, EncodeJson, DecodeJson, EncodeApiJson, DecodeApiJson

inductive Shape where
  | circle (r : UInt16)
  | rect (w h : Int) (label : Option UInt8)
  | dot
  deriving Repr, BEq, EncodeJson, DecodeJson, EncodeApiJson, DecodeApiJson

def item : Item :=
  { sku := "a\"b", qty := 7, total := 250, wide := 4294967295, big := 2 ^ 70
    tags := Std.HashMap.ofList [("zeta", 1), ("alpha", 2), ("Éclair", 3)]
    byId := Std.HashMap.ofList [(10, "x"), (2, "y")] }

-- the encodings
#guard encodeApiJson item ==
  "{\"sku\":\"a\\\"b\",\"qty\":7,\"total\":250,\"wide\":4294967295,\"big\":\"1180591620717411303424\"," ++
  "\"tags\":{\"alpha\":\"2\",\"zeta\":\"1\",\"Éclair\":\"3\"},\"byId\":[[\"10\",\"x\"],[\"2\",\"y\"]]}"
-- the canonical encoding of the same value is unchanged
#guard encodeJson item ==
  "{\"sku\":\"a\\\"b\",\"qty\":\"7\",\"total\":250,\"wide\":\"4294967295\",\"big\":\"1180591620717411303424\"," ++
  "\"tags\":[[\"alpha\",\"2\"],[\"zeta\",\"1\"],[\"Éclair\",\"3\"]],\"byId\":[[\"10\",\"x\"],[\"2\",\"y\"]]}"
#guard encodeApiJson (Shape.circle 3) == "{\"tag\":\"circle\",\"r\":3}"
#guard encodeApiJson (Shape.rect (-1) 2 (some 9)) == "{\"tag\":\"rect\",\"w\":\"-1\",\"h\":\"2\",\"label\":9}"
#guard encodeApiJson (Shape.rect 0 0 none) == "{\"tag\":\"rect\",\"w\":\"0\",\"h\":\"0\",\"label\":null}"
#guard encodeApiJson Shape.dot == "{\"tag\":\"dot\"}"
#guard encodeApiJson (some (some (3 : UInt8))) == "{\"some\":3}"
#guard encodeApiJson ((#[1, 2] : Array UInt16), (5 : UInt8)) == "[[1,2],5]"

-- decoding: the same value comes back
def roundTrips [EncodeApiJson α] [DecodeApiJson α] [BEq α] (v : α) : Bool :=
  match decodeApiJsonText (α := α) (encodeApiJson v) with
  | .ok w => w == v
  | .error _ => false

#guard roundTrips item
#guard roundTrips (Shape.circle 65535) && roundTrips (Shape.rect (-3) 4 (some 255)) && roundTrips Shape.dot

def err (r : Except String α) : String := match r with | .error e => e | .ok _ => "ok"
def ok? (r : Except String α) [BEq α] (v : α) : Bool := match r with | .ok w => w == v | .error _ => false

-- numbers: an exact integer in range
#guard ok? (decodeApiJsonText "4" : Except String UInt8) 4
#guard ok? (decodeApiJsonText "4.0" : Except String UInt8) 4
#guard ok? (decodeApiJsonText "4e0" : Except String UInt8) 4
#guard ok? (decodeApiJsonText "4E+0" : Except String UInt8) 4
#guard ok? (decodeApiJsonText "40e-1" : Except String UInt8) 4
#guard ok? (decodeApiJsonText "0" : Except String UInt8) 0
#guard ok? (decodeApiJsonText "255" : Except String UInt8) 255
#guard ok? (decodeApiJsonText "9007199254740991" : Except String Nat53) 9007199254740991
#guard ok? (decodeApiJsonText "-9007199254740991" : Except String Int53) (-9007199254740991)
#guard ok? (decodeApiJsonText "65535.00" : Except String UInt16) 65535
-- the rejections
#guard err (decodeApiJsonText "4.5" : Except String UInt8) == "$: expected a UInt8 (an integer from 0 to 255), got a number"
#guard err (decodeApiJsonText "256" : Except String UInt8) == "$: expected a UInt8 (an integer from 0 to 255), got a number"
#guard err (decodeApiJsonText "-1" : Except String UInt8) == "$: expected a UInt8 (an integer from 0 to 255), got a number"
#guard err (decodeApiJsonText "4294967296" : Except String UInt32) == "$: expected a UInt32 (an integer from 0 to 4294967295), got a number"
#guard err (decodeApiJsonText "\"4\"" : Except String UInt8) == "$: expected a UInt8 (an integer from 0 to 255), got the string \"4\""
#guard err (decodeApiJsonText "9007199254740992" : Except String Nat53) ==
  "$: expected a Nat53 (an integer from 0 to 2^53 - 1), got a number"
#guard err (decodeApiJsonText "9007199254740993" : Except String Nat53) ==
  "$: expected a Nat53 (an integer from 0 to 2^53 - 1), got a number"
#guard err (decodeApiJsonText "9007199254740992" : Except String Int53) ==
  "$: expected an Int53 (an integer from -(2^53 - 1) to 2^53 - 1), got a number"
#guard err (decodeApiJsonText "-9007199254740992" : Except String Int53) ==
  "$: expected an Int53 (an integer from -(2^53 - 1) to 2^53 - 1), got a number"
#guard err (decodeApiJsonText "1e-400" : Except String Nat53) == "$: expected a Nat53 (an integer from 0 to 2^53 - 1), got a number"
-- a canonical number stays rejected by the canonical decoder
#guard err (decodeJsonText "4" : Except String UInt8) == "$: expected a UInt8 as a string of decimal digits, got the number 4"

-- duplicate keys: the last value wins, in every object
#guard (decodeApiJsonText "{\"x\":1,\"x\":2}" : Except String (Std.HashMap String UInt8)).toOption.map (·.get? "x") == some (some 2)
#guard (decodeApiJsonText "{\"sku\":\"a\",\"qty\":1,\"qty\":9,\"total\":1,\"wide\":1,\"big\":\"0\",\"tags\":{},\"byId\":[]}"
  : Except String Item).toOption.map (·.qty) == some 9
-- the canonical decoder still rejects one
#guard err (decodeJsonText "{\"x\":\"1\",\"x\":\"2\"}" : Except String (Std.HashMap String Nat)) |>.startsWith "$: not JSON"

-- a string-keyed map is an object; a Nat-keyed one is pairs
#guard ok? (decodeApiJsonText "{\"b\":1,\"a\":2}" : Except String (Std.HashMap String UInt8))
  (Std.HashMap.ofList [("a", 2), ("b", 1)])
#guard err (decodeApiJsonText "[]" : Except String (Std.HashMap String UInt8)) == "$: expected an object, got an array"
#guard err (decodeApiJsonText "{\"a\":256}" : Except String (Std.HashMap String UInt8)) ==
  "$.a: expected a UInt8 (an integer from 0 to 255), got a number"

end ApiJsonTest
