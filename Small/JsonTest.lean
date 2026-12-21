import Leanto.Core.Json
open Leanto.Core
/-! The JSON that `gen` writes is that of `deriving Leanto.EncodeJson`, and `FromJson` reads it back. -/
namespace Leanto.Small.JsonTest
open Leanto.Small

inductive Color where | red | darkBlue
  deriving DecidableEq, Repr
inductive Shape (α : Type) where
  | point | circle (tag : Nat) (color : Color) | poly (sides : List (α × Int)) (name : Option String) (extra : Option (Option Nat))
  deriving DecidableEq, Repr
structure Rec where
  n : Nat
  pos : n > 0
  shape : Shape Char
  byte : UInt8
  ok : Except String Bool
  stock : Map String (Array Nat)
structure Empty1 where

-- as users derive it
section
deriving instance Leanto.EncodeJson for Color, Shape, Rec, Empty1
def theirs (r : Rec) : String := Leanto.encodeJson r
def theirs1 (r : Empty1) : String := Leanto.encodeJson r
end
-- as `gen` does; later instances win
run_cmd for c in [``Color, ``Shape, ``Rec, ``Empty1] do
  Lean.Elab.Command.withNamespace (c ++ `gen) (Json.Deriving.encode c)
deriving instance FromJson for Color, Shape, Rec, Empty1
def ours (r : Rec) : String := Leanto.encodeJson r

def shapes : List (Shape Char) :=
  [.point, .circle 0 .red, .circle (10 ^ 30) .darkBlue, .poly [] none none, .poly [('a', -1), ('😀', 0)] (some "a\"\\\n\x01é") (some none),
   .poly [('"', 7)] (some "") (some (some 3))]
def recs : List Rec := shapes.flatMap fun s => [Except.ok true, .error "no"].map fun ok =>
  { n := 7, pos := by decide, shape := s, byte := 255, ok, stock := ((({} : Map String (Array Nat)).insert "b" #[]).insert "a" #[1, 2]) }

#guard recs.all fun r => ours r == theirs r
#guard recs.all fun r => match (Json.parse (theirs r) : Except String Rec) with | .ok a => theirs a == theirs r | .error _ => false
#guard (match (Json.parse (theirs1 {}) : Except String Empty1) with | .ok _ => theirs1 {} == "{}" | _ => false)

def err {α} (e : Except String α) : String := match e with | .ok _ => "ok" | .error e => e
def at_ (s : String) : String := err (Json.parse s : Except String Rec)
/-- A good one with a part changed. -/
def bad (a b : String) : String := at_ (((recs[2]?.map theirs).getD "").replace a b)
#guard bad "\"n\":\"7\"" "\"n\":\"7\"" == "ok"
#guard bad "\"n\":\"7\"" "\"n\":7" == "$.n: expected a Nat as a string of decimal digits, got the number 7"
#guard bad "\"n\":\"7\"" "\"n\":\"07\"" == "$.n: expected a Nat as a string of decimal digits, got the string \"07\""
#guard bad "\"n\":\"7\"" "\"n\":\"0\"" == "$: pos does not hold"
#guard bad "\"n\":\"7\"," "" == "$: missing field \"n\""
/-- A missing Option field decodes as none (as in Leanto/JsonDecode.field,
the evaluator's model) -- the generated decoders and `leanto eval` agree. -/
def polyRec : Rec := { recs[6]?.getD recs[0] with shape := .poly [] none none }
#guard (match (Json.parse ((theirs polyRec).replace "\"name\":null," "") : Except String Rec) with | .ok _ => true | .error _ => false)
#guard bad "\"n\":\"7\"," "\"n\":\"7\",\"more\":[{\"a\":[]},-0.5e-3]," == "ok"
#guard bad "\"n\":\"7\"," "\"n\":\"7\",\"more\":[-00]," == "$: not JSON: unexpected \"-00\""
#guard bad "\"255\"" "\"256\"" == "$.byte: 256 is out of range for UInt8"
#guard bad "\"red\"" "\"blue\"" == "$.shape.color: expected a constructor of Color (\"red\", \"darkBlue\"), got the string \"blue\""
#guard bad "\"circle\"" "\"square\"" == "$.shape.tag: expected a constructor of Shape (\"point\", \"circle\", \"poly\"), got the string \"square\""
#guard bad "[\"a\",[\"1\",\"2\"]]" "[\"a\",[\"1\",null]]" == "$.stock[0][1][1]: expected a Nat as a string of decimal digits, got null"
#guard bad "[\"a\",[\"1\",\"2\"]]" "[\"c\",[]]" == "$.stock[1]: keys must be strictly increasing: this key is not after the one before it"
#guard bad "{\"ok\":true}" "{\"ok\":true,\"error\":\"\"}" == "$.ok: expected an object {\"ok\": ...} or {\"error\": ...}, got an object"
#guard ["", "{", "[1,]", "[,1]", "{\"a\"}", "{\"a\":}", "{\"a\":1,}", "{1:2}", "[1 2]", "1 2", "}", "\"", "nul", "[1}", "{]", "01", "1.", ".5", "1e", "+1", "'a'", ":", "{\"a\":1 \"b\":2}", "{\"a\",1}"].all
  fun s => (at_ s).startsWith "$: not JSON: "
#guard ["1", "-0.5e+3", "[]", "{}", " [ ] ", "[[],{}]", "{\"\":{}}", "\"\"", "null", "[true,false]"].all fun s => !(at_ s).startsWith "$: not JSON: "
end Leanto.Small.JsonTest
