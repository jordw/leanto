import Leanto

/-!
# `Leanto.DecodeJson` (bin/test runs this file; a failing `#guard` fails it)

`decodeJson` reads back exactly what `encodeJson` writes, for every kind of
type the encoding covers, and rejects malformed input with the JSON path of
the first bad value, in the generated decoders' words.
-/

open Leanto

namespace DecodeTest

structure Item where
  sku : String
  qty : Nat
  tag : String
  deriving Repr, BEq, EncodeJson, DecodeJson

inductive Color | red | green
  deriving Repr, BEq, EncodeJson, DecodeJson

inductive Shape where
  | circle (r : Nat)
  | rect (w h : Int) (label : Option String)
  | dot
  deriving Repr, BEq, EncodeJson, DecodeJson

structure Box (α : Type) where
  val : α
  more : List α
  deriving Repr, BEq, EncodeJson, DecodeJson

inductive Tree where
  | leaf
  | node (kids : List Tree) (v : Int)
  deriving Repr, BEq, EncodeJson, DecodeJson

mutual
inductive Expr where
  | lit (n : Nat)
  | block (s : List Stmt)
  deriving Repr, BEq
inductive Stmt where
  | eval (e : Expr)
  deriving Repr, BEq
end
deriving instance EncodeJson, DecodeJson for Expr, Stmt

instance [BEq ε] [BEq α] : BEq (Except ε α) where
  beq | .ok a, .ok b => a == b | .error a, .error b => a == b | _, _ => false

def roundTrips [EncodeJson α] [DecodeJson α] [BEq α] (v : α) : Bool :=
  match decodeJsonText (α := α) (encodeJson v) with
  | .ok w => w == v
  | .error _ => false

def err (r : Except String α) : String := match r with | .error e => e | .ok _ => "ok"

#guard roundTrips ({ sku := "a\"b\n", qty := 2 ^ 70, tag := "t" } : Item)
#guard roundTrips Color.green
#guard roundTrips (Shape.rect (-3) 4 (some "é𝄞")) && roundTrips (Shape.rect 0 0 none) && roundTrips Shape.dot
#guard roundTrips ({ val := Shape.circle 1, more := [.dot] } : Box Shape)
#guard roundTrips (Tree.node [.leaf, .node [] (-3)] 5)
#guard roundTrips (Expr.block [.eval (.lit 1), .eval (.block [])])
#guard roundTrips (some (some (none : Option Nat))) && roundTrips (some (some (some 3) : Option (Option Nat)))
#guard roundTrips (some () : Option Unit)
#guard roundTrips ([(1, "a"), (2, "b")] : List (Nat × String))
#guard roundTrips (#[.ok 1, .error "no"] : Array (Except String Nat))
#guard roundTrips ((255 : UInt8), (65535 : UInt16), (0 : UInt64), 'x')
#guard roundTrips (Std.HashMap.ofList [(3, "c"), (1, "a")] : Std.HashMap Nat String).toList
#guard (decodeJsonText "[[\"1\",\"a\"],[\"3\",\"c\"]]" : Except String (Std.HashMap Nat String)).toOption.map (·.size) == some 2
#guard (decodeJsonText "[\"2\",\"1\"]" : Except String (Std.HashSet Nat)).toOption.map (·.contains 2) == some true

-- the generated decoders' errors, with the JSON path
#guard err (decodeJsonText "{\"sku\":\"a\",\"qty\":3,\"tag_\":\"t\"}" : Except String Item) ==
  "$.qty: expected a Nat as a string of decimal digits, got the number 3"
#guard err (decodeJsonText "{\"sku\":\"a\",\"qty\":\"03\",\"tag_\":\"t\"}" : Except String Item) ==
  "$.qty: expected a Nat as a string of decimal digits, got the string \"03\""
#guard err (decodeJsonText "{\"sku\":\"a\",\"qty\":\"3\"}" : Except String Item) == "$: missing field \"tag_\""
#guard err (decodeJsonText "\"blue\"" : Except String Color) ==
  "$: expected a constructor of Color (\"red\", \"green\"), got the string \"blue\""
#guard err (decodeJsonText "{\"tag\":\"sq\"}" : Except String Shape) ==
  "$.tag: expected a constructor of Shape (\"circle\", \"rect\", \"dot\"), got the string \"sq\""
#guard err (decodeJsonText "{\"r\":\"1\"}" : Except String Shape) ==
  "$.tag: expected a constructor of Shape (\"circle\", \"rect\", \"dot\"), got nothing"
#guard err (decodeJsonText "{\"tag\":\"rect\",\"w\":\"-0\",\"h\":\"1\",\"label\":null}" : Except String Shape) ==
  "$.w: expected an Int as a string of decimal digits, got the string \"-0\""
#guard err (decodeJsonText "{\"val\":\"1\",\"more\":[\"2\",true]}" : Except String (Box Nat)) ==
  "$.more[1]: expected a Nat as a string of decimal digits, got the boolean true"
#guard err (decodeJsonText "\"256\"" : Except String UInt8) == "$: expected a UInt8, got 256"
#guard err (decodeJsonText "[\"1\",\"1\"]" : Except String (Std.HashSet Nat)) == "$[1]: duplicate element"
#guard err (decodeJsonText "{\"some\":null}" : Except String (Option (Option Nat))) == "ok"
#guard err (decodeJsonText "{\"x\":1" : Except String Item) |>.startsWith "$: not JSON"
-- an `Option` field may be left out; any other field may not
#guard (decodeJsonText "{\"tag\":\"rect\",\"w\":\"1\",\"h\":\"2\"}" : Except String Shape) == .ok (.rect 1 2 none)

end DecodeTest
