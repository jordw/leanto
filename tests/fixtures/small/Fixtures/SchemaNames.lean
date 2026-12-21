import Leanto
/-! Names that target languages rename: a type called what Ruby calls its
own (`Range`), fields called what Python and Rust reserve (`match`,
`type`), and a parameter called what several languages reserve (`range`).
For `tests/genout/schema.sh`: the schema's names must be the renamed ones
the generated code actually uses. -/
namespace Small.Fixtures.SchemaNames
open Leanto (EncodeJson DecodeJson)

structure Range where
  «match» : Nat
  «type» : String
  value : Nat
  deriving Repr, BEq, EncodeJson, DecodeJson

@[leanto] def bumpRange (range : Nat) (x : Range) : Range :=
  { x with value := x.value + range }

@[leanto] def textLen (text : String) : Nat := text.length

end Small.Fixtures.SchemaNames
