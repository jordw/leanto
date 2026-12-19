import Leanto
/-! Boundary mirrors of multi-constructor inductives: one constructor
holding an option of a list, one plain, one holding a record with a
list field. Plus an exported function calling another exported
function with a mirrored parameter. -/
namespace Small.Fixtures.Unions
open Leanto (EncodeJson DecodeJson)

structure Inner where
  tags : List String
  n : Nat
  deriving Repr, BEq, DecidableEq, EncodeJson, DecodeJson

inductive Cmd where
  | login (sessions : Option (List String))
  | ping
  | store (inner : Inner)
  deriving Repr, BEq, DecidableEq, EncodeJson, DecodeJson

@[leanto] def cmdSize : Cmd → Nat
  | .login none => 0
  | .login (some ss) => ss.length
  | .ping => 1
  | .store i => i.tags.length + i.n

@[leanto] def cmdOf (n : Nat) : Cmd :=
  if n == 0 then .ping else .login (some ["a", "b"])

@[leanto] def innerOf (tags : List String) (n : Nat) : Inner := { tags, n }

@[leanto] def wrapCmd (i : Inner) : Cmd := .store i

@[leanto] def cmdTotal (c : Cmd) : Nat :=
  cmdSize c + cmdSize (.store { tags := ["x"], n := 2 })

end Small.Fixtures.Unions
