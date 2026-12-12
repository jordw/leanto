import Leanto

/-! Types for the API JSON codec (docs/proposals/api-json.md): every kind of
field the API encoding writes differently (UInt8/16/32, Nat53/Int53, a
string-keyed map as an object) and the ones it does not (Nat, maps keyed by
other types, pairs, options, enums), inside each other.
tests/vectors/ApiCodecs.lean writes the Lean values and the decoder cases;
generated with `--json api` in every language. -/

namespace Fixtures.ApiJson

@[leanto] structure Bytes where
  a : UInt8
  b : UInt16
  c : UInt32
  deriving Repr

@[leanto] structure Counts where
  n : Leanto.Nat53
  i : Leanto.Int53
  deriving Repr

@[leanto] structure Dict where
  m : Std.HashMap String UInt8
  deriving Repr

/-- A set of strings: an array in the API encoding, as in the canonical one. -/
@[leanto] structure Labels where
  s : Std.HashSet String
  deriving Repr

@[leanto] inductive Level where
  | low | high
  deriving Repr

@[leanto] structure Stock where
  sku : String
  qty : UInt8
  total : Leanto.Nat53
  wide : UInt32
  big : Nat
  tags : Std.HashMap String Nat
  byId : Std.HashMap Nat UInt16
  levels : Std.TreeMap String UInt8
  note : Option String
  lvl : Level
  deriving Repr

@[leanto] inductive Event where
  | added (item : Stock)
  | bumped (amount : UInt8)
  | gone
  deriving Repr

@[leanto] structure Mixed where
  pair : UInt8 × Leanto.Nat53
  res : Except String UInt16
  opt : Option UInt8
  units : Option Unit
  list : Array UInt32
  deriving Repr

end Fixtures.ApiJson
