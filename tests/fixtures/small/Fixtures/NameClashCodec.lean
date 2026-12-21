import Leanto
/-! A type `Foo` (codecs `encodeFoo`/`decodeFoo`) beside an exported root
`decode_foo`: Lean names differ, but per-language spellings collide
(Python/Ruby/Rust snake_case, Go/Java camelCase). Regression fixture:
generation must be refused (see `fixtures.sh`). -/
namespace Small.Fixtures.NameClashCodec
open Leanto (EncodeJson DecodeJson)

structure Foo where
  total : Nat
  deriving Repr, BEq, EncodeJson, DecodeJson

@[leanto] def totalFoo (f : Foo) : Nat := f.total

@[leanto] def mkFoo (n : Nat) : Foo := { total := n }

@[leanto] def decode_foo (s : String) : Nat := s.length + 1000

@[leanto] def encode_foo (n : Nat) : Nat := n + 2000

end Small.Fixtures.NameClashCodec
