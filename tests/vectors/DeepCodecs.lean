import Leanto.Json
import Fixtures.Trees

/-! Ground truth for the JSON codecs on deep values (TS audit #9): Lean
builds a `Tree` nested through `List` (`Tree.path n`) and a `Chain` nested
through `Option` (`Chain.down n`) and writes them with `Leanto.EncodeJson`.
At depth 1,000 the case holds Lean's JSON (`"json"`); at 100,000, where the
text would be megabytes, its length in UTF-8 bytes and its 32-bit FNV-1a hash
(`"bytes"`, `"fnv1a"`). Each case is `{"kind", "args", ...}`, `kind` as in
codecs.json: tests/ts/codec.test.ts builds the same value and checks that the
codecs encode it to Lean's text and decode that text back. -/

open Lean Leanto

deriving instance EncodeJson for Fixtures.Trees.Tree, Fixtures.Trees.Chain

/-- FNV-1a (32 bits) of the UTF-8 bytes of `s`. -/
def fnv1a (s : String) : UInt32 :=
  s.toUTF8.foldl (fun h b => (h ^^^ b.toUInt32) * 16777619) 2166136261

def full [EncodeJson α] (kind : String) (n : Nat) (v : α) : Json :=
  Json.mkObj [("kind", .str kind), ("args", .arr #[.str (toString n)]), ("json", .str (encodeJson v))]

def hashed [EncodeJson α] (kind : String) (n : Nat) (v : α) : Json :=
  let s := encodeJson v
  Json.mkObj [("kind", .str kind), ("args", .arr #[.str (toString n)]),
    ("bytes", .num s.utf8ByteSize), ("fnv1a", .num (fnv1a s).toNat)]

def main : IO Unit :=
  IO.println (Json.arr #[
    full "trees.path" 1000 (Fixtures.Trees.Tree.path 1000),
    full "trees.chain" 1000 (Fixtures.Trees.Chain.down 1000),
    hashed "trees.path" 100000 (Fixtures.Trees.Tree.path 100000),
    hashed "trees.chain" 100000 (Fixtures.Trees.Chain.down 100000)]).pretty
