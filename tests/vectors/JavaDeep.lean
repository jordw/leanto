import Leanto.Json
import Fixtures.Trees

/-! Ground truth for Java's JSON codecs just inside their default nesting
limit (100,000 arrays and objects, docs/limitations.md): a `Chain` of
99,999 links (`Chain.down 99998`, 99,999 nested objects) and a `Tree` path
(`Tree.path 49998`, 99,998 nested arrays and objects), as
tests/vectors/DeepCodecs.lean writes them (UTF-8 length and FNV-1a hash of
Lean's text). tests/java/DeepValuesTest.java encodes the same values to
Lean's text and decodes it back; deepcodecs.json's 100,000 cases nest
deeper than the limit, so Java refuses to encode them. -/

open Lean Leanto

deriving instance EncodeJson for Fixtures.Trees.Tree, Fixtures.Trees.Chain

/-- FNV-1a (32 bits) of the UTF-8 bytes of `s`. -/
def fnv1a (s : String) : UInt32 :=
  s.toUTF8.foldl (fun h b => (h ^^^ b.toUInt32) * 16777619) 2166136261

def hashed [EncodeJson α] (kind : String) (n : Nat) (v : α) : Json :=
  let s := encodeJson v
  Json.mkObj [("kind", .str kind), ("args", .arr #[.str (toString n)]),
    ("bytes", .num s.utf8ByteSize), ("fnv1a", .num (fnv1a s).toNat)]

def main : IO Unit :=
  IO.println (Json.arr #[
    hashed "trees.chain" 99998 (Fixtures.Trees.Chain.down 99998),
    hashed "trees.path" 49998 (Fixtures.Trees.Tree.path 49998)]).pretty
