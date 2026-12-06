import Leanto.Json
import Fixtures.DeepValues

/-! Conformance vectors for `Fixtures.DeepValues`: Lean compares values a
million levels deep (`n`), and encodes them, and compares the mutual
`Ping`, `m` levels deep (`lean --run` interprets these, and runs out of
stack at a million). JSON text
that long is given by its length in UTF-8 bytes and its 32-bit FNV-1a hash
(as in tests/vectors/DeepCodecs.lean). tests/rs/tests/deep_values.rs builds
the same values. -/

open Lean Leanto Fixtures.DeepValues

deriving instance EncodeJson for Nest, Ping, Pong

/-- FNV-1a (32 bits) of the UTF-8 bytes of `s`. -/
def fnv1a (s : String) : UInt32 :=
  s.toUTF8.foldl (fun h b => (h ^^^ b.toUInt32) * 16777619) 2166136261

def ordStr : Ordering → String
  | .lt => "lt" | .eq => "eq" | .gt => "gt"

def text [EncodeJson α] (v : α) : Json :=
  let s := encodeJson v
  Json.mkObj [("bytes", .num s.utf8ByteSize), ("fnv1a", .num (fnv1a s).toNat)]

def main : IO Unit := do
  let n := 1000000
  let m := 100000
  let a := Nest.build n
  let b := Nest.build n
  let c := Nest.buildOff n
  IO.println <| Json.pretty <| Json.mkObj [
    ("n", toJson n),
    ("m", toJson m),
    ("nest", Json.mkObj [
      ("length", toJson a.length),
      ("eqSame", toJson (a == b)),
      ("eqOff", toJson (a == c)),
      ("cmpSame", .str (ordStr (compare a b))),
      ("cmpOff", .str (ordStr (compare a c))),
      ("cmpOffRev", .str (ordStr (compare c a))),
      ("json", text (Nest.build m)),
      ("small", .str (encodeJson (Nest.build 3)))]),
    ("ping", Json.mkObj [
      ("eqSame", toJson (Ping.build m == Ping.build m)),
      ("eqShorter", toJson (Ping.build m == Ping.build (m - 1))),
      ("json", text (Ping.build m))])]
