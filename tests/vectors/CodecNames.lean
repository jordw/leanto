import Leanto.Json
import Fixtures.CodecNames

/-! Lean's JSON encoding (`Leanto.EncodeJson`) of `Fixtures.CodecNames.samples k`,
whose fields are named as the generated codecs' own variables. Each case is
`{"k", "frame", "wrap"}`, one per line: tests/rs/tests/codec_names.rs
decodes and encodes them. -/

open Lean Leanto Fixtures.CodecNames

deriving instance EncodeJson for Sink, Frame, Wrap

def main : IO Unit := do
  let cases := [0, 1, 2, 5].map fun k =>
    let (f, w) := samples k
    Json.mkObj [("k", .str (toString k)), ("frame", .str (encodeJson f)), ("wrap", .str (encodeJson w))]
  IO.println ("[\n" ++ ",\n".intercalate (cases.map (·.compress)) ++ "\n]")
