import Leanto.Json
import Fixtures.InhabitedDefault

/-! Lean's `default` of each type of `Fixtures.InhabitedDefault`, in the
generated codecs' JSON (`Leanto.EncodeJson`): tests/rs/tests/inhabited_default.rs
checks that Rust's `Default` encodes to the same text. -/

open Lean Leanto
open Fixtures.InhabitedDefault (Room Status Derived Mode)

deriving instance EncodeJson for Fixtures.InhabitedDefault.Room, Fixtures.InhabitedDefault.Status,
  Fixtures.InhabitedDefault.Derived, Fixtures.InhabitedDefault.Literal, Fixtures.InhabitedDefault.Mode

def main : IO Unit := do
  IO.println <| Json.pretty <| Json.mkObj [
    ("derived", .str (encodeJson (default : Derived))),
    ("literal", .str (encodeJson (default : Fixtures.InhabitedDefault.Literal))),
    ("mode", .str (encodeJson (default : Mode))),
    ("room", .str (encodeJson (default : Room))),
    ("status", .str (encodeJson (default : Status)))]
