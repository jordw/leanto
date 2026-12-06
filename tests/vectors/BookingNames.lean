import Fixtures.BookingNames

/-! Lean's results of `Fixtures.BookingNames.step` on `events` (each step
from the slots the last successful one gave), as JSON in leanto's format,
and `width`, which tests/rb/booking_names_test.rb compares with the
generated Ruby's. -/

open Lean Leanto Fixtures.BookingNames

deriving instance EncodeJson for Slot
deriving instance EncodeJson for Event
deriving instance EncodeJson for Why

def main : IO Unit := do
  let mut slots : List Slot := []
  let mut out : Array Json := #[]
  for e in events do
    let r := step slots e
    let (ok, err) := match r with
      | .ok s => (some s, none)
      | .error w => (none, some w)
    out := out.push (Json.mkObj [("event", .str (encodeJson e)), ("slots", .str (encodeJson slots)),
      ("ok", match ok with | some s => .str (encodeJson s) | none => .null),
      ("error", match err with | some w => .str (encodeJson w) | none => .null)])
    if let some s := ok then slots := s
  let widths := slots.map fun s => Json.mkObj [("slot", .str (encodeJson s)), ("width", .str (toString (width s)))]
  IO.println (Json.mkObj [("steps", .arr out), ("widths", .arr widths.toArray)]).pretty
