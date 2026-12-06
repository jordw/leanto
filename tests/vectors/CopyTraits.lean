import Fixtures.CopyTraits

/-! Conformance vectors for `Fixtures.CopyTraits`: Lean's `==` on the slots
of the fixture, by index (tests/rs/tests/copy_traits.rs). -/

open Lean Fixtures.CopyTraits

def main : IO Unit :=
  IO.println <| Json.pretty <| Json.mkObj [
    ("eq", .arr (slots.toArray.map fun a => .arr (slots.toArray.map fun b => .bool (a == b))))]
