import Leanto.Json
import Fixtures.CtorNames

/-! Lean's answers for Fixtures/CtorNames.lean, one case per line:
`{"call", "result"}`, the result as Lean's JSON (`Leanto.EncodeJson`).
tests/py/ctor_names_test.py replays them. -/

open Lean Leanto Fixtures.CtorNames

deriving instance EncodeJson for Phase, Outcome, Shape, Item

def items : List Item := [⟨1, "a"⟩, ⟨2, "b"⟩, ⟨1, "c"⟩, ⟨3, "a"⟩]

def main : IO Unit := do
  let cases : List (String × String) := [
    ("describe requested 7", encodeJson (describe (.requested 7))),
    ("describe rejected full", encodeJson (describe (.rejected "full"))),
    ("phaseOf requested 7", encodeJson (phaseOf (.requested 7))),
    ("phaseOf rejected full", encodeJson (phaseOf (.rejected "full"))),
    ("area circle 2", encodeJson (area (.circle 2))),
    ("area dot", encodeJson (area .dot)),
    ("others items 1", encodeJson (others items 1)),
    ("others items 4", encodeJson (others items 4)),
    ("withoutName items a", encodeJson (withoutName items "a")),
    ("addAll 1 2 3 10", encodeJson (addAll [1, 2, 3] 10))]
  let lines := cases.map fun (c, r) => (Json.mkObj [("call", .str c), ("result", .str r)]).compress
  IO.println ("[\n" ++ ",\n".intercalate lines ++ "\n]")
