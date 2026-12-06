import Fixtures.LeanCompare

/-! Conformance vectors for `Fixtures.LeanCompare`: Lean's own `==`,
`compare` and stable sort on each sample list of the fixture, by index into
the list (tests/rs/tests/lean_compare.rs checks Rust's `Ord`, where there is
one, and `lean_compare` against them). -/

open Lean Fixtures.LeanCompare

def ordStr : Ordering → String
  | .lt => "lt" | .eq => "eq" | .gt => "gt"

def eqs [BEq α] (xs : List α) : Json :=
  .arr (xs.toArray.map fun a => .arr (xs.toArray.map fun b => .bool (a == b)))

def cmps [Ord α] (xs : List α) : Json :=
  .arr (xs.toArray.map fun a => .arr (xs.toArray.map fun b => .str (ordStr (compare a b))))

/-- The indices of `xs` in Lean's stable order (`List.mergeSort`). -/
def sorted [Ord α] (xs : List α) : Json :=
  let ix := (List.range xs.length).zip xs
  .arr ((ix.mergeSort fun a b => compare a.2 b.2 != .gt).toArray.map fun (i, _) => toJson i)

def cases [BEq α] [Ord α] (xs : List α) : Json :=
  Json.mkObj [("eq", eqs xs), ("cmp", cmps xs), ("sorted", sorted xs)]

def main : IO Unit :=
  IO.println <| Json.pretty <| Json.mkObj [
    ("scores", cases scores), ("jobs", cases jobs), ("tags", cases tags)]
