import Fixtures.UserInstances
import Std.Data.HashSet

/-! Conformance vectors for `Fixtures.UserInstances`: Lean's own `==`,
`compare`, stable sort and `HashSet` size on each sample list of the
fixture, by index into the list (tests/rs/tests/user_instances.rs checks the
Rust traits against them). -/

open Lean Fixtures.UserInstances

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

def distinct [BEq α] [Hashable α] (xs : List α) : Json :=
  toJson (Std.HashSet.ofList xs).size

/-- Not in the fixture: Python's generated list of enum literals does not
type-check (pyright reads `"red"` as a `str`). -/
def colors : List Color := [.red, .crimson, .blue, .red]

def main : IO Unit := do
  let c : Cfg := default
  IO.println <| Json.pretty <| Json.mkObj [
    ("keys", Json.mkObj [("eq", eqs keys), ("distinct", distinct keys)]),
    ("revs", Json.mkObj [("eq", eqs revs), ("cmp", cmps revs), ("sorted", sorted revs), ("distinct", distinct revs)]),
    ("tasks", Json.mkObj [("eq", eqs tasks), ("cmp", cmps tasks), ("sorted", sorted tasks), ("distinct", distinct tasks)]),
    ("shapes", Json.mkObj [("eq", eqs shapes), ("cmp", cmps shapes), ("sorted", sorted shapes), ("distinct", distinct shapes)]),
    ("colors", Json.mkObj [("eq", eqs colors), ("distinct", distinct colors)]),
    ("cfgDefault", Json.mkObj [("retries", toJson c.retries), ("name", toJson c.name)])]
