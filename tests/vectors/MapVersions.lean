import Lean.Data.Json
import Std.Data.HashMap

/-! Lean's results for the map-version tests (`map_versions` in each
language): a host keeps old versions of a `Std.HashMap` while it goes on
updating the newest. The runtimes keep versions as undo notes and cut the
line every 2n + 16 updates (v0.4 plan item 13, TS audit #5); these are the
entries every kept version must still read.

- `ops`: the updates, in order: `[k, v]` inserts `v` at `k`, `[k, null]`
  erases `k` (keys and values small naturals, as strings), applied to the empty map;
  `versions[i]` is the map after the first `i + 1` of them, sorted by key.
- `branches`: for every 100th version `i`, that version with `99 ↦ i`
  inserted: an update of an old version, after the newest moved on.
- `bump`: 10 keys bumped once (`kept`), then `bumps` more bumps of key
  `i % 10`; `final` is the newest version. -/

open Lean

abbrev M := Std.HashMap Nat Nat

/-- A number, as a string (every vector's convention). -/
def num (n : Nat) : Json := .str (toString n)

def entries (m : M) : Json :=
  Json.arr ((m.toList.toArray.qsort (fun a b => a.1 < b.1)).map fun (k, v) =>
    Json.arr #[num k, num v])

def op (i : Nat) : Nat × Option Nat :=
  let k := (i * 7) % 23
  if i % 5 == 4 then (k, none) else (k, some i)

def apply (m : M) : Nat × Option Nat → M
  | (k, some v) => m.insert k v
  | (k, none) => m.erase k

def bump (m : M) (k : Nat) : M := m.insert k (m.getD k 0 + 1)

def main : IO Unit := do
  let n := 1500
  let ops := (List.range n).map op
  let (_, vs) := ops.foldl (fun (m, acc) o => let m' := apply m o; (m', acc.push m')) (({} : M), #[])
  let branches := (List.range n).filter (· % 100 == 0) |>.map fun i =>
    Json.mkObj [("i", num i), ("entries", entries ((vs[i]!).insert 99 i))]
  let kept := (List.range 10).foldl bump ({} : M)
  let bumps := 200000
  let final := (List.range bumps).foldl (fun m i => bump m (i % 10)) kept
  IO.println <| Json.compress <| Json.mkObj [
    ("ops", Json.arr (ops.toArray.map fun (k, v) => Json.arr #[num k, match v with | some v => num v | none => Json.null])),
    ("versions", Json.arr (vs.map entries)),
    ("branches", Json.arr branches.toArray),
    ("bump", Json.mkObj [("bumps", num bumps), ("kept", entries kept), ("final", entries final)])]
