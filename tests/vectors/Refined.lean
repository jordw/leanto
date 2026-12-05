import Leanto.Json
import Fixtures.Refined

/-! Conformance vectors for the decoders of refined types (`Fin n`,
`Vector α n`, subtypes, proof fields: `Fixtures.Refined`, audit finding H5).

Each case is JSON text a decoder of `type` is given, written by Lean from a
twin of the type with the refinements left out (`TableRaw`: `cells : Array
Nat`, `cursor : Nat`), so it can hold what no `Table` has. Lean builds the
real value from the twin where one exists (`Table.ofRaw?`), and then the
case has `ok`: the decoded value must encode back to the same text, and
`result` is Lean's result of a function on it (`atCursor`, …). Where none
exists, the case has `error`: the decoder's message, which names the first
failing check in the order the decoder makes them (fields in order; within
a field, a `Vector`'s size before its elements; then the constructor's
invariants in order), in leanto's wording (docs/limitations.md, "JSON
codecs"). -/

open Lean Leanto Fixtures.Refined

structure TableRaw where
  cells : Array Nat
  cursor : Nat
  deriving EncodeJson

structure GridRaw where
  picks : List Nat
  pair : Option (Array Nat)
  rows : Array (Array Nat)
  tagged : Nat × String
  deriving EncodeJson

structure PosRaw where
  n : Nat
  deriving EncodeJson

structure RangeRaw where
  lo : Nat
  hi : Nat
  deriving EncodeJson

structure CursorRaw where
  len : Nat
  pos : Nat
  deriving EncodeJson

structure EvensRaw where
  e : Nat
  deriving EncodeJson

inductive ShapeRaw where
  | circle (r : Nat)
  | rect (w h : Nat)
  | dot
  deriving EncodeJson

structure BoxRaw (α : Type) where
  v : α
  deriving EncodeJson

structure BoxesRaw where
  b : BoxRaw Nat
  bs : List (BoxRaw (Array String))
  deriving EncodeJson

deriving instance EncodeJson for Table, Pos, Grid, Range, Cursor, Evens, Shape, Box, Boxes

/-! The decoders' messages (leanto's wording). -/

def finErr (path : String) (v n : Nat) : String := s!"{path}: {v} is out of range for Fin {n}"
def sizeErr (path : String) (got n : Nat) : String :=
  s!"{path}: expected a Vector of {n} elements, got an array of {got}"
def violates (path field prop : String) : String := s!"{path}: violates {field} ({prop})"

/-- A `Fin n` from a `Nat`, or the decoder's error. -/
def fin (path : String) (n v : Nat) : Except String (Fin n) :=
  if h : v < n then .ok ⟨v, h⟩ else .error (finErr path v n)

/-- A `Vector α n` from an array, its elements by `f` (given their paths). -/
def vec (path : String) (n : Nat) (xs : Array β) (f : String → β → Except String α) :
    Except String (Vector α n) := do
  if xs.size = n then
    let ys ← xs.toList.zipIdx.mapM fun (x, i) => f s!"{path}[{i}]" x
    if h' : ys.toArray.size = n then return ⟨ys.toArray, h'⟩
    else throw "internal"
  else throw (sizeErr path xs.size n)

def Table.ofRaw? (r : TableRaw) : Except String Table := do
  let cells ← vec "$.cells" 3 r.cells fun _ x => .ok x
  let cursor ← fin "$.cursor" 3 r.cursor
  return ⟨cells, cursor⟩

def Grid.ofRaw? (r : GridRaw) : Except String Grid := do
  let picks ← r.picks.zipIdx.mapM fun (x, i) => fin s!"$.picks[{i}]" 4 x
  let pair ← match r.pair with
    | none => pure none
    | some p => some <$> vec "$.pair" 2 p fun path x => fin path 2 x
  let rows ← r.rows.toList.zipIdx.mapM fun (row, i) => vec s!"$.rows[{i}]" 2 row fun _ x => .ok x
  let t ← fin "$.tagged[0]" 3 r.tagged.1
  return { picks, pair, rows := rows.toArray, tagged := (t, r.tagged.2) }

def Pos.ofRaw? (r : PosRaw) : Except String Pos :=
  if h : r.n > 0 then .ok ⟨r.n, h⟩ else .error (violates "$" "pos" "n > 0")

def Range.ofRaw? (r : RangeRaw) : Except String Range :=
  if h : r.lo ≤ r.hi then .ok ⟨r.lo, r.hi, h⟩ else .error (violates "$" "ok" "lo ≤ hi")

def Cursor.ofRaw? (r : CursorRaw) : Except String Cursor :=
  if h : r.pos < r.len then .ok ⟨r.len, ⟨r.pos, h⟩⟩ else .error (violates "$" "pos" "↑pos < len")

def Evens.ofRaw? (r : EvensRaw) : Except String Evens :=
  if h : r.e % 2 = 0 then .ok ⟨⟨r.e, h⟩⟩ else .error (violates "$" "e" "e.val % 2 = 0")

def Shape.ofRaw? : ShapeRaw → Except String Shape
  | .circle r => if h : r > 0 then .ok (.circle r h) else .error (violates "$" "pos" "r > 0")
  | .rect w h => if p : w > h then .ok (.rect w h p) else .error (violates "$" "wide" "w > h")
  | .dot => .ok .dot

def Boxes.ofRaw? (r : BoxesRaw) : Except String Boxes := do
  let b ← fin "$.b.v" 5 r.b.v
  let bs ← r.bs.zipIdx.mapM fun (x, i) => do
    return (⟨← vec s!"$.bs[{i}].v" 1 x.v fun _ s => .ok s⟩ : Box (Vector String 1))
  return ⟨⟨b⟩, bs⟩

def nat (n : Nat) : Json := .str (toString n)

/-- The case of `raw`: its text, and Lean's verdict on it. -/
def case [EncodeJson ρ] [EncodeJson τ] (type : String) (raw : ρ) (ofRaw? : ρ → Except String τ)
    (result : τ → Json := fun _ => .null) : Json :=
  let json := encodeJson raw
  match ofRaw? raw with
  | .ok v =>
    -- the real value's encoding is the twin's: valid values keep their JSON shape
    if encodeJson v != json then panic! s!"{type}: {encodeJson v} is not {json}" else
    Json.mkObj [("type", .str type), ("json", .str json), ("ok", .bool true), ("result", result v)]
  | .error e => Json.mkObj [("type", .str type), ("json", .str json), ("error", .str e)]

def big : Nat := 2 ^ 70

def tables : List Json := Id.run do
  let mut out := []
  for k in [0, 1, 2, 3, 4] do
    for c in [0, 1, 2, 3, 7, big] do
      out := out ++ [case "Table" ({ cells := (Array.range k).map (10 * · + 10), cursor := c } : TableRaw)
        Table.ofRaw? (fun t => nat (atCursor t))]
  return out

def grids : List Json :=
  [{ picks := [0, 3, 1], pair := some #[1, 0], rows := #[#[1, 2], #[3, 4]], tagged := (2, "a") },
   { picks := [], pair := none, rows := #[], tagged := (0, "") },
   { picks := [0, 4], pair := none, rows := #[], tagged := (0, "") },
   { picks := [3], pair := some #[0], rows := #[], tagged := (0, "") },
   { picks := [3], pair := some #[0, 1, 1], rows := #[], tagged := (0, "") },
   { picks := [3], pair := some #[1, 2], rows := #[], tagged := (0, "") },
   { picks := [3], pair := some #[1, 1], rows := #[#[1, 2], #[3]], tagged := (0, "") },
   { picks := [3], pair := some #[1, 1], rows := #[#[1, 2]], tagged := (3, "x") },
   ({ picks := [9], pair := some #[7], rows := #[#[]], tagged := (5, "x") } : GridRaw)].map
    (case "Grid" · Grid.ofRaw?)

def poss : List Json :=
  [0, 1, 2, big].map fun n => case "Pos" ({ n } : PosRaw) Pos.ofRaw? (fun p => .bool (posFact p))

def ranges : List Json :=
  [(0, 0), (0, 5), (5, 0), (3, 4), (4, 3), (big, big + 1), (big + 1, big)].map fun (lo, hi) =>
    case "Range" ({ lo, hi } : RangeRaw) Range.ofRaw? (fun r => nat r.width)

def cursors : List Json :=
  [(0, 0), (1, 0), (3, 2), (3, 3), (4, 3), (2, 5)].map fun (len, pos) =>
    case "Cursor" ({ len, pos } : CursorRaw) Cursor.ofRaw? (fun c => nat (c.at [10, 20, 30, 40]))

def evens : List Json :=
  [0, 1, 2, 7, big, big + 1].map fun e => case "Evens" ({ e } : EvensRaw) Evens.ofRaw?

def shapes : List Json :=
  [ShapeRaw.circle 0, .circle 2, .rect 3 2, .rect 2 3, .rect 2 2, .dot].map fun s =>
    case "Shape" s Shape.ofRaw? (fun s => nat s.area)

def boxes : List Json :=
  [({ b := ⟨4⟩, bs := [⟨#["a"]⟩, ⟨#["b"]⟩] } : BoxesRaw), { b := ⟨5⟩, bs := [] },
   { b := ⟨0⟩, bs := [⟨#["a"]⟩, ⟨#["b", "c"]⟩] }, { b := ⟨0⟩, bs := [⟨#[]⟩] }].map
    (case "Boxes" · Boxes.ofRaw?)

def main : IO Unit :=
  IO.println (Json.arr (tables ++ grids ++ poss ++ ranges ++ cursors ++ evens ++ shapes ++ boxes).toArray).pretty
