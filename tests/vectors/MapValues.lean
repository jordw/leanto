import Lean.Data.Json
import Fixtures.MapValues

/-! Conformance vectors for arrays held in `HashMap` values
(`Fixtures.MapValues`): for each sequence of events, Lean's rooms after
`step` folded over it; the logs `bookPeek` hands out and the maps
`bookKeep` hands out on the way (each must stay as Lean says while later
calls run). An event is `[tag, k, j, x]`, as `mkEv` takes it: `0` book,
`1` copy to, `2` twin. -/

open Lean Fixtures.MapValues

def num (n : Nat) : Json := .str (toString n)

def dumpJ (s : State) : Json :=
  .arr ((dump s).map fun (k, xs) => Json.arr #[num k, .arr (xs.map num).toArray]).toArray

def evJ : Ev → Json
  | .book k x => .arr #[num 0, num k, num 0, num x]
  | .copyTo k j x => .arr #[num 1, num k, num j, num x]
  | .twin k j => .arr #[num 2, num k, num j, num 0]

/-- The `book` events' rooms and guests. -/
def books (es : List Ev) : List (Nat × Nat) := es.filterMap fun
  | .book k x => some (k, x)
  | _ => none

def case (es : List Ev) : Json :=
  let (p, peeks) := (books es).foldl (fun (s, acc) (k, x) =>
    let (s', l) := bookPeek s k x; (s', acc.push (.arr (l.map num)))) (init, #[])
  let (q, keeps) := (books es).foldl (fun (s, acc) (k, x) =>
    let (s', m) := bookKeep s k x; (s', acc.push (dumpJ { rooms := m, n := 0 }))) (init, #[])
  Json.mkObj [
    ("events", .arr (es.map evJ).toArray),
    ("rooms", dumpJ (run init es)), ("n", num (run init es).n),
    ("peek", dumpJ p), ("peeks", .arr peeks),
    ("keep", dumpJ q), ("keeps", .arr keeps)]

def events : List (List Ev) :=
  [[], [.book 1 5], [.book 1 5, .book 1 6, .book 2 7, .book 1 8],
   [.book 1 5, .copyTo 1 2 6, .book 1 7, .book 2 8, .copyTo 3 1 9],
   [.twin 1 2, .book 1 5, .book 2 6, .book 1 7],
   [.book 1 1, .twin 2 3, .copyTo 2 4 9, .book 3 2, .book 4 3, .book 2 4],
   (List.range 30).map fun i => if i % 7 == 3 then .copyTo (i % 4) ((i + 1) % 4) i
     else if i % 11 == 5 then .twin (i % 4) ((i + 2) % 4) else .book (i % 4) i]

def main : IO Unit :=
  IO.println ("[\n" ++ ",\n".intercalate (events.map fun es => (case es).compress) ++ "\n]")
