import Leanto

/-! `xs[i]?` on a `List` (`List.get?Internal`), which the library defines
by walking the list: translated as written it was a loop counting `i` down
with a big-integer subtraction per element (the Java sample's FRICTION.md
#9). It is now an index into the array that holds the list (Leanto/Impl.lean,
`listGet?`). tests/vectors/ListGet.lean has Lean's results of `summary`,
computed with the library's own `xs[i]?`; each language's `listget` test
compares. -/

namespace Fixtures.ListGet

@[leanto] structure Rec where
  id : Nat
  name : String

/-- `"3,4,-,5"`: numbers, `-` for a missing one. -/
def parse (s : String) : List (Option Nat) :=
  ((s.splitOn ",").filter (· != "")).map fun p => if p == "-" then none else p.toNat?

def showOpt : Option Nat → String
  | some n => toString n
  | none => "-"

def showOpt2 : Option (Option Nat) → String
  | some o => s!"some {showOpt o}"
  | none => "none"

/-- Every lookup on the list that `s` holds, at index `k` and around it, as one line. -/
@[leanto] def summary (s : String) (k : Nat) : String :=
  let xs := parse s
  let ns := xs.filterMap id
  let recs := ns.map fun n => ({ id := n, name := s!"r{n}" } : Rec)
  let g1 := ns[k]?
  let g2 := ns[k + 1]?
  let g3 := ns[k - 1]?
  -- nested `Option`s: `some none` stays apart from `none`
  let g4 := xs[k]?
  let g5 := (recs[k]?).map (·.name)
  -- the index of a search, as the booking sample's `bs[i]?`
  let g6 := match ns.findIdx? (· == k) with
    | some i => ns[i]?
    | none => none
  let g7 := (List.range (ns.length + 1)).map fun i => showOpt ns[i]?
  s!"{showOpt g1} {showOpt g2} {showOpt g3} {showOpt2 g4} {g5.getD "-"} {showOpt g6} {",".intercalate g7}"

/-- The cases `tests/vectors/ListGet.lean` runs. -/
def cases : List (String × Nat) :=
  [("", 0), ("3", 0), ("3", 1), ("1,2,3,4,5,6", 4), ("6,5,4,3,2,1", 5), ("-,2,-", 2),
   ("7,-,7,8", 0), ("10,11,12", 99), ("-", 0), ("2,4,6", 2), ("0,1,2,3,4,5,6,7,8,9,10,11,12", 12)]

end Fixtures.ListGet
