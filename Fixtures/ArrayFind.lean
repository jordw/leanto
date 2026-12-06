import Leanto

/-! `Array.find?`, `findSome?`, `findRev?` and `findSomeRev?`, which the
library writes over `Id` monads: `find?` maps to the list search, the
others are redirected to plain loops (Leanto/Impl.lean). Once rejected
with "types as values (`Type u`) are not supported (the result of
`Id.instMonad`)" (the TypeScript sample's FRICTION.md #2).
tests/vectors/ArrayFind.lean has Lean's results of `summary`, computed
with the library's own functions; each language's `arrayfind` test
compares. -/

namespace Fixtures.ArrayFind

@[leanto] structure Rec where
  id : Nat
  name : String

/-- `"3,4,-,5"`: numbers, `-` for a missing one. -/
def parse (s : String) : Array (Option Nat) :=
  ((s.splitOn ",").filter (· != "")).toArray.map fun p => if p == "-" then none else p.toNat?

def showOpt : Option Nat → String
  | some n => toString n
  | none => "-"

def showOpt2 : Option (Option Nat) → String
  | some o => s!"some {showOpt o}"
  | none => "none"

/-- Every search on the array that `s` holds, with key `k`, as one line. -/
@[leanto] def summary (s : String) (k : Nat) : String :=
  let xs := parse s
  let ns := (xs.toList.filterMap id).toArray
  let recs := ns.map fun n => ({ id := n, name := s!"r{n}" } : Rec)
  let f1 := ns.find? (· == k)
  let f2 := ns.find? (· > k)
  let f3 := ns.findSome? fun n => if n % 2 == 0 then some (n / 2) else none
  let f4 := ns.findRev? (· < k)
  let f5 := ns.findSomeRev? fun n => if n > k then some (n * 10) else none
  -- nested `Option`s: `some none` stays apart from `none`
  let f6 := xs.find? (·.isNone)
  let f7 := xs.findSome? fun o => if o == some k then some o else none
  let f8 := xs.findRev? fun o => o.isNone || o == some k
  let f9 := (recs.find? (·.id == k)).map (·.name)
  let f10 := recs.findSome? fun r => if r.id > k then some r.name else none
  s!"{showOpt f1} {showOpt f2} {showOpt f3} {showOpt f4} {showOpt f5} {showOpt2 f6} {showOpt2 f7} {showOpt2 f8} {f9.getD "-"} {f10.getD "-"}"

/-- The cases `tests/vectors/ArrayFind.lean` runs. -/
def cases : List (String × Nat) :=
  [("", 0), ("3", 3), ("3", 4), ("1,2,3,4,5,6", 4), ("6,5,4,3,2,1", 4), ("-,2,-", 2),
   ("7,-,7,8", 7), ("10,11,12", 99), ("-", 0), ("2,4,6", 1)]

end Fixtures.ArrayFind
