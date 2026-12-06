import Leanto

/-! `Nat53` and `Int53` as the keys of maps and sets, and printed: the ids,
counts and times docs/guide.md now recommends them for (the TypeScript
sample's FRICTION.md #3). Their `Hashable`, `ToString`, `Repr` and `Ord`
instances are Leanto/Bounded.lean's; leanto keys native maps by them.
tests/vectors/Nat53Keys.lean has Lean's results; each language's
`nat53keys` test compares. -/

namespace Fixtures.Nat53Keys

open Leanto

@[leanto] structure Store where
  counts : Std.HashMap Nat53 Nat53
  seen : Std.HashSet (Int53 × String)

/-- `"3,1,3"`: the ids. -/
def parse (s : String) : List Nat53 :=
  (s.splitOn ",").filterMap fun p => p.toNat?.map Nat53.ofNat

@[leanto] def build (s : String) : Store :=
  let ids := parse s
  { counts := ids.foldl (fun m i => m.insert i (m.getD i 0 + 1)) {},
    seen := ids.foldl (fun t i => t.insert (i.toInt53 - 5, s!"id{i}")) {} }

@[leanto] def query (st : Store) (k : Nat53) : String :=
  s!"{st.counts.size} {st.counts.getD k 0} {st.counts.contains k} {st.seen.contains (k.toInt53 - 5, s!"id{k}")} {st.seen.size} {(st.counts.erase k).size} {((st.counts[k]?).map (· * 2)).getD 99}"

@[leanto] def summary (s : String) (k : Nat53) : String := query (build s) k

/-- The cases tests/vectors/Nat53Keys.lean runs. -/
def cases : List (String × Nat) :=
  [("", 0), ("3", 3), ("3,1,3", 3), ("3,1,3", 1), ("3,1,3", 2), ("9007199254740991,0", 9007199254740991),
   ("1,2,3,4,5,6,7,8,9,10,1,1", 1), ("4,5", 0)]

end Fixtures.Nat53Keys
