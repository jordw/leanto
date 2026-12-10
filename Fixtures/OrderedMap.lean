import Leanto
import Std.Data.TreeMap
import Std.Data.TreeSet

/-! `Std.TreeMap` and `Std.TreeSet`, the ordered maps (docs/design.md §3.3.1):
every operation of the v1 subset, on each key type it supports, with the edge
cases that an order or a representation can get wrong: an empty map, a
duplicate insert, an erase of a missing key, non-ASCII and prefix strings,
negative `Int` keys, keys past 2^64, unsigned keys above 2^63, and an
iteration after interleaved inserts and erases. Replayed by every language
(`Fixtures/Replay/OrderedMap.lean`): each expected value is Lean's own. -/

namespace Fixtures.OrderedMap

open Std

-- ## Building and listing: `ofList`, `insert`, `erase`, `toList`

@[leanto] def fromPairs (xs : List (Nat × String)) : TreeMap Nat String :=
  xs.foldl (fun m (k, v) => m.insert k v) ∅

/-- `ofList` keeps the last value of a repeated key. -/
@[leanto] def ofPairs (xs : List (Nat × String)) : List (Nat × String) :=
  (TreeMap.ofList xs).toList

@[leanto] def listed (xs : List (Nat × String)) : List (Nat × String) :=
  (fromPairs xs).toList

/-- The empty map: nothing to list, size 0, empty. -/
@[leanto] def emptyFacts (u : Nat) : Nat × Bool × List Nat :=
  let m : TreeMap Nat String := ∅
  (m.size + u, m.isEmpty, m.keys)

/-- Erasing a missing key changes nothing; erasing a present one removes it. -/
@[leanto] def eraseKey (xs : List (Nat × String)) (k : Nat) : List (Nat × String) :=
  ((fromPairs xs).erase k).toList

/-- Interleaved inserts and erases: the iteration order is the key order at the end. -/
@[leanto] def churn (n : Nat) : List Nat × Nat :=
  let m := (List.range n).foldl (fun m i => m.insert ((i * 7) % 13) i) (∅ : TreeMap Nat Nat)
  let m := (List.range 13).foldl (fun m i => if i % 3 == 0 then m.erase i else m) m
  let m := m.insert 40 1 |>.insert 2 9
  (m.keys, m.size)

-- ## Lookups: `get?`, `m[k]?`, `getD`, `contains`, `∈`

@[leanto] def lookups (xs : List (Nat × String)) (k : Nat) : Option String × Option String × String × Bool × Bool :=
  let m := fromPairs xs
  (m.get? k, m[k]?, m.getD k "none", m.contains k, decide (k ∈ m))

-- ## Folds, extremes, filters, predicates

@[leanto] def sumWeighted (xs : List (Nat × Nat)) : Nat :=
  let m : TreeMap Nat Nat := xs.foldl (fun m (k, v) => m.insert k v) ∅
  m.foldl (fun acc k v => acc + k * 10 + v) 0

@[leanto] def valuesOf (xs : List (Nat × String)) : List String := (fromPairs xs).values

@[leanto] def extremes (xs : List (Nat × String)) : Option Nat × Option Nat :=
  let m := fromPairs xs
  (m.minKey?, m.maxKey?)

@[leanto] def evens (xs : List (Nat × String)) : List (Nat × String) :=
  ((fromPairs xs).filter fun k _ => k % 2 == 0).toList

@[leanto] def allSmall (xs : List (Nat × String)) : Bool × Bool :=
  let m := fromPairs xs
  (m.all fun k _ => k < 100, m.any fun k _ => k > 50)

-- ## `for` loops over entries, in key order

@[leanto, leanto_cost_lint "joins a map's entries for display in tests; entry counts are small"] def joinedEntries (xs : List (Nat × String)) : String := Id.run do
  let mut out := ""
  for (k, v) in fromPairs xs do
    out := out ++ toString k ++ "=" ++ v ++ ";"
  return out

-- ## Keys of each supported type

@[leanto] def strKeys (xs : List String) : List String :=
  let m : TreeMap String Nat := xs.foldl (fun m s => m.insert s s.length) ∅
  m.keys

@[leanto] def intKeys (xs : List Int) : List Int :=
  let m : TreeMap Int Nat := xs.foldl (fun m k => m.insert k 0) ∅
  m.keys

@[leanto] def bigKeys (xs : List Nat) : List Nat :=
  let m : TreeMap Nat Nat := xs.foldl (fun m k => m.insert k (k % 7)) ∅
  m.keys

@[leanto] def boolKeys (xs : List Bool) : List (Bool × Nat) :=
  let m : TreeMap Bool Nat := xs.foldl (fun m k => m.insert k (if k then 1 else 0)) ∅
  m.toList

@[leanto] def u64Keys (xs : List UInt64) : List UInt64 :=
  let s : TreeSet UInt64 := xs.foldl (fun s k => s.insert k) ∅
  s.toList

@[leanto] def u8Keys (xs : List UInt8) : List UInt8 :=
  let s : TreeSet UInt8 := xs.foldl (fun s k => s.insert k) ∅
  s.toList

@[leanto] def charKeys (xs : List Char) : List Char :=
  let m : TreeMap Char Nat := xs.foldl (fun m c => m.insert c c.toNat) ∅
  m.keys

-- ## `TreeSet`: the same operations on a set of keys

@[leanto] def setOf (xs : List Nat) : List Nat := (TreeSet.ofList xs).toList

@[leanto] def setChurn (xs : List Int) : List Int × Nat × Bool × Bool :=
  let s := xs.foldl (fun s x => s.insert x) (∅ : TreeSet Int)
  let s := s.erase 3
  (s.toList, s.size, s.contains (-1), s.isEmpty)

@[leanto] def setExtremes (xs : List Char) : Option Char × Option Char :=
  let s := TreeSet.ofList xs
  (s.min?, s.max?)

@[leanto] def setFilterFold (xs : List Nat) : Nat × List Nat × Bool × Bool :=
  let s := TreeSet.ofList xs
  let kept := s.filter (· % 3 != 0)
  (s.foldl (fun acc x => acc * 2 + x) 0, kept.toList, s.any (· > 10), s.all (· < 50))

@[leanto] def setLoop (xs : List Nat) : Nat := Id.run do
  let mut acc := 0
  for x in TreeSet.ofList xs do
    acc := acc * 10 + x
  return acc

end Fixtures.OrderedMap
