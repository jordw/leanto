import Leanto
import Std.Data.TreeMap
import Std.Data.TreeSet

/-! Ordered maps (`Std.TreeMap`, `Std.TreeSet`) that leanto refuses, each with
its located error (docs/design.md §3.3.1): a key type with no default `Ord`
(a pair), a comparator other than the default one, a user `Ord` instance,
`get!`, and values that are `Option`s. `#guard_msgs` checks the errors as
`@[leanto]` reports them while Lean elaborates this file; the same errors are
snapshotted in tests/errors/OrderedMapUnsupported.txt. Not imported by
`Fixtures`. -/

namespace Fixtures.OrderedMapUnsupported

open Std

/--
error: `Std.TreeMap`/`Std.TreeSet` with keys of type `Nat × Nat` are not supported yet: an ordered map orders its keys by the builtin `compare` of their type, so keys must be `Nat`, `Int`, `String`, `Char`, `Bool` or `UIntN` (pairs, options, lists and structures are a later step; docs/limitations.md)
  in `Fixtures.OrderedMapUnsupported.pairKeys`
-/
#guard_msgs in
@[leanto] def pairKeys (m : TreeMap (Nat × Nat) String lexOrd.compare) : Nat := m.size

/--
error: `Std.TreeMap`/`Std.TreeSet` with the comparator `fun a b => compare b a` are not supported: the generated map orders its keys by the builtin `compare` of their type. A user's `Ord` instance, `deriving Ord`, `lexOrd` or a `fun a b => …` comparator is not translated; use the default comparator (`Std.TreeMap Nat V`)
  in `Fixtures.OrderedMapUnsupported.reversed`
-/
#guard_msgs in
@[leanto] def reversed (m : TreeMap Nat String (fun a b => compare b a)) : Nat := m.size

/-- A hand-written `Ord` on a structure key. -/
structure Rank where
  level : Nat

instance : Ord Rank where
  compare a b := compare b.level a.level

/--
error: `Std.TreeMap`/`Std.TreeSet` with keys of type `Fixtures.OrderedMapUnsupported.Rank` are not supported yet: an ordered map orders its keys by the builtin `compare` of their type, so keys must be `Nat`, `Int`, `String`, `Char`, `Bool` or `UIntN` (pairs, options, lists and structures are a later step; docs/limitations.md)
  in `Fixtures.OrderedMapUnsupported.byRank`
-/
#guard_msgs in
@[leanto] def byRank (m : TreeMap Rank String) : Nat := m.size

/--
error: `Std.TreeMap.get!` has no native mapping yet; supported on `Std.TreeMap`: `∅`, `insert`, `erase`, `get?`/`m[k]?`, `getD`, `contains`/`∈`, `size`, `isEmpty`, `toList`, `keys`, `values`, `foldl`, `for` loops, `ofList`, `ofArray`, `minKey?`, `maxKey?`, `filter`, `any`, `all`; and on `Std.TreeSet`: the same with `insert`, `toList`, `min?`, `max?` (`get!`/`m[k]!` is not supported yet: use `getD`, or `get?`; docs/design.md §3.3.1)
  in `Fixtures.OrderedMapUnsupported.bang`
-/
#guard_msgs in
@[leanto] def bang (m : TreeMap Nat String) (k : Nat) : String := m[k]!

/--
error: `Std.TreeMap` with values of type `Option Nat` is not supported yet: `none` and an absent key share their generated representation in TypeScript, Python and Ruby (docs/limitations.md)
  in `Fixtures.OrderedMapUnsupported.optionValues`
-/
#guard_msgs in
@[leanto] def optionValues (m : TreeMap Nat (Option Nat)) : Nat := m.size

end Fixtures.OrderedMapUnsupported
