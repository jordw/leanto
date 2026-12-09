import Leanto
import Std.Data.HashMap
import Std.Data.HashSet

/-! Refusals that name the way around them (docs/limitations.md): each message
says which ordered container to use instead of a hash map or set whose order
leanto does not reproduce. Not imported by `Fixtures`: `#guard_msgs` checks the
text of each error that `@[leanto]` reports while Lean elaborates this file
(`dev/`'s build, `Fixtures.Unsupported`'s pattern). -/

namespace Fixtures.RefusalHints

/--
error: `for` over `Std.HashMap` is not supported: iteration order depends on Lean's hash table layout, which is not reproduced by generated code. Change the map's type to `Std.TreeMap K V`, which loops over its entries in key order in every language (`insert`, `get?`, `getD`, `contains` and `erase` keep their names; write `getD` for `m[k]!`, which `Std.TreeMap` does not have yet). Its keys must be `Nat`, `Int`, `String`, `Char`, `Bool` or `UIntN`; for other keys (pairs, structures, enums), keep a list of the keys alongside the map instead
  in `Fixtures.RefusalHints.forMap`
-/
#guard_msgs in
/-- A `for` loop over a hash map: its entries come in Lean's bucket order. -/
@[leanto] def forMap (m : Std.HashMap Nat Nat) : Nat := Id.run do
  let mut acc := 0
  for (k, v) in m do
    acc := acc + k * v
  return acc

/--
error: `for` over `Std.HashSet` is not supported: iteration order depends on Lean's hash table layout, which is not reproduced by generated code. Change the set's type to `Std.TreeSet K`, which loops over its elements in key order in every language (`insert`, `contains`, `erase` and `size` keep their names). Its elements must be `Nat`, `Int`, `String`, `Char`, `Bool` or `UIntN`; for other elements (pairs, structures, enums), keep a list of the elements alongside the set instead
  in `Fixtures.RefusalHints.forSet`
-/
#guard_msgs in
/-- A `for` loop over a hash set. -/
@[leanto] def forSet (s : Std.HashSet Nat) : Nat := Id.run do
  let mut acc := 0
  for x in s do
    acc := acc + x
  return acc

/--
error: `Std.HashSet.toList` is not supported: its result depends on the order of the entries, which comes from Lean's hash table layout (not reproduced by the generated code). Use `Std.TreeSet` instead, whose `toList` lists the elements in key order (keys `Nat`, `Int`, `String`, `Char`, `Bool` or `UIntN`), or keep a list of the elements alongside the set
  in `Fixtures.RefusalHints.setListInDo`
-/
#guard_msgs in
/-- The set's elements, listed inside a do-block. -/
@[leanto] def setListInDo (xs : List Nat) : List Nat := Id.run do
  let mut s : Std.HashSet Nat := {}
  for x in xs do s := s.insert x
  return s.toList

/--
error: `Std.HashSet.toList` is not supported: its result depends on the order of the set's elements, which comes from Lean's hash table layout. Use `Std.TreeSet` instead, whose `toList` lists the elements in key order (keys `Nat`, `Int`, `String`, `Char`, `Bool` or `UIntN`), or keep a list of the elements alongside the set, or only use the list in ways that ignore its order (`HashSet.ofList (s.toList.map f)`, `length`, `any`, `all`, `contains`)
  in `Fixtures.RefusalHints.setList`
-/
#guard_msgs in
/-- The set's elements, listed outside a do-block. -/
@[leanto] def setList (s : Std.HashSet Nat) : List Nat := s.toList

/--
error: `Std.HashMap.toList` is not supported: its result depends on the order of the entries, which comes from Lean's hash table layout (not reproduced by the generated code). Use `Std.TreeMap` instead, whose `toList` lists the entries in key order (keys `Nat`, `Int`, `String`, `Char`, `Bool` or `UIntN`), or keep a list of the keys alongside the map
  in `Fixtures.RefusalHints.mapListInDo`
-/
#guard_msgs in
/-- The map's entries, listed inside a do-block after a loop (the do-block form of the message, which needs a loop). -/
@[leanto] def mapListInDo (xs : List Nat) : List (Nat × Nat) := Id.run do
  let mut m : Std.HashMap Nat Nat := {}
  for x in xs do m := m.insert x x
  return m.toList

/--
error: `Std.HashMap.toList` is not supported: its result depends on the order of the map's entries, which comes from Lean's hash table layout. Use `Std.TreeMap` instead, whose `toList` lists the entries in key order (keys `Nat`, `Int`, `String`, `Char`, `Bool` or `UIntN`), or iterate over a list of the keys (e.g. `peers.map (m.getD · d)`), or only use the list in ways that ignore its order (`HashSet.ofList (m.keys.map f)`, `length`, `any`, `all`, `contains`)
  in `Fixtures.RefusalHints.mapList`
-/
#guard_msgs in
/-- The map's entries, listed outside a do-block. -/
@[leanto] def mapList (m : Std.HashMap Nat Nat) : List (Nat × Nat) := m.toList

end Fixtures.RefusalHints
