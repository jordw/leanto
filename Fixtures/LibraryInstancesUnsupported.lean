import Leanto
import Std.Data.HashSet
import Std.Data.HashMap

/-! Maps and sets whose builtin key type (`String`, `Nat`) has a `BEq`
instance assembled from library pieces (`beqOfOrd (Ord.on …)`) rather than
the default one. Generated maps compare such keys with the builtin
equality, so leanto refuses them, located; `#guard_msgs` checks the errors
while Lean elaborates this file. The list operations under the same
instances translate (`Fixtures/LibraryInstances.lean`). Not imported by
`Fixtures`. -/

namespace Fixtures.LibraryInstancesUnsupported

def lower (s : String) : String := String.ofList (s.toList.map Char.toLower)

/--
error: `Std.HashSet.ofList` with keys of type `String` is not supported: its `BEq` instance `beqOfOrd` is not the default one (generated maps and sets compare `String` keys with the builtin equality). Use the default instance, and key the map by the normalized value instead (for example a lower-cased string, or `n % 10`)
  in `Fixtures.LibraryInstancesUnsupported.setOnLower`
-/
#guard_msgs in
@[leanto] def setOnLower (xs : List String) (x : String) : Bool :=
  @Std.HashSet.contains String (@beqOfOrd String (Ord.on inferInstance lower))
    ⟨fun s => hash (lower s)⟩
    (@Std.HashSet.ofList String (@beqOfOrd String (Ord.on inferInstance lower))
      ⟨fun s => hash (lower s)⟩ xs) x

/--
error: `Std.HashMap.ofList` with keys of type `Nat` is not supported: its `BEq` instance `beqOfOrd` is not the default one (generated maps and sets compare `Nat` keys with the builtin equality). Use the default instance, and key the map by the normalized value instead (for example a lower-cased string, or `n % 10`)
  in `Fixtures.LibraryInstancesUnsupported.mapOnMod`
-/
#guard_msgs in
@[leanto] def mapOnMod (xs : List (Nat × String)) (k : Nat) : Option String :=
  @Std.HashMap.get? Nat String (@beqOfOrd Nat (Ord.on inferInstance (· % 10))) ⟨fun n => hash (n % 10)⟩
    (@Std.HashMap.ofList Nat String (@beqOfOrd Nat (Ord.on inferInstance (· % 10))) ⟨fun n => hash (n % 10)⟩ xs) k

end Fixtures.LibraryInstancesUnsupported
