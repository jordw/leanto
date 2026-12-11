import Leanto
import Std.Data.HashSet

/-!
# Non-default instances assembled from standard-library pieces

`Fixtures/CustomList.lean` covers hand-written instances (`⟨fun a b => …⟩`
and user-module constants). These are built only from library constants
(`maxOfLe`, `minOfLe`, `beqOfOrd`, `Ord.on`), so a
check that looks for user constants or anonymous constructors does not
see them, yet none is the instance Lean infers for the type: the generated
code must use the instance it is given, never the host's structural
equality or order. Expected values come from Lean
(`Fixtures/Replay/LibraryInstances`). Maps and sets keyed this way cannot
use the instance (generated maps compare keys structurally), so they are
refused: `Fixtures/LibraryInstancesUnsupported.lean`.
-/

namespace Fixtures.LibraryInstances

/-- Lower-case by characters (`String.toLower` has no primitive yet). -/
def lower (s : String) : String := String.ofList (s.toList.map Char.toLower)

/-- `max`/`min` on `Nat` through `maxOfLe`/`minOfLe` with `≤` reversed. -/
@[leanto] def maxRevLe (a b : Nat) : Nat :=
  @max Nat (@maxOfLe Nat ⟨fun x y => y ≤ x⟩ (fun x y => Nat.decLe y x)) a b

@[leanto] def minRevLe (a b : Nat) : Nat :=
  @min Nat (@minOfLe Nat ⟨fun x y => y ≤ x⟩ (fun x y => Nat.decLe y x)) a b

/-- `List.contains` on `Nat` with equality modulo 10, via `beqOfOrd`. -/
@[leanto] def containsOrdMod (xs : List Nat) (x : Nat) : Bool :=
  @List.contains Nat (@beqOfOrd Nat ⟨fun a b => compare (a % 10) (b % 10)⟩) xs x

/-- The same through `Ord.on`. -/
@[leanto] def containsOnMod (xs : List Nat) (x : Nat) : Bool :=
  @List.contains Nat (@beqOfOrd Nat (Ord.on inferInstance (· % 10))) xs x

/-- Case-insensitive `String` membership through `Ord.on`. -/
@[leanto] def containsOnLower (xs : List String) (x : String) : Bool :=
  @List.contains String (@beqOfOrd String (Ord.on inferInstance lower)) xs x

/-- `List.elem` with the same case-insensitive equality. -/
@[leanto] def elemOnLower (x : String) (xs : List String) : Bool :=
  @List.elem String (@beqOfOrd String (Ord.on inferInstance lower)) x xs

/-- Controls: the instances Lean infers, which the primitives may use. -/
@[leanto] def maxStd (a b : Nat) : Nat := max a b
@[leanto] def containsStd (xs : List String) (x : String) : Bool := xs.contains x
@[leanto] def setStd (xs : List String) (x : String) : Bool := (Std.HashSet.ofList xs).contains x

end Fixtures.LibraryInstances
