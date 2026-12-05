import Leanto
import Std.Data.HashMap
import Std.Data.HashSet
open Std

/-! Equality and hashing of map keys and `==` under user instances. -/
namespace Probe.Keys

/-- A key whose `BEq`/`Hashable` are written by hand: equal when the lengths are. -/
@[leanto] structure CI where
  s : String

instance : BEq CI := ⟨fun a b => a.s.length == b.s.length⟩
instance : Hashable CI := ⟨fun a => hash a.s.length⟩

/-- A hand-written `BEq` on a structure: `==` directly. -/
@[leanto] def ciEq (a b : String) : Bool := CI.mk a == CI.mk b

/-- Looked up through a `HashMap` keyed by it. -/
@[leanto] def ciMap (a b : String) : Option Nat :=
  let m : HashMap CI Nat := (∅ : HashMap CI Nat).insert ⟨a⟩ 1
  m[(⟨b⟩ : CI)]?

/-- `List.contains`/`elem` under that `BEq`. -/
@[leanto] def ciContains (a b : String) : Bool := [CI.mk a].contains ⟨b⟩

/-- `HashSet` membership. -/
@[leanto] def ciSet (a b : String) : Bool := ((∅ : HashSet CI).insert (CI.mk a)).contains ⟨b⟩

/-- A derived key: a structure with a list, an option and a fixed-width field. -/
@[leanto] structure K where
  xs : List Nat
  o : Option (Option Nat)
  w : UInt64
  c : Char
  deriving BEq, Hashable

/-- Keys built along different paths (a range, conses, a pushed array). -/
@[leanto] def kMap (n : Nat) : Nat × Bool × Bool :=
  let k1 : K := ⟨List.range n, some none, 0xFFFFFFFFFFFFFFFF, '𝄞'⟩
  let k2 : K := ⟨(List.range n).reverse.reverse, some none, 0 - 1, '𝄞'⟩
  let k3 : K := ⟨List.range n, none, 0 - 1, '𝄞'⟩
  let m : HashMap K Nat := (∅ : HashMap K Nat).insert k1 7
  (m.getD k2 0, m.contains k3, k1 == k2)

/-- A pair key with a negative `Int` and a `String` of astral characters. -/
@[leanto] def pairKey (i : Int) (s : String) : Nat :=
  let m : HashMap (Int × String) Nat := (∅ : HashMap (Int × String) Nat).insert (i, s) 1
  m.getD (i - 1 + 1, s ++ "") 0

/-- `Ord` derived on a structure, and `compare` on strings with astral characters. -/
@[leanto] structure P where
  a : String
  b : Nat
  deriving Ord, BEq

@[leanto] def pCmp (x y : String) (m n : Nat) : String :=
  match compare (P.mk x m) (P.mk y n) with
  | .lt => "lt" | .eq => "eq" | .gt => "gt"

/-- A hand-written `Ord` used by `max` and sorting. -/
@[leanto] structure ByLen where
  s : String

instance : Ord ByLen := ⟨fun a b => compare a.s.length b.s.length⟩
instance : LE ByLen := leOfOrd
instance : DecidableRel (α := ByLen) (· ≤ ·) := fun a b => inferInstanceAs (Decidable ((compare a b).isLE = true))

@[leanto] def byLenSort (xs : List String) : List String :=
  (xs.map ByLen.mk |>.mergeSort (fun a b => compare a b != .gt)).map (·.s)

/-- `List.erase`/`List.eraseDups`/`List.lookup` under the hand-written `BEq`. -/
@[leanto] def ciErase (xs : List String) (x : String) : Nat := ((xs.map CI.mk).erase ⟨x⟩).length
@[leanto] def ciLookup (xs : List String) (x : String) : Option Nat :=
  ((xs.map CI.mk).zip (List.range xs.length)).lookup ⟨x⟩
@[leanto] def ciIdx (xs : List String) (x : String) : Nat := (xs.map CI.mk).idxOf ⟨x⟩

#eval ciEq "Ab" "aB"
#eval ciMap "Ab" "aB"
#eval ciContains "Ab" "aB"
#eval ciSet "Ab" "aB"
#eval kMap 3
#eval pairKey (-3) "𝄞x"
#eval pCmp "\uE000" "𝄞" 1 1
#eval byLenSort ["ccc", "a", "bb", "d"]
#eval ciErase ["Ab", "x"] "AB"
#eval ciLookup ["Ab", "x"] "AB"
#eval ciIdx ["Ab", "x"] "AB"

end Probe.Keys
