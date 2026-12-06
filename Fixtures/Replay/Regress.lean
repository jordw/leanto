import Fixtures.Replay
import Fixtures.Regress
import Fixtures.Regress.Child

/-! Cases of `Fixtures.Regress` (regressions found by the VERINA corpus and
by code reviews), replayed in every language (`Fixtures.Replay`). A new
regression case is one more line here. -/

namespace Fixtures.Replay.Regress

open Fixtures.Replay Fixtures.Regress

instance : Enc Wide := ⟨fun w => s!"⟨{enc w.a}, {enc w.b}, {enc w.c}⟩"⟩
instance : Enc Narrow := ⟨fun w => s!"⟨{enc w.a}, {enc w.b}⟩"⟩

/-- 1. `Decidable` values are `Bool`s. -/
def decidable : List Case := [
  case% isOdd 3, case% isOdd (-3), case% isOdd 4, case% isOdd 0,
  case% notBelow 1 2, case% notBelow 2 2, case% notBelow 3 2,
  case% differ "a" "b", case% differ "a" "a",
  case% isPow2 16, case% isPow2 8, case% isPow2 6, case% isPow2 1, case% isPow2 0, case% isPow2 (-4),
  case% firstOdd [2, 4, -3, 5], case% firstOdd [2, 4], case% firstOdd []
]

/-- 2. `=` on lists, of structures and of lists. -/
def listEq : List Case := [
  case% sameList [1, 2] [1, 2], case% sameList [1, 2] [1, 3], case% sameList [] [],
  case% sameList [1] [], case% sameList [1, 2] [1],
  case% samePts [⟨1, -1⟩, ⟨2, 2⟩] [⟨1, -1⟩, ⟨2, 2⟩], case% samePts [⟨1, -1⟩] [⟨1, 1⟩],
  case% samePts [] [⟨0, 0⟩],
  case% sameNested [[1], [2, 3]] [[1], [2, 3]], case% sameNested [[1], [2, 3]] [[1], [2]],
  case% sameNested [[]] [[]],
  case% isSublist [1, 2] [3, 1, 2, 4], case% isSublist [2, 3] [3, 1, 2, 4], case% isSublist [3, 1] [3, 1, 2, 4],
  case% isSublist [4] [3, 1, 2, 4], case% isSublist [5] [3, 1, 2, 4], case% isSublist [] [],
  case% isSublist [1, 2, 3] [1, 2]
]

/-- 3. names that differ only in case. -/
def caseNames : List Case := [
  case% CountBelow #[1, 2, 3, 4, 5] 3, case% CountBelow #[] 10, case% CountBelow #[-1, 0, 1] 0,
  case% countBelow #[1, 2, 3, 4, 5] 3, case% countBelow #[-1, 0, 1] 0,
  case% SquareRoot 16, case% SquareRoot 26, case% SquareRoot 0, case% SquareRoot 1, case% SquareRoot 15,
  case% SquareRoot 99,
  case% caseParams 1 2
]

/-- 5. `xs[i]!` on arrays of arrays (the default is an empty array). -/
def bangArrays : List Case := [
  case% setCell #[#[1, 2], #[3, 4]] 1 0 9, case% setCell #[#[1, 2], #[3, 4]] 5 0 9,
  case% cell #[#[1, 2], #[3, 4]] 1 1, case% cell #[#[1, 2], #[3, 4]] 2 0, case% cell #[#[1, 2], #[3, 4]] 0 7,
  case% row [[1, -2], [3]] 0, case% row [[1, -2], [3]] 1, case% row [[1, -2], [3]] 2
]

/-- 6.–10. found by a code review. -/
def review : List Case := [
  case% negNeg 5, case% negNeg (-2), case% negNegLit 2,
  case% payload 0, case% payload 4, case% payload (-1), case% payload (-5),
  case% narrow ⟨1, 2, 3⟩, case% bumpA ⟨1, 2, 3⟩,
  case% labelOf (mkItem "x"), case% labelOf .blank,
  case% foo? 3, case% foo_ 3, case% fooBoth 3, case% doubles 1 2
]

/-- 11. UTF-8 bytes and `UInt` width conversions. -/
def utf8Widths : List Case := [
  case% utf8Sum "aé€𝄞", case% utf8Size "aé€𝄞", case% utf8Size "",
  case% widths 0xFFFF_FF01, case% foldU16 [200, 255, 1],
  case% (meters 1).map (·.ticks.toNat), case% emptySizes #[1, 2]
]

/-- 12., 13. keys with a derived `BEq`; host-order lists as a haystack. -/
def keys : List Case := [
  case% swatches [0, 1, 2, 3, 4, 5, 6, 7], case% swatches [], case% decKeys [0, 1, 2, 3, 4, 5, 6],
  case% doubledHas [1, 2, 3] 4, case% doubledHas [1, 2, 3] 3, case% bigElem [1, 5] 5, case% bigElem [1, 5] 1
]

/-- A module under a module with its own file. -/
def child : List Case := [
  case% Child.viaParent 3
]

/-- 15. huge `Nat` exponents, shifts, indices and code points. -/
def hugeNats : List Case := [
  case% powE 1 (2 ^ 64), case% powE 0 (2 ^ 64), case% powE 2 10, case% powE 0 0,
  case% shlE 0 (2 ^ 64), case% shlE 3 4, case% shrE 5 (2 ^ 64), case% shrE 5 (2 ^ 31), case% shrE (2 ^ 70) 64,
  case% litPow 1, case% litPow 0, case% litShl 0, case% litShr (2 ^ 40),
  case% charE (2 ^ 32 + 65), case% charE 65, case% charE 0xD800, case% charE 0x10FFFF, case% charE (2 ^ 64 + 0x41),
  case% listGetD [1, 2, 3] (2 ^ 64), case% listSet [1, 2, 3] (2 ^ 64), case% listErase [1, 2, 3] (2 ^ 64),
  case% listTake [1, 2, 3] (2 ^ 64), case% listDrop [1, 2, 3] (2 ^ 64),
  case% arrGetD #[1, 2, 3] (2 ^ 64), case% arrSet #[1, 2, 3] (2 ^ 64), case% arrTake #[1, 2, 3] (2 ^ 64),
  case% arrModify #[1, 2, 3] (2 ^ 64),
  case% listGetD [1, 2, 3] (2 ^ 32 + 1), case% listSet [1, 2, 3] (2 ^ 32 + 1), case% listErase [1, 2, 3] (2 ^ 32 + 1),
  case% listTake [1, 2, 3] (2 ^ 32 + 1), case% listDrop [1, 2, 3] (2 ^ 32 + 1),
  case% arrGetD #[1, 2, 3] (2 ^ 32 + 1), case% arrSet #[1, 2, 3] (2 ^ 32 + 1), case% arrTake #[1, 2, 3] (2 ^ 32 + 1),
  case% arrModify #[1, 2, 3] (2 ^ 32 + 1),
  case% listGetD [1, 2, 3] 1, case% listSet [1, 2, 3] 1, case% listErase [1, 2, 3] 1, case% listTake [1, 2, 3] 1,
  case% listDrop [1, 2, 3] 1, case% arrModify #[1, 2, 3] 1,
  case% u8E 18446744078004584707, case% u16E 18446744078004584707, case% u32E 18446744078004584707,
  case% u64E 18446744078004584707
]

/-- 16., 17. a function of seven arguments as a value; builtin constructors as functions. -/
def fnValues : List Case := [
  case% sum7 2,
  case% consAll [[], [1]], case% pairAll [2, 3], case% succAll [0, 4], case% someAll [5]
]

/-- 18. the `!` accessors out of range give Lean's value (their messages: tests/<lang>/regress*). -/
def panics : List Case := [
  case% bangList [1, 2] 5, case% bangArr #[1, 2] 5, case% eraseBang #[1, 2] 5, case% setBang #[1, 2] 5,
  case% bangList [1, 2] 1, case% bangArr #[1, 2] 0, case% eraseBang #[1, 2] 0, case% setBang #[1, 2] 1
]

/-- 19., 20. names that collide after renaming; `&&` in a lambda, `++` in a do-block. -/
def collisions : List Case := [
  case% collideAll 2,
  case% liveTag [("a", 1), ("b", 2)] [("a", 1)] "a", case% liveTag [("a", 1), ("a", 2)] [("a", 1)] "a",
  case% appendLoop [[1], [], [2, 3]]
]

/-- 21. helpers named like Go's reserved functions. -/
def goNames : List Case := [
  case% usesInit 1,
  case% lineTotal ⟨1000, 2, 1⟩ 500 2
]

/-- Every case, in sections: one long list literal is too deep for the
lowering leanto uses (Fixtures/Replay.lean). -/
@[leanto] def cases : List Case :=
  decidable ++ listEq ++ caseNames ++ bangArrays ++ review ++ utf8Widths ++ keys ++ child ++ hugeNats ++ fnValues ++ panics ++ collisions ++ goNames

end Fixtures.Replay.Regress
