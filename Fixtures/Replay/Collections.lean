import Fixtures.Replay
import Fixtures.Collections

/-! Cases of `Fixtures.Collections` (`Std.HashMap` and `Array` library
functions), replayed in every language (`Fixtures.Replay`). -/

namespace Fixtures.Replay.Collections

open Fixtures.Replay Fixtures.Collections Std

@[leanto] def cases : List Case := [
  -- `HashMap`: insert, getD, get? (`m[k]?`) on a native map
  case% countOf ["a", "b", "a", "c", "a"] "a", case% countOf ["a", "b"] "z",
  -- `HashMap.toList` reaching only order-blind sinks (`any`/`all`/`length`/`contains`,
  -- the `verina_advanced_29` `freq.toList.any` shape; `contains` over pairs)
  case% mapSinks (HashMap.ofList [("a", 1), ("b", 2), ("c", 10)]),
  case% mapSinks (HashMap.ofList [("a", 1), ("b", 2)]), case% mapSinks (HashMap.ofList []),
  case% lookup (ofPairs [(1, 10), (2, 20), (1, 11)]) 1, case% lookup (ofPairs [(1, 10)]) 3,
  case% lookupOr (ofPairs [(1, 10)]) 1, case% lookupOr (ofPairs [(1, 10)]) 2,
  case% (tally ["x"])["x"]?, case% (ofPairs [(5, 1)])[5]?, case% (ofPairs [(10 ^ 23, 1)])[10 ^ 23]?,
  -- erase, insertIfNew, modify, alter, size, contains, isEmpty
  case% edit (ofPairs [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5)]), case% edit (ofPairs []),
  -- a map keyed by a structure
  case% cellAt (HashMap.ofList [(⟨1, 2⟩, 5)]) 1 2, case% cellAt (HashMap.ofList [(⟨1, 2⟩, 5)]) 2 1,
  case% hasCell (bumpCell (bumpCell {} ⟨1, 2⟩) ⟨1, 2⟩) ⟨1, 2⟩,
  case% (bumpCell (bumpCell {} ⟨1, 2⟩) ⟨1, 2⟩).getD ⟨1, 2⟩ 0, case% (bumpCell (bumpCell {} ⟨1, 2⟩) ⟨1, 2⟩).size,
  -- `Array` functions with start/stop ranges
  case% sumRange #[1, 2, 3, 4, 5] 1 3, case% sumRange #[1, 2, 3, 4, 5] 2 99, case% sumRange #[1, 2, 3] 3 1,
  case% sumAll #[1, 2, 3], case% allPos #[0, 1, 2] 1 3, case% allPos #[0, 1, 2] 0 3,
  case% anyBig #[10, 1, 2] 1 9, case% anyBig #[1, 10] 0 1, case% anyBig #[1, 10] 0 2,
  case% evens #[1, 2, 3, 4, 6] 1 4, case% slice #[1, 2, 3, 4] 1 3, case% slice #[1, 2, 3] 2 1,
  case% slice #[1, 2, 3] 1 10,
  -- `modify`, `eraseIdx!` (out of range: Lean panics and returns `default`), `back?`, `getD`
  case% bump #[1, 2] 1, case% bump #[1, 2] 5, case% dropAt #[1, 2, 3] 1, case% dropAt #[1, 2, 3] 7,
  case% lastOf #[1, 2, 3], case% lastOf #[], case% getOr #[1] 0, case% getOr #[1] 4,
  -- `List.mergeSort`: stable, and Lean's algorithm for orders that are not total
  case% sortDesc [3, 1, 4, 1, 5, 9, 2, 6],
  case% sortByKey [(2, "a"), (1, "b"), (2, "c"), (1, "d")],
  case% sortStrict [(2, "a"), (1, "b"), (2, "c"), (1, "d"), (2, "e")]
]

end Fixtures.Replay.Collections
