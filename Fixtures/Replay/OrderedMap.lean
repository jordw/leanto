import Fixtures.Replay
import Fixtures.OrderedMap

/-! Cases of `Fixtures.OrderedMap` (`Std.TreeMap` and `Std.TreeSet`), replayed
in every language (`Fixtures.Replay`). Iteration order, the edge cases of each
key type, and the v1 operations on a map or a set. -/

namespace Fixtures.Replay.OrderedMap

open Fixtures.Replay Fixtures.OrderedMap

@[leanto] def cases : List Case := [
  -- empty, duplicate insert (the last value), erase of a missing key and of a present one
  case% emptyFacts 0, case% ofPairs [(3, "c"), (1, "a"), (2, "b"), (1, "z")],
  case% listed [(3, "c"), (1, "a"), (3, "d")], case% eraseKey [(1, "a"), (2, "b")] 9,
  case% eraseKey [(1, "a"), (2, "b")] 1, case% eraseKey [] 1,
  -- interleaved inserts and erases
  case% churn 0, case% churn 5, case% churn 30,
  -- lookups
  case% lookups [(1, "a"), (4, "d")] 4, case% lookups [(1, "a"), (4, "d")] 2, case% lookups [] 0,
  -- folds, extremes, filters, predicates
  case% sumWeighted [(1, 2), (3, 4), (2, 9)], case% sumWeighted [],
  case% valuesOf [(9, "i"), (2, "b"), (5, "e")], case% extremes [(7, "x"), (2, "y")],
  case% extremes [], case% evens [(1, "a"), (2, "b"), (4, "d"), (7, "g")],
  case% allSmall [(1, "a"), (200, "b")], case% allSmall [(1, "a"), (2, "b")],
  case% joinedEntries [(10, "x"), (2, "y"), (0, "")],
  -- string keys: the empty string, prefixes, non-ASCII, astral and private-use characters
  case% strKeys ["z", "", "é", "a", "ab", "😀", "", "a", "Z", "aa"],
  case% strKeys ["😀", "�", "\u007F", "~", " "], case% strKeys [],
  -- Int keys, negative and positive
  case% intKeys [3, -1, 0, -7, 2, -1, 100, -100],
  -- Nat keys past 2^64 and 2^70
  case% bigKeys [18446744073709551616, 5, 1180591620717411303424, 2, 18446744073709551615],
  -- Bool and Char keys
  case% boolKeys [true, false, true], case% boolKeys [true], case% boolKeys [],
  case% charKeys ['b', 'a', 'é', '😀', ' ', ''],
  -- unsigned keys: UInt64 above 2^63 sorts above the small ones, UInt8 as well
  case% u64Keys [9223372036854775813, 3, 18446744073709551615, 0, 9223372036854775807],
  case% u8Keys [255, 0, 128, 7],
  -- sets
  case% setOf [5, 1, 3, 1], case% setOf [], case% setChurn [4, -9, 3, 12, -1, 3],
  case% setExtremes ['q', 'a', '😀', 'é'], case% setExtremes [],
  case% setFilterFold [1, 2, 3, 4, 5, 6, 12, 60], case% setFilterFold [],
  case% setLoop [9, 2, 7], case% setLoop []
]

end Fixtures.Replay.OrderedMap
