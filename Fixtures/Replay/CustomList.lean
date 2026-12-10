import Fixtures.Replay
import Fixtures.CustomList

/-! Cases of `Fixtures.CustomList`: list operations under a non-structural
`BEq`/`Max`/`Min` instance for a builtin element type, replayed in every
language against Lean's own results. -/

namespace Fixtures.Replay.CustomList

open Fixtures.Replay Fixtures.CustomList

@[leanto] def cases : List Case := [
  case% containsCI ["Hello", "World"] "hello", case% containsCI ["Hello"] "HELLO",
  case% containsCI ["Hello"] "hell", case% containsCI [] "x",
  case% elemCI "WORLD" ["Hello", "world"], case% elemCI "world!" ["Hello", "world"],
  case% arrayContainsCI #["AbC", "d"] "aBc", case% arrayContainsCI #["AbC"] "abd",
  case% containsParity [1, 4, 7] 2, case% containsParity [1, 4, 7] 3,
  case% containsParity [1, 4, 7] 8, case% containsParity [] 0,
  case% eraseParity [1, 4, 7, 2] 3, case% eraseParity [1, 4, 7, 2] 8,
  case% maxByLen ["a", "bbb", "cc"], case% maxByLen ["ccc", "a", "bb"],
  case% maxByLen [], case% maxByLen ["only"],
  case% minByLen ["aaa", "b", "cc"], case% minByLen ["cc", "b", "aaa"],
  case% maxRev [1, 2, 3], case% maxRev [5, 4, 9, 2], case% maxRev [],
  case% minRev [1, 2, 3], case% minRev [5, 4, 9, 2],
  case% maxPairRev 3 7, case% maxPairRev 7 3, case% maxPairRev 4 4,
  case% containsStd ["Hello"] "hello", case% containsStd ["Hello"] "Hello",
  case% maxStd [1, 2, 3], case% maxStd []
]

end Fixtures.Replay.CustomList
