import Fixtures.Replay
import Fixtures.MinimalCore

/-! Cases of `Fixtures.MinimalCore` (the minimal-core trial,
docs/spikes/minimal-core), replayed in every language (`Fixtures.Replay`). -/

namespace Fixtures.Replay.MinimalCore

open Fixtures.Replay Fixtures.MinimalCore

@[leanto] def cases : List Case := [
  -- empty, one element, no match, all match, first match
  case% evens [], case% evens [4], case% evens [3], case% evens [1, 3, 5], case% evens [2, 4, 6],
  case% evens [1, 2, 3, 4], case% firstBig [], case% firstBig [11], case% firstBig [1, 2],
  case% firstBig [12, 13], case% firstBig [1, 20, 30], case% anyBig [], case% anyBig [11],
  case% anyBig [1, 2], case% anyBig [11, 12], case% anyBig [1, 20],
  -- captured variables
  case% above 3 [1, 5, 2, 7], case% above 9 [1, 2], case% firstMultiple 4 [3, 8, 12],
  case% firstMultiple 5 [1, 2], case% anyEq (-2) [1, -2], case% anyEq 3 [],
  case% between (-1) 2 [-3, -1, 0, 4, 5], case% between 5 1 [1, 2, 3],
  -- nested use
  case% common [1, 2, 3, 4] [4, 2, 9], case% common [] [1], case% common [1] [],
  case% firstWithBig [[1, 20], [11, 12, 1], [30, 40]], case% firstWithBig [[1], []],
  case% evensAbove 2 [1, 2, 3, 4, 5, 6], case% keepSmall [1, 7, 3, 9],
  case% nonEmptyNat [[], [1], [], [2, 3]],
  -- strings and nullable elements
  case% firstLong ["a", "abcd", "abcde"], case% firstLong ["", "abc"],
  case% firstSome [none, some 0, some 3], case% firstSome [none, none], case% firstSome [],
  case% firstSomeBig [some 1, none, some 11], case% firstSomeBig [none],
  -- order-free
  case% countPositive [("a", 1), ("b", -1), ("c", 3)], case% countPositive [],
  case% anyPositive [("a", 0), ("b", -1)], case% anyPositive [("a", 0), ("b", 2)],
  -- short-circuiting: index 99 is never read
  case% anyAt [7, 1] [0, 99], case% findAt [1, 7] [0, 1, 99], case% anyAt [1, 1] [0, 1],
  -- a long list
  case% longFilter 100000, case% longFind 100000, case% longAny 100000, case% longNone 100000
]

end Fixtures.Replay.MinimalCore
