import Fixtures.Replay
import Fixtures.FloatColl

/-! Cases of `Fixtures.FloatColl` (`Float` inside collections), replayed in
every language (`Fixtures.Replay`): a collection's `BEq` is IEEE `==` on
the `Float` elements — `0.0 == -0.0` is true, `NaN != NaN` — even where
the host boxes a `Float` (Java's `Double`), so `==` must unbox and never
compare references. -/

namespace Fixtures.Replay.FloatColl

open Fixtures.Replay Fixtures.FloatColl

@[leanto] def cases : List Case := [
  -- whole-collection `==`
  case% listEq [] [],
  case% listEq [0.0] [-0.0],
  case% listEq [0.0, nan] [0.0, nan],      -- NaN != NaN: not equal
  case% arrayEq #[0.0] #[-0.0],
  case% arrayEq #[0.0, nan] #[0.0, nan],   -- NaN != NaN: not equal
  case% optEq (some 0.0) (some (-0.0)),
  case% optEq (some nan) (some nan),       -- NaN != NaN: not equal
  -- per-element comparisons through the collection
  case% contains [] nan,
  case% contains [0.0] (-0.0),
  case% contains [nan] nan,                -- NaN != NaN: not found
  case% contains [1.0, 2.0] 2.0,
  case% contains [third] twoSixths,        -- one value, two boxes
  case% arrContains #[0.0] (-0.0),
  case% arrContains #[nan] nan,            -- NaN != NaN: not found
  case% count [0.0, 0.0, -0.0] 0.0,        -- 0.0 == -0.0: all three
  case% count [0.0, nan, nan] nan,         -- NaN != NaN: none
  case% count [third, twoSixths] twoSixths, -- one value, two boxes
  -- erase/eraseDups keep the first occurrence of each *equal* element
  case% erase [-0.0, 1.0] 0.0,             -- -0.0 == 0.0: erased
  case% erase [nan, nan] nan,              -- NaN != NaN: nothing erased
  case% eraseDups [0.0, -0.0, nan, nan],   -- 0 and -0 are one; both NaNs stay
  case% eraseDups [nan, nan],              -- NaN != NaN: nothing collapsed
]
