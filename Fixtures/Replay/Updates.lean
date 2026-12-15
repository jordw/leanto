import Fixtures.Replay
import Fixtures.Updates

/-! Cases of `Fixtures.Updates` (updates in a loop), replayed in every
language (`Fixtures.Replay`), at 1,000 steps, which the Core IR checker
runs in its lane. `doubleAll` recurses once per element (it is not a loop),
so it runs 200 deep: 1,000 is past Python's default recursion limit
(docs/limitations.md, "Recursion depth"). That 50,000 steps take milliseconds stays in
tests/ts/updates.test.ts and tests/rs/tests/updates.rs. -/

namespace Fixtures.Replay.Updates

open Fixtures.Replay Fixtures.Updates

@[leanto] def cases : List Case := [
  case% appendAll 1000, case% insertAll 1000, case% consAll 1000, case% consFold 1000,
  case% doubleAll 200, case% claimAll 1000, case% recordAll 1000
]

end Fixtures.Replay.Updates
