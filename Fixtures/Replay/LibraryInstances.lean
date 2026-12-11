import Fixtures.Replay
import Fixtures.LibraryInstances

/-! Cases of `Fixtures.LibraryInstances`: non-default instances built from
standard-library constants, replayed in every language against Lean's own
results. -/

namespace Fixtures.Replay.LibraryInstances

open Fixtures.Replay Fixtures.LibraryInstances

@[leanto] def cases : List Case := [
  case% maxRevLe 2 7, case% maxRevLe 7 2, case% maxRevLe 4 4,
  case% minRevLe 2 7, case% minRevLe 7 2,
  case% containsOrdMod [13, 21] 3, case% containsOrdMod [13, 21] 4, case% containsOrdMod [] 0,
  case% containsOnMod [13, 21] 1, case% containsOnMod [13, 21] 2,
  case% containsOnLower ["Hello", "World"] "hello", case% containsOnLower ["Hello"] "help",
  case% containsOnLower [] "x",
  case% elemOnLower "WORLD" ["Hello", "world"], case% elemOnLower "world!" ["world"],
  case% maxStd 2 7, case% containsStd ["Hello"] "hello", case% containsStd ["Hello"] "Hello",
  case% setStd ["Hello"] "hello", case% setStd ["Hello"] "Hello"
]

end Fixtures.Replay.LibraryInstances
