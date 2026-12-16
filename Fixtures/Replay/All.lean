import Fixtures.Replay.Regress
import Fixtures.Replay.Numbers
import Fixtures.Replay.Collections
import Fixtures.Replay.Semantics
import Fixtures.Replay.Float
import Fixtures.Replay.FloatColl
import Fixtures.Replay.IntN
import Fixtures.Replay.OrderedMap
import Fixtures.Replay.FloatRound
import Fixtures.Replay.CustomList
import Fixtures.Replay.LibraryInstances
import Fixtures.Replay.UIntFloat
import Fixtures.Replay.Cart
import Fixtures.Replay.Spike
import Fixtures.Replay.Lib
import Fixtures.Replay.Classes
import Fixtures.Replay.Updates
import Fixtures.Replay.Aliasing
import Fixtures.Replay.BorrowMove
import Fixtures.Replay.LazyBool
import Fixtures.Replay.MinimalCore

/-! Every replayed suite (`Fixtures.Replay`): Lean writes their results to
tests/vectors/replay.json (tests/vectors/Replay.lean), and each language's
runner checks its own against them. A new suite is a module
`Fixtures/Replay/<Name>.lean`: append its import above and its line before
`[]` below. Two branches that each add one merge cleanly (`merge=union`,
.gitattributes), so edit this file only to add, remove or reorder suites. -/

namespace Fixtures.Replay

@[leanto] def suites : List Suite :=
  ⟨"regress", Regress.cases⟩ ::
  ⟨"numbers", Numbers.cases⟩ ::
  ⟨"collections", Collections.cases⟩ ::
  ⟨"semantics", Semantics.cases⟩ ::
  ⟨"float", Float.cases⟩ ::
  ⟨"floatColl", FloatColl.cases⟩ ::
  ⟨"intn", IntN.cases⟩ ::
  ⟨"orderedMap", OrderedMap.cases⟩ ::
  ⟨"uintFloat", UIntFloat.cases⟩ ::
  ⟨"floatRound", FloatRound.cases⟩ ::
  ⟨"customList", CustomList.cases⟩ ::
  ⟨"libraryInstances", LibraryInstances.cases⟩ ::
  ⟨"cart", Cart.cases⟩ ::
  ⟨"spike", Spike.cases⟩ ::
  ⟨"lib", Lib.cases⟩ ::
  ⟨"classes", Classes.cases⟩ ::
  ⟨"updates", Updates.cases⟩ ::
  ⟨"aliasing", Aliasing.cases⟩ ::
  ⟨"borrowMove", BorrowMove.cases⟩ ::
  ⟨"lazyBool", LazyBool.cases⟩ ::
  ⟨"minimalCore", MinimalCore.cases⟩ ::
  []

end Fixtures.Replay
