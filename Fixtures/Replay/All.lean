import Fixtures.Replay.Regress
import Fixtures.Replay.Numbers
import Fixtures.Replay.Collections
import Fixtures.Replay.Semantics

/-! Every replayed suite (`Fixtures.Replay`): Lean writes their results to
tests/vectors/replay.json (tests/vectors/Replay.lean), and each language's
runner checks its own against them. A new suite is a module
`Fixtures/Replay/<Name>.lean`, imported above and listed below. -/

namespace Fixtures.Replay

@[leanto] def suites : List Suite := [
  ⟨"regress", Regress.cases⟩,
  ⟨"numbers", Numbers.cases⟩,
  ⟨"collections", Collections.cases⟩,
  ⟨"semantics", Semantics.cases⟩
]

end Fixtures.Replay
