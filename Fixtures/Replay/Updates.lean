import Fixtures.Replay
import Fixtures.Updates
import Fixtures.Aliasing

/-! Cases of `Fixtures.Updates` (updates in a loop) and of
`Fixtures.Aliasing`'s `Hold`, replayed in every language
(`Fixtures.Replay`). How long the loops take, and that host values are not
updated in place, stay in tests/<lang>/updates* and ownership*. -/

namespace Fixtures.Replay.Updates

open Fixtures.Replay Fixtures.Updates Fixtures.Aliasing

instance : Enc Hold := ⟨fun h => s!"⟨{enc h.log}, {enc h.tags}, {enc h.n}⟩"⟩

@[leanto] def cases : List Case := [
  case% appendAll 50000, case% insertAll 50000, case% consAll 50000, case% consFold 50000,
  case% doubleAll 50000, case% claimAll 50000, case% recordAll 50000,
  case% holdRun ⟨#[1], ["t"], 0⟩ 5, case% holdStep (holdRun ⟨#[1], ["t"], 0⟩ 5) 9
]

end Fixtures.Replay.Updates
