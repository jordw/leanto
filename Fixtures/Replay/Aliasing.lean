import Fixtures.Replay
import Fixtures.Aliasing

/-! Cases of `Fixtures.Aliasing`'s `Hold`, replayed in every language
(`Fixtures.Replay`). That host values are not updated in place stays in
tests/<lang>/ownership*. -/

namespace Fixtures.Replay.Aliasing

open Fixtures.Replay Fixtures.Aliasing

instance : Enc Hold := ⟨fun h => s!"⟨{enc h.log}, {enc h.tags}, {enc h.n}⟩"⟩

@[leanto] def cases : List Case := [
  case% holdRun ⟨#[1], ["t"], 0⟩ 5, case% holdStep (holdRun ⟨#[1], ["t"], 0⟩ 5) 9
]

end Fixtures.Replay.Aliasing
