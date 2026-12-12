import Fixtures.Replay
import Fixtures.BorrowMove

/-! Cases of `Fixtures.BorrowMove`, replayed in every language
(`Fixtures.Replay`): a field of a parameter read beside the parameter's last
use in one operator. Rust compiling them is the point (it refused
`&i.others - leaving_of(i)`, E0505); the results are Lean's. -/

namespace Fixtures.Replay.BorrowMove

open Fixtures.Replay Fixtures.BorrowMove

@[leanto] def cases : List Case := [
  case% unknownOf ⟨5, 2, [1, 2], ⟨4⟩⟩ true, case% unknownOf ⟨5, 2, [1, 2], ⟨4⟩⟩ false,
  case% unknownOf ⟨1, 0, [1, 2], ⟨4⟩⟩ false,
  case% wantWarm ⟨5, 2, [1, 2], ⟨4⟩⟩, case% wantWarm ⟨5, 2, [1, 2], ⟨2⟩⟩,
  case% leftMove ⟨5, 2, [1, 2], ⟨4⟩⟩,
  case% cmpMove ⟨5, 2, [1, 2], ⟨4⟩⟩, case% cmpMove ⟨1, 2, [1, 2], ⟨4⟩⟩
]

end Fixtures.Replay.BorrowMove
