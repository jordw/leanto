import Fixtures.Replay
import Fixtures.Lib

/-! Cases of `Fixtures.Lib` (native mappings and library functions translated
from their Lean definitions), replayed in every language (`Fixtures.Replay`). -/

namespace Fixtures.Replay.Lib

open Fixtures.Replay Fixtures.Lib

instance : Enc Order := ⟨fun o => s!"⟨{enc o.id}, {enc o.cents}, {enc o.paid}⟩"⟩

/-- The orders most cases read (the Core IR checker, tests/ir/Eval.lean, finds
it in this module). -/
def orders : List Order := [⟨"a", 100, true⟩, ⟨"b", 250, false⟩, ⟨"c", 40, false⟩]

@[leanto] def cases : List Case := [
  -- `filter`, `foldl`, `all`, `isEmpty`
  case% unpaidTotal orders, case% allPaid orders, case% allPaid [], case% allPaid [⟨"a", 100, true⟩],
  -- `find?`, `head?`, `Option.map`, `getD`
  case% centsOf orders "b", case% centsOf orders "zz", case% firstId orders, case% firstId [],
  -- `getLast?`, `Option.bind`, `zipWith`, `partition`, `toString`
  case% lastCents orders, case% lastCents [⟨"a", 100, true⟩], case% lastCents [],
  case% pairSums [1, 2, 3] [10, 20], case% split orders, case% label 42,
  -- partial application and functions returning functions
  case% doubled [1, 2], case% addOneTo [1, 2], case% three
]

end Fixtures.Replay.Lib
