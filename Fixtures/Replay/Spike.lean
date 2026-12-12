import Fixtures.Replay
import Fixtures.Spike

/-! Cases of `Fixtures.Spike` (calls, recursion and join points), replayed in
every language (`Fixtures.Replay`). -/

namespace Fixtures.Replay.Spike

open Fixtures.Replay Fixtures.Spike

instance [Enc α] : Enc (Pair α) := ⟨fun p => s!"⟨{enc p.fst}, {enc p.snd}⟩"⟩

/-- Truncating `Nat` subtraction, code points, structures and tagged unions. -/
def values : List Case := [
  case% PosNat.pred ⟨1, by decide⟩, case% PosNat.one.pred,
  -- `s.length + (n - 3) + xs.length, a.push n`; `length` counts code points
  case% stdOps "ab" 1 [7] #[1], case% stdOps "👍é" 3 [] #[],
  case% area (.circle 2), case% area (.rect 3 4), case% area .empty,
  case% firstOr [] "d", case% firstOr ["x", "y"] "d", case% swap (⟨1, 2⟩ : Pair Nat),
  case% safeHead ["only"] (by simp)
]

/-- Loops and join points: 10^6 elements run in linear time without
exhausting a stack. -/
def loops : List Case := [
  case% sumAcc (List.range 1000000) 0, case% dropSmall [1, 2, 30, 4], case% dropSmall [1, 2],
  case% (adders [1, 2] 10 []).map (· 0),
  case% classify 11 "!", case% classify 10 "!", case% joinPt true 2 5, case% quad 3,
  -- cursor offsets: a tail of a tail
  case% pairProducts [1, 2, 3, 4, 5] 0, case% lastOr 9 [], case% lastOr 9 [1, 2, 3],
  case% lastOr 0 (List.range 1000000)
]

@[leanto] def cases : List Case := values ++ loops

end Fixtures.Replay.Spike
