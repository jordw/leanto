import Fixtures.Replay
import Fixtures.Spike

/-! Cases of `Fixtures.Spike` (calls, recursion and join points), replayed in
every language (`Fixtures.Replay`). -/

namespace Fixtures.Replay.Spike

open Fixtures.Replay Fixtures.Spike

instance [Enc α] : Enc (Pair α) := ⟨fun p => s!"⟨{enc p.fst}, {enc p.snd}⟩"⟩

/-! Helpers the cases call, so that each case is a call the Core IR checker
(tests/ir/Eval.lean) reads: monomorphic instances of the polymorphic
functions, a proof built in Lean, a list built in Lean. -/

def firstOrStr (xs : List String) (d : String) : String := firstOr xs d
def swapNat (a b : Nat) : Pair Nat := swap ⟨a, b⟩
def safeHeadOr (xs : List String) : String := if h : xs ≠ [] then safeHead xs h else "(empty)"
def applyAll (fs : List (Nat → Nat)) (x : Nat) : List Nat := fs.map (· x)
def upTo (n : Nat) : List Nat := List.range n

/-- Truncating `Nat` subtraction, code points, structures and tagged unions. -/
def values : List Case := [
  case% PosNat.pred PosNat.one,
  -- `s.length + (n - 3) + xs.length, a.push n`; `length` counts code points
  case% stdOps "ab" 1 [7] #[1], case% stdOps "👍é" 3 [] #[],
  case% area (.circle 2), case% area (.rect 3 4), case% area .empty,
  case% firstOrStr [] "d", case% firstOrStr ["x", "y"] "d", case% swapNat 1 2,
  case% safeHeadOr ["only"]
]

/-- Loops and join points. Lists of 1,000 elements, which the Core IR
checker runs in its lane; tests/<lang>/examples* run `sumAcc` and `lastOr`
on 10^6 elements built by host code, which must not exhaust a stack. -/
def loops : List Case := [
  case% sumAcc (upTo 1000) 0, case% dropSmall [1, 2, 30, 4], case% dropSmall [1, 2],
  case% applyAll (adders [1, 2] 10 []) 0,
  case% classify 11 "!", case% classify 10 "!", case% joinPt true 2 5, case% quad 3,
  -- cursor offsets: a tail of a tail
  case% pairProducts [1, 2, 3, 4, 5] 0, case% lastOr 9 [], case% lastOr 9 [1, 2, 3],
  case% lastOr 0 (upTo 1000)
]

@[leanto] def cases : List Case := values ++ loops

end Fixtures.Replay.Spike
