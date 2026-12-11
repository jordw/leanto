import Leanto

/-! Folds and loops whose accumulator is a pair holding arrays
(Leanto/Own.lean: a pair's components are places, like a structure's
fields). The shape from samples/Go's friction log (F2): a state and an
array of outputs folded together, destructured in the lambda. Generated
code pushes onto the pair's array in place, as it does for a structure's
field; the shapes where it must not are here too (an array in both
components, a snapshot kept, a pair inside a pair). `perf.pairFold`
(Fixtures/Perf.lean) times the first; every function is replayed in all
languages at small `n` as `perf.pair*` (tests/vectors/Cases.lean). -/

namespace Fixtures.PairFold

structure St where
  log : Array Nat
  count : Nat

/-- One event: the new state and its outputs. -/
def step (s : St) (e : Nat) : St × Array Nat :=
  if e % 3 == 0 then (s, #[]) else ({ s with log := s.log.push e, count := s.count + 1 }, #[e, e + 1])

/-- The friction log's `run`: a fold over `(state, outputs)`. -/
@[leanto] def run (s : St) (es : Array Nat) : St × Array Nat :=
  es.foldl (fun (s, acc) e => let (s', fx) := step s e; (s', fx.foldl (·.push ·) acc)) (s, #[])

/-- Two arrays pushed in one pair. -/
@[leanto] def split (es : List Nat) : Array Nat × Array Nat :=
  es.foldl (fun (evens, odds) e => if e % 2 == 0 then (evens.push e, odds) else (evens, odds.push e)) (#[], #[])

/-- The same array in both components after a `0`: neither may then be
updated in place while the other still holds it. -/
@[leanto, leanto_cost_lint "deliberate shape: the same array lands in both pair components, so neither push can be in place"] def twins (es : List Nat) : Array Nat × Array Nat :=
  es.foldl (fun (a, b) e => if e == 0 then (a, a) else (a.push e, b.push (e * 2))) (#[], #[])

/-- A snapshot of the accumulator kept in the other component. -/
@[leanto, leanto_cost_lint "deliberate shape: accumulator snapshots are kept in the other pair component"] def snapshots (es : List Nat) : Array Nat × List (Array Nat) :=
  es.foldl (fun (cur, snaps) e => if e % 4 == 0 then (cur, cur :: snaps) else (cur.push e, snaps)) (#[], [])

/-- A pair inside a pair. -/
@[leanto] def nested (es : List Nat) : (Array Nat × Nat) × Array Nat :=
  es.foldl (fun ((xs, n), ys) e => ((xs.push e, n + e), if e % 2 == 0 then ys.push n else ys)) ((#[], 0), #[])

/-- A loop (tail recursion) with a pair parameter. -/
def loopGo : Nat → Array Nat × Array Nat → Array Nat × Array Nat
  | 0, p => p
  | k + 1, (a, b) => loopGo k (a.push k, if k % 5 == 0 then b.push k else b)

@[leanto] def loop (n : Nat) : Array Nat × Array Nat := loopGo n (#[], #[])

/-- A checksum of every function at size `n`, for `perf.pair*`. -/
def sumA (xs : Array Nat) : Nat := xs.foldl (fun a x => a * 31 % 1000000007 + x) 0

def check (w : String) (n : Nat) : Nat :=
  let es := (List.range n).map (· * 7 % 11)
  match w with
  | "pairFold" =>
    let (s, out) := run { log := #[], count := 0 } es.toArray
    sumA s.log + s.count + sumA out + out.size
  | "pairSplit" => let (a, b) := split es; sumA a + sumA b
  | "pairTwins" => let (a, b) := twins es; sumA a + 3 * sumA b
  | "pairSnapshots" =>
    let (cur, snaps) := snapshots es
    sumA cur + snaps.foldl (fun acc s => acc * 7 % 1000000007 + sumA s) 0
  | "pairNested" => let ((xs, k), ys) := nested es; sumA xs + k + sumA ys
  | "pairLoop" => let (a, b) := loop n; sumA a + sumA b
  | _ => 0

end Fixtures.PairFold
