import Leanto

/-! Lists built with `::` by a fold or loop nested in another, the inner
one's accumulator being the outer one's (Leanto/InPlace.lean, "Folds").
The shape from samples/Ruby's friction log (#1): a fold over events whose
step adds a few effects to the accumulator. Each must be linear in every
language, like a single fold: `perf.revFlat` and `perf.revFlatLoop`
(Fixtures/Perf.lean) time two; every function is replayed in all languages
at small `n` (`checkAt`, tests/vectors/NestedFold.lean). -/

namespace Fixtures.NestedFold

/-- The friction log's repro: two folds. -/
@[leanto] def revFlat (xss : List (List Nat)) : List Nat :=
  xss.foldl (fun acc xs => xs.foldl (fun acc x => x :: acc) acc) []

/-- The same with `for` loops. -/
@[leanto] def revFlatLoop (xss : List (List Nat)) : List Nat := Id.run do
  let mut acc := []
  for xs in xss do
    for x in xs do
      acc := x :: acc
  return acc

/-- Over arrays, and the result reversed (the usual accumulator). -/
@[leanto] def flatOrdered (xss : Array (Array Nat)) : List Nat :=
  (xss.foldl (fun acc xs => xs.foldl (fun acc x => (2 * x) :: acc) acc) []).reverse

/-- A step that returns its effects, folded with the accumulator in a pair. -/
def effects (e : Nat) : List Nat := if e % 3 == 0 then [] else [e, e + 1]

@[leanto] def runEffects (s : Nat) (es : List Nat) : Nat × List Nat :=
  let (s, out) := es.foldl (fun (s, out) e => (s + e, (effects e).foldl (fun acc x => x :: acc) out)) (s, [])
  (s, out.reverse)

/-- The inner fold's result read by the outer one in another way too: not
a builder (its head is read). -/
@[leanto] def revFlatPeek (xss : List (List Nat)) : List Nat :=
  xss.foldl (fun acc xs => let acc := xs.foldl (fun acc x => x :: acc) acc; acc.headD 0 :: acc) []

/-- Three levels. -/
@[leanto] def revFlat3 (xsss : List (List (List Nat))) : List Nat :=
  xsss.foldl (fun acc xss => xss.foldl (fun acc xs => xs.foldl (fun acc x => x :: acc) acc) acc) []

/-- A checksum of every function at size `n`. -/
def sumL (xs : List Nat) : Nat := xs.foldl (fun a x => a * 31 % 1000000007 + x) 0

def check (w : String) (n : Nat) : Nat :=
  let xss := (List.range n).map fun i => [i, i + 1]
  match w with
  | "revFlat" => sumL (revFlat xss) + (revFlat xss).length
  | "revFlatLoop" => sumL (revFlatLoop xss) + (revFlatLoop xss).length
  | "flatOrdered" => sumL (flatOrdered (xss.map List.toArray).toArray)
  | "runEffects" => let (s, out) := runEffects 1 (List.range n); s + sumL out
  | "revFlatPeek" => sumL (revFlatPeek xss)
  | "revFlat3" => sumL (revFlat3 ((List.range (n / 2)).map fun i => [[i], [i + 1, i + 2]]))
  | _ => 0

/-- `check`, for each language's tests (tests/vectors/NestedFold.lean). -/
@[leanto] def checkAt (w : String) (n : Leanto.Nat53) : String := toString (check w n.val)

/-- The names `check` knows, and the sizes the tests run them at. -/
def names : List String := ["revFlat", "revFlatLoop", "flatOrdered", "runEffects", "revFlatPeek", "revFlat3"]
def sizes : List Nat := [0, 1, 2, 3, 10, 101]

end Fixtures.NestedFold
