import Leanto

/-! Cost lint cases (`Leanto/CostLint.lean`, docs/costs.md "Cost lint").

`tests/lanes/build.sh` generates this module to TypeScript and compares
the cost lint's stderr with `tests/errors/CostLint.txt` (warnings) and
`tests/errors/CostLintError.txt` (the same hits under
`--cost-lint=error`, exit 1, nothing written). The `warn*` functions
must warn, the `ok*` functions must not, and `justified` must not: it
carries `@[leanto_cost_lint "<reason>"]`. This module is not imported
by `Fixtures.lean`: its warnings are the test. -/

namespace Fixtures.CostLint

/-! ### Must warn -/

/-- Append-at-end in a recursion (quadratic). -/
@[leanto] def warnAppendEnd : List Nat → List Nat
  | [] => []
  | x :: xs => warnAppendEnd xs ++ [x]

/-- Append-at-end in a fold (quadratic). -/
@[leanto] def warnAppendFold (xs : List Nat) : List Nat :=
  xs.foldl (fun acc x => acc ++ [x]) []

/-- String append-at-end in a recursion (quadratic). -/
@[leanto] def warnStrGo : Nat → String → String
  | 0, s => s
  | k + 1, s => warnStrGo k (s ++ toString s.length)

/-- String concat accumulation in a fold (quadratic). -/
@[leanto] def warnStrFold (xs : List String) : String :=
  xs.foldl (fun acc x => acc ++ x ++ toString acc.length) ""

/-- List indexing by a varying index in a loop (quadratic). -/
@[leanto] def warnIdxLoop (xs : List Nat) (i : Nat) (acc : Nat) : Nat :=
  if i < xs.length then warnIdxLoop xs (i + 1) (acc + xs[i]!) else acc
termination_by xs.length - i
decreasing_by omega

/-- `List.length` on every recursion step (quadratic). -/
@[leanto] def warnLenLoop (xs : List Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => xs.length + warnLenLoop xs n

/-- `List.contains` rescan in a fold (quadratic). -/
@[leanto] def warnContainsLoop (xs : List Nat) (ys : List Nat) : Nat :=
  ys.foldl (fun acc y => if xs.contains y then acc + 1 else acc) 0

/-- Exponential tree recursion (no memoisation). -/
@[leanto] def warnFib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => warnFib (n + 1) + warnFib n

/-- Array update in a loop while the old array is kept (a copy per
iteration in the generated code; TypeScript). -/
@[leanto] def warnPushShared (arr prev : Array Nat) : Nat → Nat
  | 0 => arr.size + prev.size
  | k + 1 => warnPushShared (arr.push k) arr k

/-! ### Must not warn (near misses) -/

/-- One append, outside any loop: linear. -/
@[leanto] def okAppendOnce (xs : List Nat) (x : Nat) : List Nat := xs ++ [x]

/-- Consing (and reversing by the recursion's unwinding): linear. -/
@[leanto] def okConsRev : List Nat → List Nat
  | [] => []
  | x :: xs => x :: okConsRev xs

/-- String append in a loop where the string is only appended to:
linear (a builder in most languages, a lazy rope in TypeScript). -/
@[leanto] def okStrAppend : Nat → String → String
  | 0, s => s
  | k + 1, s => okStrAppend k (s ++ "!")

/-- String `push` in a fold: leanto builds it in place. -/
@[leanto] def okStrFold (xs : List String) : String :=
  xs.foldl (fun acc _ => acc.push 'x') ""

/-- Array indexing in a loop: O(1) per step. -/
@[leanto] def okArrIdx (xs : Array Nat) (i : Nat) (acc : Nat) : Nat :=
  if i < xs.size then okArrIdx xs (i + 1) (acc + xs[i]!) else acc
termination_by xs.size - i
decreasing_by omega

/-- `List.length` once, outside any loop. -/
@[leanto] def okLenOnce (xs : List Nat) (n : Nat) : Nat := xs.length + n

/-- Reading the head in a loop: O(1) per step. -/
@[leanto] def okHeadLoop (xs : List Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => xs.headD 0 + okHeadLoop xs n

/-- The length of a fresh one-element list in a fold: O(1) per step. -/
@[leanto] def okLenFresh (xs : List Nat) : Nat :=
  xs.foldl (fun acc x => acc + [x].length) 0

/-- Array push in a loop with nothing else holding the array: leanto
updates it in place. -/
@[leanto] def okPushLoop (arr : Array Nat) : Nat → Array Nat
  | 0 => arr
  | k + 1 => okPushLoop (arr.push k) k

/-- One self-call per step: linear. -/
@[leanto] def okLinRec : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => okLinRec n (acc + n)

/-- Two self-calls, but on structurally smaller subtrees (not a
constant shrink), so not exponential: a tree walk. -/
inductive Tree where
  | leaf
  | node (left right : Tree)

@[leanto] def okTreeCount : Tree → Nat
  | .leaf => 0
  | .node l r => okTreeCount l + okTreeCount r + 1

/-! ### Must not warn (opt-out) -/

/-- Append-at-end, justified: the protocol bounds lists to 8 elements,
so the quadratic term is at most 8·8 operations; the alternative
(reverse at the end) would scramble the order-visible test vectors. -/
@[leanto, leanto_cost_lint "lists are bounded by 8 elements by the protocol, so the quadratic term is a small constant"]
def justified : List Nat → List Nat
  | [] => []
  | x :: xs => justified xs ++ [x]

end Fixtures.CostLint
