import Leanto

/-! Scaling benchmarks for walking a `List` (docs/costs.md: `xs[i]?` on a
`List`, and `list_at`/`list_done`, a list walked by index). `perf.<name>`
(Fixtures/Perf.lean) times them in Lean and in every language. In Lean each
is linear in `n`; a language that reaches element `i` by walking `i` cells
from the head at every step (TypeScript's lists are linked: runtime.ts,
"Lists and options") would be quadratic, and `bin/test --perf` reports it.

- `listGet`: `n` lookups `xs[i % 64]?` on a list of length `n` (Lean's
  `List.get?Internal` walks `i % 64` cells).
- `forLet`: a `for` loop over a list bound by a `let` (the loop's index
  walks the list by position: Leanto/IR/ListCursors.lean).
- `forRead`: the same, with the list also read outside the loop. -/

namespace Fixtures.ListLoopPerf

/-- `xs[i % 64]?`, `n` times. -/
def listGetSum (xs : List Nat) (n : Nat) : Nat :=
  (List.range n).foldl (fun acc i => acc + (xs[i % 64]?).getD 0) 0

/-- The sum of `0 … n-1` by a `for` loop over a `let`-bound list. -/
def forLet (n : Nat) : Nat := Id.run do
  let xs := List.range n
  let mut acc := 0
  for x in xs do
    acc := acc + x
  return acc

/-- As `forLet`, with the list's length (read outside the loop) added. -/
def forRead (n : Nat) : Nat := Id.run do
  let xs := List.range n
  let mut acc := xs.length
  for x in xs do
    acc := acc + x % 7
  return acc + xs.length

/-- `perf.<w>` at `n`: a checksum. -/
def run (w : String) (n : Nat) : Nat :=
  match w with
  | "listGet" => listGetSum (List.range n) n
  | "forLet" => forLet n
  | "forRead" => forRead n
  | _ => 0

end Fixtures.ListLoopPerf
