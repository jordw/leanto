/-! Loops whose body builds a closure over the loop's variables (Rust audit
R5: such functions stayed recursive, one host stack frame per iteration).
Each closure must see the value of its own iteration. Replayed as
`loopfn.*` in every language (tests/vectors/Cases.lean, 200 iterations: the
other languages keep these functions recursive, since their closures see a
reassigned variable's later values), and at 300,000 iterations in Rust
(tests/vectors/LoopClosures.lean, tests/rs/tests/loop_closures.rs), where
they are loops. -/

namespace Fixtures.LoopClosures

/-- A `for` loop: each closure captures the loop index. -/
def capIndex (n : Nat) : List (Nat → Nat) := Id.run do
  let mut fs : List (Nat → Nat) := []
  for i in [0:n] do
    fs := (fun x => x + i) :: fs
  return fs

/-- A local of the loop body, captured. -/
def capLocal (n : Nat) : List (Nat → Nat) := Id.run do
  let mut fs : List (Nat → Nat) := []
  for i in [0:n] do
    let j := 2 * i + 1
    fs := (fun x => x * j) :: fs
  return fs

/-- A tail-recursive function whose closure captures an accumulator. -/
def capAcc (acc : Nat) (fs : List (Nat → Nat)) : Nat → List (Nat → Nat)
  | 0 => fs
  | k + 1 => capAcc (acc + k) ((fun x => x + acc) :: fs) k

/-- Applies each closure to 1 and sums the results, with the first three. -/
def summary (fs : List (Nat → Nat)) : String :=
  s!"{fs.length} {(fs.map (· 1)).foldl (· + ·) 0} {(fs.take 3).map (· 1)}"

def runLoopFns (w : String) (n : Nat) : String :=
  match w with
  | "index" => summary (capIndex n)
  | "local" => summary (capLocal n)
  | "acc" => summary (capAcc 0 [] n)
  | _ => "bad which"

end Fixtures.LoopClosures
