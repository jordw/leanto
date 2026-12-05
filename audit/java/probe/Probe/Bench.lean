import Leanto

/-! Microbenchmarks: the same functions timed in compiled Lean (`lake exe bench`,
Probe/BenchMain.lean) and in generated Java (harness/ProbeBench.java). -/
namespace Probe.Bench

/-- Collatz steps of `x`, at most `fuel`. -/
def steps (fuel x acc : Nat) : Nat :=
  match fuel with
  | 0 => acc
  | f + 1 => if x ≤ 1 then acc else steps f (if x % 2 == 0 then x / 2 else 3 * x + 1) (acc + 1)

/-- Collatz steps summed over `1..n`, in `Nat` (BigInteger in Java). -/
@[leanto] def collatz (n : Nat) : Nat := Id.run do
  let mut total := 0
  for i in [1:n+1] do
    total := total + steps 1000 i 0
  return total

def steps64 (fuel : Nat) (x acc : UInt64) : UInt64 :=
  match fuel with
  | 0 => acc
  | f + 1 => if x ≤ 1 then acc else steps64 f (if x % 2 == 0 then x / 2 else 3 * x + 1) (acc + 1)

/-- The same in `UInt64` (`long` in Java). -/
@[leanto] def collatz64 (n : Nat) : UInt64 := Id.run do
  let mut total : UInt64 := 0
  for i in [1:n+1] do
    total := total + steps64 1000 i.toUInt64 0
  return total

/-- The digits of `s`, walking its valid positions with `get` and `next`. -/
def digitsGo (s : String) (p : s.Pos) (acc : Nat) : Nat → Nat
  | 0 => acc
  | k + 1 =>
    if h : p = s.endPos then acc
    else digitsGo s (p.next h) (if (p.get h).isDigit then acc + 1 else acc) k

/-- Digits of a string of `n` characters, some of them non-ASCII. -/
@[leanto] def digits (s : String) : Nat := digitsGo s s.startPos 0 (s.length + 1)

/-- A sum by index over an array. -/
@[leanto] def sumIdx (xs : Array Nat) : Nat := Id.run do
  let mut s := 0
  for h : i in [0:xs.size] do
    s := s + xs[i]
  return s

/-- A sum by `match` on a list. -/
@[leanto] def sumRec : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumRec xs

end Probe.Bench
