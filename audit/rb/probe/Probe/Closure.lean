import Leanto
import Std.Data.HashMap
namespace Probe.Closure

/-- closures capturing a tail-recursive function's parameter -/
def mkAddersGo (k : Nat) (acc : List (Nat → Nat)) : Nat → List (Nat → Nat)
  | 0 => acc
  | m + 1 => mkAddersGo (k + 1) ((fun x => x + k) :: acc) m

@[leanto] def adders (n : Nat) : List Nat :=
  (mkAddersGo 0 [] n).map (· 100)

/-- closures capturing a `for` loop's variable -/
@[leanto] def forAdders (n : Nat) : List Nat := Id.run do
  let mut fs : Array (Nat → Nat) := #[]
  for i in [0:n] do
    fs := fs.push (fun x => x + i)
  return fs.toList.map (· 100)

/-- closures capturing a mutable variable updated in a loop -/
@[leanto] def mutAdders (n : Nat) : List Nat := Id.run do
  let mut fs : Array (Nat → Nat) := #[]
  let mut j := 0
  for _ in [0:n] do
    fs := fs.push (fun x => x + j)
    j := j + 1
  return fs.toList.map (· 100)

end Probe.Closure

namespace Probe.Closure
open Std
/-- filtering by the loop variable over a list (the predicate captures `i`) -/
@[leanto] def countAbove (xs : List Nat) (n : Nat) : Nat := Id.run do
  let mut c := 0
  for i in [0:n] do
    c := c + (xs.filter (· > i)).length
  return c
end Probe.Closure
