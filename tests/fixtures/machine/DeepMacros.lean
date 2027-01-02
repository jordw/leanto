import Leanto
/-! What writes the long expressions of TooDeep.lean and NotTooDeep.lean. -/
namespace Fixtures.Deep
open Lean

/-- `f 0 (f 1 (⋯ z))`, `n` of them. -/
def nested (n : Nat) (f : Nat → Term → MacroM Term) (z : Term) : MacroM Term := (List.range n).foldrM f z
macro "sum! " n:num x:ident : term => do nested n.getNat (fun i r => `($x * $(quote i) + $r)) (← `(1))
macro "pick! " n:num x:ident : term => do nested n.getNat (fun i r => `(if $x == $(quote i) then $(quote (i * 7)) else $r)) (← `(0))
macro "lets! " n:num x:ident : term => do nested n.getNat (fun i r => `(let $x := $x * 2 + $(quote i); $r)) x

end Fixtures.Deep
