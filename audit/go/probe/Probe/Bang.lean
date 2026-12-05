import Leanto
/-! The `!` accessors out of range: Lean prints a PANIC message and goes on
with the default (docs/limitations.md says the generated code does too). -/
namespace Probe.Bang
@[leanto] def listBang (xs : List Nat) (i : Nat) : Nat := xs[i]!
@[leanto] def arrBang (xs : Array Nat) (i : Nat) : Nat := xs[i]!
@[leanto] def headBang (xs : List Nat) : Nat := xs.head!
@[leanto] def optBang (o : Option Nat) : Nat := o.get!
@[leanto] def setBang (xs : Array Nat) (i : Nat) : Array Nat := xs.set! i 5
#eval listBang [1] 3
#eval arrBang #[1] 3
#eval headBang []
#eval optBang none
#eval setBang #[1] 3
end Probe.Bang
