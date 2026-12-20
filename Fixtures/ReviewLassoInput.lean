import Leanto

/-! A liveness counterexample's replay (`Machine.checkLasso`) takes only inputs
from the machine's `inputs` list: the same lasso, which takes the input
`false`, replays on a machine whose list has `false` and not on one whose list
lacks it. The two machines differ in nothing else; the build checks both
(`#guard`). -/

namespace Fixtures.ReviewLassoInput

open Leanto

def stepOf (s : Nat) (_ : Bool) : Option Nat := if s == 0 then some 1 else none

def withFalse : Machine Nat Bool := { init := 0, step := stepOf, inputs := [true, false] }
def withoutFalse : Machine Nat Bool := { init := 0, step := stepOf, inputs := [true] }

def never : Liveness Nat := ⟨"never", fun s => s == 5, none⟩

def lasso : Machine.LassoTrace Nat Bool :=
  { machine := "m", property := "never", triggerAt := 0,
    stem := [⟨0, none⟩, ⟨1, some false⟩], cycle := [] }

#guard withFalse.checkLasso never lasso
#guard !withoutFalse.checkLasso never lasso

end Fixtures.ReviewLassoInput
