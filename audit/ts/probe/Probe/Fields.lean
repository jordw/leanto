import Probe.Common
/-! Field names that the generated code renames (Lower.lean `localBase`)
while Lean's JSON keeps them (Leanto/Json.lean `key`). -/
namespace Probe.Fields
open Probe

@[leanto] structure Rate where
  δ : Nat
  x' : Nat
  _hidden : Nat
  deriving Leanto.EncodeJson

@[leanto] def mk (n : Nat) : Rate := ⟨n, n + 1, n + 2⟩
@[leanto] def total (r : Rate) : Nat := r.δ + r.x' * 10 + r._hidden * 100

def cases : List String := [case "mk" [j 1] (mk 1), case "total" [j (mk 1)] (total (mk 1))]
#eval emit "Fields" cases
end Probe.Fields
