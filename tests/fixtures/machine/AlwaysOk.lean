import Leanto
/-! An `Except` that is always `ok`, whose error Rust has to be told the type of. -/
namespace Machine.AlwaysOk
def on : Bool := true
@[leanto] def good (n : Nat) : Nat := let m : Except String Nat := if n > 3 then .ok n else .ok 1; match m with | .ok k => k | .error e => e.length
@[leanto] def checked (n : Nat) : Except String Nat := do
  let k ← (if on then pure (n + 1) else throw "off")
  return k * 2
end Machine.AlwaysOk
