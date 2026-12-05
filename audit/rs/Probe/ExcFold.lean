import Leanto
namespace Probe.ExcFold
@[leanto] def validateAll (xs : List Nat) : Except String Nat :=
  xs.foldlM (fun acc x => if x > 100 then throw s!"big {x}" else pure (acc + x)) 0
@[leanto] def steps (xs : List Nat) : Except String (List Nat) := do
  let mut out := []
  for x in xs do
    if x == 0 then throw "zero"
    out := (100 / x) :: out
  return out.reverse
@[leanto] def report : List String :=
  [match validateAll (List.range 50) with | .ok n => toString n | .error e => e,
   match validateAll [1, 200, 3] with | .ok n => toString n | .error e => e,
   match steps [1, 2, 5] with | .ok l => toString l | .error e => e,
   match steps [1, 0] with | .ok l => toString l | .error e => e]
end Probe.ExcFold
