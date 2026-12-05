import Leanto
/-! `Array.modify` in a `for` loop: Lean's own `modify` (which sets the slot to
`unsafeCast ()` before calling `f`, to keep the array unique) is inlined into
the loop, and the Rust printer writes `b.set(&i, ())` on a `List<Nat>`. -/
namespace Probe.Modify

/-- `modify` in a loop. -/
@[leanto] def modifyLoop (n : Nat) : Nat := Id.run do
  let mut arr := (List.replicate n 0).toArray
  for i in [0:n] do
    arr := arr.modify i (· + 1)
  return arr.size + arr[n / 2]!

@[leanto] def report : List String := [toString (modifyLoop 10)]

end Probe.Modify
