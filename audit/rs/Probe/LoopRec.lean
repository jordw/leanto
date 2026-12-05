import Leanto
/-! A `for` loop whose body builds a closure: the Rust printer writes the
loop as a self-recursive function (no `loop`), so it uses the host stack
once per iteration. Lean runs it as a loop. -/
namespace Probe.LoopRec

@[leanto] def loopCapture (n : Nat) : Nat := Id.run do
  let mut fs : List (Nat → Nat) := []
  for i in [0:n] do
    fs := (fun x => x + i) :: fs
  return fs.length

@[leanto] def report : List String := [toString (loopCapture 1000000)]

end Probe.LoopRec
