import Leanto

/-!
# Probes for `leanto vectors` and `leanto eval` (tests/conformance/run.sh)

Identity functions over the integer types, so a vectors run's draws are
visible verbatim in the file (the argument is the result), and `sumTo`,
whose cost grows with its argument: a huge draw makes the Lean program
leanto runs die or hang, which the CLI must report as such (the function,
the draw, the exit), not as a missing `EncodeJson` instance.
-/

namespace Fixtures.VectorsProbe

@[leanto] def idNat (n : Nat) : Nat := n

@[leanto] def idInt (n : Int) : Int := n

@[leanto] def idUInt32 (n : UInt32) : UInt32 := n

@[leanto] def idUInt64 (n : UInt64) : UInt64 := n

/-- Sums `0, …, n-1` by building the whole list: hopeless on a huge `n`. -/
@[leanto] def sumTo (n : Nat) : Nat := (List.range n).foldl (.+.) 0

end Fixtures.VectorsProbe
