import Leanto
/-! Preconditions that are proofs in Lean are erased in the Rust API. -/
namespace Probe.Pre
@[leanto] def getAt (xs : Array Nat) (i : Nat) (h : i < xs.size) : Nat := xs[i]
@[leanto] def finGet (xs : Array Nat) (i : Fin xs.size) : Nat := xs[i]
@[leanto] def pos (n : {k : Nat // 0 < k}) : Nat := 100 / n.val
@[leanto] def report : List String := [toString (getAt #[1, 2] 1 (by decide)), toString (pos ⟨4, by decide⟩)]
end Probe.Pre
