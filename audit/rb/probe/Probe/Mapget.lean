import Leanto
import Std.Data.HashMap
open Std
namespace Probe.Mapget

def build (n : Nat) : HashMap Nat Nat := (List.range n).foldl (fun m k => m.insert k (k % 7)) {}

/-- `m[k]` with a membership proof (`HashMap.get`) -/
@[leanto] def sumGet (n : Nat) : Nat :=
  let m := build n
  (List.range n).foldl (fun acc k => if h : k ∈ m then acc + m[k] else acc) 0
/-- `m[k]?` -/
@[leanto] def sumOpt (n : Nat) : Nat :=
  let m := build n
  (List.range n).foldl (fun acc k => acc + (m[k]?).getD 0) 0

end Probe.Mapget
