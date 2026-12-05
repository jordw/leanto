import Leanto
import Std.Data.HashMap
/-! Values host code builds or keeps: a map inside a structure, enums and
unions, Nat fields. -/
namespace Probe.Host
open Std

@[leanto] structure Reg where
  m : HashMap String Nat
  owner : String

@[leanto] def mkReg (m : HashMap String Nat) (owner : String) : Reg := ⟨m, owner⟩
@[leanto] def regGet (r : Reg) (k : String) : Nat := r.m.getD k 0
@[leanto] def regAdd (r : Reg) (k : String) (v : Nat) : Reg := { r with m := r.m.insert k v }

@[leanto] inductive Color where
  | red | green
  deriving BEq, Repr

@[leanto] def colorCode : Color → Nat
  | .red => 1 | .green => 2

@[leanto] inductive Shape where
  | circle (r : Nat)
  | square (s : Nat)

@[leanto] def area : Shape → Nat
  | .circle r => 3 * r * r
  | .square s => s * s

@[leanto] structure Item where
  name : String
  qty : Nat
  deriving BEq, Hashable

/-- `qty - 1` truncates at zero in Lean. -/
@[leanto] def dec (i : Item) : Nat := i.qty - 1

@[leanto] def countKeys (xs : List Item) : Nat := (HashSet.ofList xs).size

/-- Nested options at the boundary. -/
@[leanto] def nest (n : Nat) : Option (Option Nat) := if n == 0 then none else if n == 1 then some none else some (some n)

def showNest : Option (Option Nat) → String
  | none => "none"
  | some none => "some none"
  | some (some k) => s!"some {k}"

@[leanto] def report : String :=
  s!"nest = {[0, 1, 2].map fun n => showNest (nest n)}\n" ++
  s!"dec = {dec ⟨"a", 0⟩}\n"

#eval IO.print report

end Probe.Host
