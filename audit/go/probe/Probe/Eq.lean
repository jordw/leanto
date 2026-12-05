import Leanto
import Std.Data.HashMap
import Std.Data.HashSet
/-! Equality, map keys and comparability in Go. -/
namespace Probe.Eq
open Std

@[leanto] structure Row where
  name : String
  tags : List Nat
  deriving BEq, Hashable, Repr

-- `List.contains` on structures with a list field (Go: slices.Contains needs comparable)
@[leanto] def hasRow (rs : List Row) (r : Row) : Bool := rs.contains r

-- structural `==` on such a structure
@[leanto] def sameRow (a b : Row) : Bool := a == b

@[leanto] inductive Shape where
  | dot
  | poly (pts : List Nat)
  deriving BEq, Hashable, Repr

@[leanto] def hasShape (xs : List Shape) (s : Shape) : Bool := xs.contains s
@[leanto] def sameShape (a b : Shape) : Bool := a == b

-- a HashSet of an inductive with a list field (Go map key: an interface)

-- a HashMap keyed by a structure with a list field

-- generic code with BEq / Hashable
@[leanto] def hasG {α : Type} [BEq α] (xs : List α) (x : α) : Bool := xs.contains x
@[leanto] def useG (xs : List Nat) : Bool × Bool := (hasG xs 3, hasG [[1],[2]] [2])

-- Lists as keys

#eval (hasRow [⟨"a", [1]⟩] ⟨"a", [1]⟩, sameRow ⟨"a", [1]⟩ ⟨"a", [1]⟩,
  hasShape [.dot, .poly [1, 2]] (.poly [1, 2]), sameShape (.poly [1]) (.poly [1]),
  useG [1, 2, 3, 3])
end Probe.Eq
