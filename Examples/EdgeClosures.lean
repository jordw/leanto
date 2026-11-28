import Leanto

/-!
Edge cases first written for the Python backend (tests/py/edge_test.py; generated with
`leanto gen Examples.EdgeClosures`, not part of `Examples`): closures created in a
loop, and the Lean semantics of plan.md §3.4 on extreme inputs. Expected
values in the test come from `#eval` of these functions.
-/

namespace Examples.EdgeClosures

/-- A loop (self tail call over a list) whose closures capture the head of
their own iteration: each must keep its own `x`. -/
@[leanto] def addersOf : List Nat → List (Nat → Nat) → List (Nat → Nat)
  | [], acc => acc
  | x :: xs, acc => addersOf xs ((fun y => y + x) :: acc)

/-- The same with a closure whose body is more than one expression. -/
@[leanto] def pickersOf : List Nat → List (Nat → Nat) → List (Nat → Nat)
  | [], acc => acc
  | x :: xs, acc =>
    let k := x * 2
    pickersOf xs ((fun y => if y < x then k else y + k) :: acc)

@[leanto] def applyAll (fs : List (Nat → Nat)) (y : Nat) : List Nat := fs.map (· y)

@[leanto] def intDivMod (a b : Int) : Int × Int := (a / b, a % b)

@[leanto] def natOps (a b : Nat) : Nat × Nat × Nat := (a - b, a / b, a % b)

@[leanto] def shifts64 (a k : UInt64) : UInt64 × UInt64 := (a <<< k, a >>> k)

@[leanto] def ops8 (a b : UInt8) : UInt8 × UInt8 × UInt8 × UInt8 :=
  (a <<< b, a - b, a * b, ~~~a)

@[leanto] def strLen (s : String) : Nat := s.length

end Examples.EdgeClosures
