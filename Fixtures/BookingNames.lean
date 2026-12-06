import Leanto

/-! Names from samples/Ruby's friction log (#7, #8, #9): a field named
`«end»` (a Ruby keyword: Ruby's `Data` keeps it as `end`), a function that
takes its last argument apart with a `match` (Lean names that parameter
`x✝`; generated code names it after its type, `event`), and an enum whose
constructor is camelCase in Lean and JSON (`"overCapacity"`) and a symbol
in Ruby (`:over_capacity`). tests/vectors/BookingNames.lean has Lean's
results and JSON; tests/rb/booking_names_test.rb checks the Ruby names. -/

namespace Fixtures.BookingNames

structure Slot where
  start : Nat
  «end» : Nat
  deriving Repr, BEq

inductive Event where
  | book (start «end» : Nat)
  | cancel (index : Nat)
  deriving Repr, BEq

inductive Why where
  | overCapacity
  | emptyInterval
  deriving Repr, BEq

/-- At most 3 slots; a slot must not be empty. -/
@[leanto] def step (slots : List Slot) : Event → Except Why (List Slot)
  | .book a b =>
    if b ≤ a then .error .emptyInterval
    else if slots.length ≥ 3 then .error .overCapacity
    else .ok (slots ++ [{ start := a, «end» := b }])
  | .cancel i => .ok (slots.eraseIdx i)

@[leanto] def width (s : Slot) : Nat := s.«end» - s.start

@[leanto] def mkSlot (start «end» : Nat) : Slot := { start, «end» }

/-- The events the tests run, in order, from no slots. -/
def events : List Event :=
  [.book 1 3, .book 5 5, .book 2 9, .cancel 0, .book 4 6, .book 7 8, .book 0 1]

end Fixtures.BookingNames
