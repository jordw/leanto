---
section: Breaking
---
- Ruby: a structure field named like a Ruby keyword keeps its name, since
  `Data` allows it: Lean's `«end»` is `b.end`, `Booking.new(end: 11)`,
  `b.with(end: 12)` and `Booking.members` has `:end` (was `end_`). Fields
  named like a method every object has (`class`, `hash`, `then`) still get
  a `_`. **Migration:** rename `end_` (and `def_`, `if_`, `begin_`, … for
  other keyword fields) to the plain name in calls, keyword arguments and
  RBS-typed code; in a pattern bind it to another name (`in
  Booking(start:, end: stop)`). Error messages and the JSON key (`"end"`)
  now agree with the member (samples/Ruby #7).
- All languages: a parameter Lean names itself (`x✝`: a function that
  takes its last argument apart with `match`, `def step (s : State) :
  Event → … | .request … => …`) is named after its type when that is a
  structure or inductive: `step(s, event)` and argument errors say `event`
  (was `x`). **Migration:** only for callers that pass it by name
  (Python's `step(s, x=…)`); positional calls are unchanged
  (Fixtures/BookingNames.lean; samples/Ruby #8).
