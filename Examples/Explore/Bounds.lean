import Leanto.Explore.Core

/-!
# The explorer's storage bounds

`bfs` stores each state's parent pointer in 6 bytes: a 4-byte state index
and a 2-byte position in the parent's event list (`Leanto.Explore.Core`,
"Compact storage"). A state with more events than that position holds must
stop the search with an error, not store a wrapped position that replays a
different event. `wide k`: one initial state with `k` events, each to a new
state; the last of those, `k`, has one event, to `k + 1`. The run to `k + 1`
stores the event at position `k - 1`.
-/

namespace Examples.Explore.Bounds
open Leanto.Explore

def wide (k : Nat) : Model Nat Nat where
  name := s!"wide {k}"
  init := [0]
  events s := if s == 0 then List.range k |>.map (· + 1) else if s == k then [k + 1] else []
  step _ e := e
  showEvent e := toString e
  showState s := [toString s]

/-- The run to state `k + 1`: its events, or the error. -/
def lastRun (k : Nat) : IO String := do
  try
    let (t, _) ← bfs (wide k) {} { goal := fun _ _ s' => s' == k + 1 }
    return match t with
      | some t => s!"{t.steps.map (·.1)}"
      | none => "none"
  catch e => return s!"error: {e}"

/-- info: "#[65536, 65537]" -/
#guard_msgs in
#eval lastRun 65536

/-- info: "error: a state with more than 65536 events: not supported" -/
#guard_msgs in
#eval lastRun 65537

end Examples.Explore.Bounds
