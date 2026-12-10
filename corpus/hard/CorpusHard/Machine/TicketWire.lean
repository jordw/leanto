import Leanto
import CorpusHard.Machine.Ticket

/-! # Machine: the ticket wire protocol (hard corpus, program 10)

The support desk's system sends a ticket's history as text lines, `hour|event`,
one per event, and expects the audit lines and the final status back. The
ticket rules are in `CorpusHard.Machine.Ticket`; this module is the wire format
and the reports built on it. It is a separate module because the wire format
parses hours with `String.toNat?`, which leanto does not yet lower (see the
report): the refusal is recorded, and the ticket rules stay measured.

Wire rules:

* A line is `hour|event`; the hour is a whole number of hours from the opening.
* `tick:<hour>` is a clock tick carried as an event; a bare `tick` is refused.
* A line that does not split into exactly two fields, or whose hour is not a
  whole number, is logged as malformed and does not move the ticket.
* The desk reads the escalation level and the status as names, never as
  numbers, so `escalationAfter` and `statusAfter` return names.

The desk's audit reports are built from the lines below, one line per wire
event, in order, so that the report can be checked line by line against the
history it came from.
-/

namespace TicketWire

open Ticket

/-- Splits `tick:<hour>` into its hour. -/
def tickHour (ev : String) : Option Nat :=
  if ev.startsWith "tick:" then (ev.drop 5).toNat? else none

/-- The hour of a wire line `hour|event`, if the hour is a whole number. -/
def lineHour (line : String) : Option Nat :=
  match line.splitOn "|" with
  | [h, _] => h.toNat?
  | _ => none

/-- The event of a wire line `hour|event`, if the line has exactly two fields. -/
def lineEvent (line : String) : Option String :=
  match line.splitOn "|" with
  | [_, ev] => some ev
  | _ => none

/-- Whether a wire line is well formed: two fields, a whole-number hour and a
non-empty event. -/
def wellFormed (line : String) : Bool :=
  match lineHour line, lineEvent line with
  | some _, some ev => !ev.isEmpty
  | _, _ => false

/-- Runs wire events, each `hour|event`, against a new ticket of a priority.
Returns the final ticket and the audit lines. A malformed event is logged and
skipped. -/
def runWire (p : Priority) : List String → Ticket × List String
  | [] => (Ticket.start p, [])
  | line :: rest =>
    let (t, out) := runWire p rest
    match line.splitOn "|" with
    | [h, ev] =>
      match h.toNat? with
      | some hour =>
        let (t', msg) := t.event hour ev
        (t', msg :: out)
      | none => (t, s!"malformed hour in {line}" :: out)
    | _ => (t, s!"malformed {line}" :: out)

/-- The escalation level after the wire events, by name. -/
@[leanto] def escalationAfter (prio : String) (events : List String) : Option String :=
  match Priority.ofName prio with
  | none => none
  | some p => some (escalationName (runWire p events).1.level)

/-- The audit lines for the wire events of a ticket. -/
@[leanto] def audit (prio : String) (events : List String) : List String :=
  match Priority.ofName prio with
  | none => ["unknown priority " ++ prio]
  | some p => (runWire p events).2

/-- The status name after the wire events. -/
@[leanto] def statusAfter (prio : String) (events : List String) : Option String :=
  match Priority.ofName prio with
  | none => none
  | some p => some (runWire p events).1.status.name

/-- The number of malformed lines in a wire history. -/
@[leanto] def malformedCount (prio : String) (events : List String) : Option Nat :=
  (Priority.ofName prio).map fun p => ((runWire p events).2.filter fun m => m.startsWith "malformed").length

/-- The hour a tick line carries, if it is a tick; `none` otherwise. -/
@[leanto] def tickAt (ev : String) : Option Nat := tickHour ev

/-- The number of well-formed lines in a wire history. -/
@[leanto] def wellFormedCount (events : List String) : Nat :=
  (events.filter wellFormed).length

/-- The hours of the well-formed lines, in order. -/
@[leanto] def hoursOf (events : List String) : List Nat :=
  events.filterMap lineHour

/-- The latest hour in a wire history, or 0 for an empty history. -/
@[leanto] def latestHour (events : List String) : Nat :=
  (hoursOf events).foldl max 0

/-- Whether the hours of a wire history never go backwards. A history that goes
backwards is accepted by the desk and reported, not refused. -/
@[leanto] def hoursAscending (events : List String) : Bool :=
  let hs := hoursOf events
  (hs.zip (hs.drop 1)).all fun (a, b) => a ≤ b

end TicketWire
