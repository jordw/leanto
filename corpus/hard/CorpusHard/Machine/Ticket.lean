import Leanto

/-! # Machine: support tickets and their SLA clock (hard corpus, program 9)

A support ticket is opened with a priority (`low`, `normal`, `high`,
`critical`). Its service-level agreement (SLA) gives a time to first response
and a time to resolution, in hours, by priority. The ticket's clock runs in
business hours on the ticket's own timeline: the host sends the hour of each
event as a `Nat` counted from the ticket's opening.

Business rules:

* **Targets.** Response targets are 1, 4, 8 and 24 hours for critical, high,
  normal and low. Resolution targets are 4, 24, 72 and 168 hours.
* **Waiting for the customer stops the clock.** While a ticket is `waiting`,
  the time it spends there is not counted against either target.
* **Escalation.** A ticket that breaches a target is escalated one level per
  breach: a first breach goes to the team lead, a second to the duty manager,
  a third to the director. Escalation never goes down.
* **Closure.** A `resolved` ticket is `closed` automatically after 72 hours
  unless the customer reopens it; a `closed` ticket is final.
* Events are `respond`, `wait`, `resume`, `resolve`, `reopen`, `tick`
  (time passes; the hour is carried by the event's text: `tick:<hour>`).

The functions are pure: a host calls `run` with the events it received and
stores the state and the audit lines it returns.
-/

namespace Ticket

/-- A ticket's priority. -/
inductive Priority where
  | low
  | normal
  | high
  | critical
  deriving DecidableEq, Repr

/-- A priority from its name. -/
def Priority.ofName : String → Option Priority
  | "low" => some .low
  | "normal" => some .normal
  | "high" => some .high
  | "critical" => some .critical
  | _ => none

/-- The response target in hours. -/
def Priority.responseHours : Priority → Nat
  | .critical => 1
  | .high => 4
  | .normal => 8
  | .low => 24

/-- The resolution target in hours. -/
def Priority.resolveHours : Priority → Nat
  | .critical => 4
  | .high => 24
  | .normal => 72
  | .low => 168

/-- The states a ticket can be in. -/
inductive Status where
  | opened
  | waiting
  | resolved
  | closed
  deriving DecidableEq, Repr

/-- A status's name. -/
def Status.name : Status → String
  | .opened => "open"
  | .waiting => "waiting"
  | .resolved => "resolved"
  | .closed => "closed"

/-- The escalation level: 0 is the agent, then the team lead, the duty manager
and the director. -/
def escalationName : Nat → String
  | 0 => "agent"
  | 1 => "team-lead"
  | 2 => "duty-manager"
  | _ => "director"

/-- The ticket. Times are hours from the opening. Clock fields count the hours
the ticket has been running (not waiting) toward each target. -/
structure Ticket where
  priority : Priority
  status : Status
  now : Nat
  responded : Bool
  respondClock : Nat
  resolveClock : Nat
  waitingSince : Option Nat
  resolvedAt : Option Nat
  breaches : Nat
  deriving Repr

/-- A new ticket at hour 0. -/
def Ticket.start (p : Priority) : Ticket :=
  { priority := p, status := .opened, now := 0, responded := false, respondClock := 0,
    resolveClock := 0, waitingSince := none, resolvedAt := none, breaches := 0 }

/-- The breaches a ticket has so far, as a level: one per breached target, at
most three. -/
def Ticket.level (t : Ticket) : Nat := min 3 t.breaches

/-- Counts the hours from `t.now` to `hour` against the running clocks, and
notes a breach when a target is first passed. Waiting hours are not counted. -/
def Ticket.advanceTo (t : Ticket) (hour : Nat) : Ticket :=
  if hour ≤ t.now then t
  else
    let dt := hour - t.now
    let running := t.status == .opened
    let rc := if running && !t.responded then t.respondClock + dt else t.respondClock
    let lc := if running then t.resolveClock + dt else t.resolveClock
    let newBreach := (decide (rc > t.priority.responseHours) && decide (t.respondClock ≤ t.priority.responseHours)
      && !t.responded)
      || (decide (lc > t.priority.resolveHours) && decide (t.resolveClock ≤ t.priority.resolveHours)
      && running)
    let b := if newBreach then t.breaches + 1 else t.breaches
    { t with now := hour, respondClock := rc, resolveClock := lc, breaches := b }

/-- The effect of an event at an hour, as a new ticket. -/
def Ticket.event (t : Ticket) (hour : Nat) (ev : String) : Ticket × String :=
  let t := t.advanceTo hour
  if ev == "respond" then
    if t.responded then (t, "respond: already responded")
    else ({ t with responded := true }, s!"respond at {hour}")
  else if ev == "wait" then
    if t.status == .opened then ({ t with status := .waiting, waitingSince := some hour }, s!"wait at {hour}")
    else (t, s!"wait refused: {t.status.name}")
  else if ev == "resume" then
    if t.status == .waiting then ({ t with status := .opened, waitingSince := none }, s!"resume at {hour}")
    else (t, s!"resume refused: {t.status.name}")
  else if ev == "resolve" then
    if t.status == .opened || t.status == .waiting then
      ({ t with status := .resolved, resolvedAt := some hour }, s!"resolve at {hour}")
    else (t, s!"resolve refused: {t.status.name}")
  else if ev == "reopen" then
    if t.status == .resolved then ({ t with status := .opened, resolvedAt := none }, s!"reopen at {hour}")
    else (t, s!"reopen refused: {t.status.name}")
  else if ev == "tick" then
    match t.resolvedAt with
    | some r =>
      if t.status == .resolved && hour ≥ r + 72 then ({ t with status := .closed }, s!"closed at {hour}")
      else (t, s!"tick at {hour}")
    | none => (t, s!"tick at {hour}")
  else (t, s!"unknown event {ev}")

/-- The response target of a priority, in hours (0 for an unknown priority). -/
@[leanto] def responseTarget (prio : String) : Nat :=
  match Priority.ofName prio with
  | some p => p.responseHours
  | none => 0

/-- The resolution target of a priority, in hours (0 for an unknown priority). -/
@[leanto] def resolveTarget (prio : String) : Nat :=
  match Priority.ofName prio with
  | some p => p.resolveHours
  | none => 0

/-- Whether a ticket opened at `openedAt` with the given priority has its
response target at or before `now`, with no response. -/
@[leanto] def responseOverdue (prio : String) (openedAt now : Nat) : Option Bool :=
  (Priority.ofName prio).map fun p => decide (now ≥ openedAt + p.responseHours)

/-- The hour a ticket's resolution is due, from its opening hour. -/
@[leanto] def resolutionDue (prio : String) (openedAt : Nat) : Option Nat :=
  (Priority.ofName prio).map fun p => openedAt + p.resolveHours

/-- The hour a resolved ticket closes, if it was resolved at `resolvedAt`. -/
@[leanto] def closesAt (resolvedAt : Nat) : Nat := resolvedAt + 72

/-- The name of the escalation level for a number of breaches. -/
@[leanto] def levelName (breaches : Nat) : String := escalationName (min 3 breaches)

end Ticket
