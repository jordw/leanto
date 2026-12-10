import Leanto
import Std.Data.HashMap

/-! # Scheduler: shift assignment (hard corpus, program 15)

A rota is a list of shifts to fill, and a list of staff. A shift needs a skill
(`nurse`, `porter`, `driver`) and a length in hours. A staff member has a skill
and a weekly capacity in hours. The assignment is greedy, in the order the
shifts are listed, which is how the rota is agreed with the unions: the earlier
shift gets the first eligible person.

Business rules:

* **Skill must match exactly.** A `porter` does not cover a `nurse` shift, even
  if the porter has capacity.
* **Capacity is never exceeded.** A person takes a shift only if the hours fit
  in what they have left this week. A shift that fits nobody is unfilled; it
  is reported, not split.
* **Ties go to the list order.** Among eligible people, the first in the staff
  list takes the shift. Nothing is randomised, so a rota can be reproduced.
* **Overlapping shifts.** Two shifts for the same person may not overlap in
  time. Overlap is checked on the assignment after it is made; a clash is
  reported as a conflict, and the later shift is not assigned.

Remaining capacity is kept in a `HashMap` by name. Its iteration order never
reaches the output: every answer is in the order of the input lists.
-/

namespace Shifts

open Std

/-- A shift to fill: an id, a skill, the hours, and its start and end hour on
the week's timeline. -/
structure Shift where
  id : String
  skill : String
  hours : Nat
  startHour : Nat
  endHour : Nat
  deriving Repr

/-- A staff member: a name, a skill and a weekly capacity in hours. -/
structure Person where
  name : String
  skill : String
  capacity : Nat
  deriving Repr

/-- The state of the greedy pass: what each person has left, and the
assignments made so far, most recent first. -/
structure Pass where
  left : HashMap String Nat
  taken : List (String × String × Nat × Nat)
  unfilled : List String
  conflicts : List String

/-- Whether two shifts overlap in time. -/
def overlaps (a b : Shift) : Bool :=
  a.startHour < b.endHour && b.startHour < a.endHour

/-- The shifts a person already holds, by id, from the assignments made. -/
def heldBy (taken : List (String × String × Nat × Nat)) (name : String) : List (String × Nat × Nat) :=
  taken.filterMap fun (who, sid, s, e) => if who == name then some (sid, s, e) else none

/-- Whether a shift clashes with the shifts a person already holds. -/
def clashes (taken : List (String × String × Nat × Nat)) (name : String) (sh : Shift) : Bool :=
  (heldBy taken name).any fun (_, s, e) => sh.startHour < e && s < sh.endHour

/-- The first person in the list who can take the shift, given what is left.
Skill must match, the hours must fit, and the shift must not clash. A clash
with the person's other shifts is recorded as a conflict on the way. -/
def pick (people : List Person) (left : HashMap String Nat) (taken : List (String × String × Nat × Nat))
    (sh : Shift) : Option String × Bool :=
  let eligible := people.filter fun p =>
    p.skill == sh.skill && (left.getD p.name 0) ≥ sh.hours
  match eligible with
  | [] => (none, false)
  | p :: _ =>
    if clashes taken p.name sh then (none, true)
    else (some p.name, false)

/-- One greedy step: a shift is either taken by the first eligible person, or
recorded as unfilled, or as a conflict when the only fit clashes. -/
def stepPass (people : List Person) (sh : Shift) (acc : Pass) : Pass :=
  match pick people acc.left acc.taken sh with
  | (some name, _) =>
    let left := acc.left.insert name (acc.left.getD name 0 - sh.hours)
    { acc with left, taken := acc.taken ++ [(name, sh.id, sh.startHour, sh.endHour)] }
  | (none, true) => { acc with conflicts := acc.conflicts ++ [sh.id] }
  | (none, false) => { acc with unfilled := acc.unfilled ++ [sh.id] }

/-- The starting capacities of the staff. -/
def initialLeft (people : List Person) : HashMap String Nat :=
  people.foldl (fun m p => m.insert p.name p.capacity) {}

/-- Runs the greedy pass over the shifts, in order. -/
def runPass (people : List Person) (shifts : List Shift) : Pass :=
  shifts.foldl (fun acc sh => stepPass people sh acc)
    { left := initialLeft people, taken := [], unfilled := [], conflicts := [] }

/-- Builds shifts from wire rows (id, skill, hours, start, end). -/
def shiftsOf (rows : List (String × String × Nat × Nat × Nat)) : List Shift :=
  rows.map fun (i, s, h, a, b) => { id := i, skill := s, hours := h, startHour := a, endHour := b }

/-- Builds staff from wire rows (name, skill, capacity). -/
def peopleOf (rows : List (String × String × Nat)) : List Person :=
  rows.map fun (n, s, c) => { name := n, skill := s, capacity := c }

/-- The assignments as (shift id, person), in shift order. -/
@[leanto] def assign (shifts : List (String × String × Nat × Nat × Nat)) (staff : List (String × String × Nat)) : List (String × String) :=
  ((runPass (peopleOf staff) (shiftsOf shifts)).taken).map fun (who, sid, _, _) => (sid, who)

/-- The shifts that no one could take, in shift order. -/
@[leanto] def unfilled (shifts : List (String × String × Nat × Nat × Nat)) (staff : List (String × String × Nat)) : List String :=
  (runPass (peopleOf staff) (shiftsOf shifts)).unfilled

/-- The shifts that fit the skill and hours of someone, but clash with a shift
that person already holds. -/
@[leanto] def conflicts (shifts : List (String × String × Nat × Nat × Nat)) (staff : List (String × String × Nat)) : List String :=
  (runPass (peopleOf staff) (shiftsOf shifts)).conflicts

/-- The hours each person is assigned, in staff order: capacity minus what is
left. -/
@[leanto] def loads (shifts : List (String × String × Nat × Nat × Nat)) (staff : List (String × String × Nat)) : List (String × Nat) :=
  let ps := peopleOf staff
  let left := (runPass ps (shiftsOf shifts)).left
  ps.map fun p => (p.name, p.capacity - left.getD p.name 0)

/-- The number of people who are assigned at least one shift. -/
@[leanto] def peopleWorking (shifts : List (String × String × Nat × Nat × Nat)) (staff : List (String × String × Nat)) : Nat :=
  ((loads shifts staff).filter fun (_, h) => h > 0).length

/-- Whether two shifts in a list overlap, for a host that checks a hand-made
rota before it is saved. -/
@[leanto] def anyOverlap (shifts : List (String × String × Nat × Nat × Nat)) : Bool :=
  let ss := shiftsOf shifts
  ss.any fun a => ss.any fun b => a.id != b.id && overlaps a b

/-- The total hours of the shifts that were not filled. -/
@[leanto] def unfilledHours (shifts : List (String × String × Nat × Nat × Nat)) (staff : List (String × String × Nat)) : Nat :=
  let ss := shiftsOf shifts
  let un := unfilled shifts staff
  (ss.filter fun s => un.contains s.id).foldl (fun acc s => acc + s.hours) 0

/-- The fill rate in percent: assigned shifts over all shifts, rounded down. -/
@[leanto] def fillPercent (shifts : List (String × String × Nat × Nat × Nat)) (staff : List (String × String × Nat)) : Nat :=
  if shifts.isEmpty then 100
  else (assign shifts staff).length * 100 / shifts.length

/-- A skill that has shifts but no person who can take any of them. -/
@[leanto] def skillGap (shifts : List (String × String × Nat × Nat × Nat)) (staff : List (String × String × Nat)) : Option String :=
  let skills := (shiftsOf shifts).map (·.skill)
  (skills.find? fun sk => !(staff.any fun (_, s, _) => s == sk)).map id

end Shifts
