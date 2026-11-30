import Leanto

/-!
# Calendar dates

A date is a proleptic Gregorian `(year, month, day)`; time is counted in
whole days since 1970-01-01 (the day number). Billing periods run from one
date to the same date a month or a year later. When that day does not exist
the period ends on the last day of the month: Jan 31 + 1 month is Feb 28 (or
29). No time zones and no times of day: the host decides which calendar day
"now" is.

The day-number conversions are Howard Hinnant's `days_from_civil` and
`civil_from_days`, for dates from 1970 on.
-/

namespace Billing

@[leanto] structure Date where
  year : Nat
  month : Nat
  day : Nat
  deriving BEq, DecidableEq, Repr, Inhabited

@[leanto] def isLeap (y : Nat) : Bool := y % 4 == 0 && (y % 100 != 0 || y % 400 == 0)

@[leanto] def daysInMonth (y m : Nat) : Nat :=
  if m == 2 then (if isLeap y then 29 else 28)
  else if m == 4 || m == 6 || m == 9 || m == 11 then 30
  else 31

/-- A real calendar date. -/
@[leanto] def Date.valid (d : Date) : Bool :=
  1 ≤ d.month && d.month ≤ 12 && 1 ≤ d.day && d.day ≤ daysInMonth d.year d.month

/-- Days since 1970-01-01. -/
@[leanto] def Date.toDays (d : Date) : Nat :=
  let y := if d.month ≤ 2 then d.year - 1 else d.year
  let era := y / 400
  let yoe := y - era * 400
  let mp := if d.month > 2 then d.month - 3 else d.month + 9
  let doy := (153 * mp + 2) / 5 + d.day - 1
  let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + doe - 719468

/-- The date `n` days after 1970-01-01. -/
@[leanto] def Date.ofDays (n : Nat) : Date :=
  let z := n + 719468
  let era := z / 146097
  let doe := z - era * 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let day := doy - (153 * mp + 2) / 5 + 1
  let month := if mp < 10 then mp + 3 else mp - 9
  let year := yoe + era * 400 + (if month ≤ 2 then 1 else 0)
  { year, month, day }

/-- `k` months later, the day clamped to the end of the month. -/
@[leanto] def Date.addMonths (d : Date) (k : Nat) : Date :=
  let m0 := d.month - 1 + k
  let year := d.year + m0 / 12
  let month := m0 % 12 + 1
  { year, month, day := min d.day (daysInMonth year month) }

def pad2 (n : Nat) : String := if n < 10 then "0" ++ toString n else toString n

/-- `2026-02-28`. -/
@[leanto] def Date.toString (d : Date) : String :=
  s!"{d.year}-{pad2 d.month}-{pad2 d.day}"

/-- The value of a string of decimal digits (`none` if empty or not digits).
Stricter than `String.toNat?`, which also accepts `_` between digits
(`"0_1"` is 1): a date is digits only. -/
@[leanto] def parseDigits (s : String) : Option Nat :=
  let cs := s.toList
  if cs.isEmpty || !cs.all Char.isDigit then none
  else some (cs.foldl (fun n c => n * 10 + (c.toNat - '0'.toNat)) 0)

/-- The day number of a date written `YYYY-MM-DD`, if it is one. -/
@[leanto] def parseDate (s : String) : Option Nat :=
  match s.splitOn "-" with
  | [y, m, d] =>
    match parseDigits y, parseDigits m, parseDigits d with
    | some year, some month, some day =>
      let date : Date := { year, month, day }
      if y.length == 4 && m.length == 2 && d.length == 2 && year ≥ 1970 && date.valid then
        some date.toDays
      else none
    | _, _, _ => none
  | _ => none

end Billing
