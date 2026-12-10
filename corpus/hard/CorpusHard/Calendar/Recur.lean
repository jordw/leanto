import Leanto

/-! # Calendar: recurring events (hard corpus, program 13)

A scheduler stores a recurring event as a rule and a start date, and must
answer questions such as "how many occurrences fall between two dates" and
"which weekday is this date" without storing every occurrence. Dates are
Gregorian (year, month, day) with years from 1 on; a date is also a day number
(days since 0000-03-01, the proleptic calendar's day count), so a difference of
two dates is a difference of two numbers.

Business rules:

* **Monthly on a day that does not exist** (the 31st in April) does not
  happen that month. It is not moved to the last day: the schedule skips the
  month. A payroll that means "last day" must say so with a different rule.
* **Weekdays are Monday-first.** Monday is 0, Sunday is 6, in every answer.
* **Ranges are inclusive** at both ends, as the scheduler's users read them.
* **Every-N-days counts from the start date**, so the first occurrence is the
  start itself.
* A rule that names an impossible date (month 13, day 0, February 30) is
  refused (`none`), never clamped.

Day numbers are computed by a fixed civil-date formula; the weekday of the
1970-01-01 anchor is fixed (a Thursday), so every weekday is derived from it.
-/

namespace Recur

/-- Whether a year, month and day form a date of the Gregorian calendar. -/
def validDate (y m d : Nat) : Bool :=
  y ≥ 1 && m ≥ 1 && m ≤ 12 && d ≥ 1 && d ≤ monthLength y m
where
  /-- The number of days in a month of a year (`m` in 1..12). -/
  monthLength (y m : Nat) : Nat :=
    match m with
    | 2 => if (y % 4 == 0 && y % 100 != 0) || y % 400 == 0 then 29 else 28
    | 4 | 6 | 9 | 11 => 30
    | _ => 31

/-- The day number of a date (days since 0000-03-01, where March is the first
month of the civil year). Requires a valid date. -/
def dayNumber (y m d : Nat) : Nat :=
  let y' := if m ≤ 2 then y - 1 else y
  let era := y' / 400
  let yoe := y' % 400
  let mp := if m > 2 then m - 3 else m + 9
  let doy := (153 * mp + 2) / 5 + d - 1
  let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + doe

/-- The day number of 1970-01-01, the anchor of the weekday calculation. -/
def anchor : Nat := dayNumber 1970 1 1

/-- The weekday of a day number, Monday = 0 … Sunday = 6. The anchor day is a
Thursday (3). -/
def weekdayOfNumber (n : Nat) : Nat :=
  (n + 7 - anchor % 7 + 3) % 7

/-- The weekday of a date, Monday-first, if the date is valid. -/
@[leanto] def weekday (y m d : Nat) : Option Nat :=
  if validDate y m d then some (weekdayOfNumber (dayNumber y m d)) else none

/-- Whether a date is a business day: Monday to Friday, and not in the
supplied list of holidays (day numbers). -/
@[leanto] def isBusinessDay (y m d : Nat) (holidays : List Nat) : Option Bool :=
  if validDate y m d then
    let n := dayNumber y m d
    some (weekdayOfNumber n < 5 && !holidays.contains n)
  else none

/-- The number of days from one date to another, if both are valid and the
first is not later than the second. -/
@[leanto] def daysBetween (y1 m1 d1 y2 m2 d2 : Nat) : Option Nat :=
  if validDate y1 m1 d1 && validDate y2 m2 d2 && dayNumber y1 m1 d1 ≤ dayNumber y2 m2 d2 then
    some (dayNumber y2 m2 d2 - dayNumber y1 m1 d1)
  else none

/-- The number of occurrences of an every-`step`-days rule from the start date
through the end date, both inclusive. The start is the first occurrence. -/
@[leanto] def everyNDays (y m d : Nat) (step : Nat) (y2 m2 d2 : Nat) : Option Nat :=
  if step == 0 || !validDate y m d || !validDate y2 m2 d2 then none
  else
    let s := dayNumber y m d
    let e := dayNumber y2 m2 d2
    if e < s then some 0 else some ((e - s) / step + 1)

/-- The months from `(y, m)` to `(y2, m2)`, inclusive, in order. -/
def monthsBetween (y m y2 m2 : Nat) : List (Nat × Nat) :=
  let total := (y2 * 12 + m2) - (y * 12 + m) + 1
  (List.range (if y2 * 12 + m2 < y * 12 + m then 0 else total)).map fun k =>
    let idx := y * 12 + (m - 1) + k
    (idx / 12, idx % 12 + 1)

/-- The number of months in which a monthly rule on day `d` occurs, from the
start month through the end month. A month without day `d` is skipped. -/
@[leanto] def monthlyCount (y m d : Nat) (y2 m2 : Nat) : Option Nat :=
  if d == 0 || d > 31 || !validDate y m 1 || !validDate y2 m2 1 then none
  else some ((monthsBetween y m y2 m2).filter (fun (yy, mm) => validDate yy mm d)).length

/-- The day numbers of the monthly occurrences on day `d`, in order, from the
start month through the end month. -/
@[leanto] def monthlyDays (y m d : Nat) (y2 m2 : Nat) : Option (List Nat) :=
  if d == 0 || d > 31 || !validDate y m 1 || !validDate y2 m2 1 then none
  else some (((monthsBetween y m y2 m2).filter (fun (yy, mm) => validDate yy mm d)).map
    fun (yy, mm) => dayNumber yy mm d)

/-- The number of days in a month, if the month exists. -/
@[leanto] def monthDays (y m : Nat) : Option Nat :=
  if validDate y m 1 then
    some (match m with
      | 2 => if (y % 4 == 0 && y % 100 != 0) || y % 400 == 0 then 29 else 28
      | 4 | 6 | 9 | 11 => 30
      | _ => 31)
  else none

/-- Whether a date falls on the last day of its month. -/
@[leanto] def isLastDay (y m d : Nat) : Option Bool := do
  let n ← monthDays y m
  pure (d == n)

/-- The weekday name for a Monday-first index. -/
@[leanto] def weekdayName (i : Nat) : String :=
  match i with
  | 0 => "Mon"
  | 1 => "Tue"
  | 2 => "Wed"
  | 3 => "Thu"
  | 4 => "Fri"
  | 5 => "Sat"
  | _ => "Sun"

/-- The day number of the first occurrence on or after a date with weekday
`target` (Monday-first), if the date is valid. -/
@[leanto] def nextWeekday (y m d : Nat) (target : Nat) : Option Nat :=
  if !validDate y m d || target > 6 then none
  else
    let n := dayNumber y m d
    let wd := weekdayOfNumber n
    some (n + (target + 7 - wd) % 7)

/-- The day number of the `k`-th occurrence (1-based) of a weekly rule starting
at the given date, with the same weekday every week. -/
@[leanto] def kthWeekly (y m d : Nat) (k : Nat) : Option Nat :=
  if k == 0 || !validDate y m d then none
  else some (dayNumber y m d + 7 * (k - 1))

end Recur
