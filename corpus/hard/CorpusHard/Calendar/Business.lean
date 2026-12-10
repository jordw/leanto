import Leanto
import Std.Data.HashSet
import CorpusHard.Calendar.Recur

/-! # Calendar: business days and settlement (hard corpus, program 14)

Payments and deliveries settle on business days: Monday to Friday, and not a
public holiday. A settlement date is "the trade date plus `n` business days",
and a settlement that falls on a non-business day moves forward, never back.
Holidays are kept as day numbers (see `CorpusHard.Calendar.Recur`) in a
`HashSet`, so a membership test is cheap and the list can be long.

Business rules:

* **Counting excludes the start.** The business days after a trade on Friday
  are the next Monday onwards, so "plus 1" from a Friday is the Monday.
* **Lag, not calendar.** A settlement lag of `n` days counts business days, and
  the result is a date (year, month, day), never a day count, so a host can
  print it.
* **Bounded search.** The walk over the calendar has a fuel bound set from `n`
  and the number of holidays. When it runs out the answer is `none` (the lag
  is too long for the calendar given), never a wrong date.
* **Ranges count both ends.** `countBusinessDays` counts the start and the end
  day if each is a business day, as a range report does.

Dates are returned as (year, month, day) with the same validity rules as
`Recur.validDate`.
-/

namespace Business

open Std Recur

/-- The (year, month, day) of a day number: the inverse of `dayNumber`, by the
civil-calendar algorithm (days counted from 0000-03-01). -/
def civilOf (z : Nat) : Nat × Nat × Nat :=
  let era := z / 146097
  let doe := z % 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let y := yoe + era * 400
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  (if m ≤ 2 then y + 1 else y, m, d)

/-- The holidays as a set of day numbers. -/
def holidaySet (holidays : List Nat) : HashSet Nat :=
  holidays.foldl (fun s h => s.insert h) {}

/-- Whether a day number is a business day under a holiday set. -/
def isBusinessNumber (hol : HashSet Nat) (n : Nat) : Bool :=
  weekdayOfNumber n < 5 && !hol.contains n

/-- Walks forward from `cur`, counting `left` business days, with `fuel` steps. -/
def walk (hol : HashSet Nat) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel + 1, cur, left =>
    if left == 0 then some cur
    else
      let nxt := cur + 1
      if isBusinessNumber hol nxt then walk hol fuel nxt (left - 1)
      else walk hol fuel nxt left

/-- The fuel for a walk of `n` business days over a holiday set: enough for
every weekend and holiday in the way, and no more. -/
def fuelFor (n holidays : Nat) : Nat := 3 * n + 3 * holidays + 14

/-- The day number `n` business days after `cur`, given the holidays. -/
def addNumber (holidays : List Nat) (cur n : Nat) : Option Nat :=
  walk (holidaySet holidays) (fuelFor n holidays.length) cur n

/-- The settlement date: `n` business days after a trade date, as (year, month,
day). `none` if the trade date is invalid or the walk runs out. -/
@[leanto] def settlement (y m d : Nat) (n : Nat) (holidays : List Nat) : Option (Nat × Nat × Nat) :=
  if !validDate y m d then none
  else (addNumber holidays (dayNumber y m d) n).map civilOf

/-- The next business day strictly after a date, as (year, month, day). -/
@[leanto] def nextBusinessDay (y m d : Nat) (holidays : List Nat) : Option (Nat × Nat × Nat) :=
  settlement y m d 1 holidays

/-- The number of business days in an inclusive range of dates. -/
@[leanto] def countBusinessDays (y1 m1 d1 y2 m2 d2 : Nat) (holidays : List Nat) : Option Nat :=
  if !validDate y1 m1 d1 || !validDate y2 m2 d2 then none
  else
    let s := dayNumber y1 m1 d1
    let e := dayNumber y2 m2 d2
    if e < s then some 0
    else
      let hol := holidaySet holidays
      let days := List.range (e - s + 1)
      some (days.foldl (fun acc k => if isBusinessNumber hol (s + k) then acc + 1 else acc) 0)

/-- Whether a date is a business day under the holidays. `none` if the date is
invalid. -/
@[leanto] def isBusinessDay (y m d : Nat) (holidays : List Nat) : Option Bool :=
  if validDate y m d then some (isBusinessNumber (holidaySet holidays) (dayNumber y m d))
  else none

/-- The first business day number at or after `n`, searching at most `fuel`
days. -/
def firstFrom (hol : HashSet Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, n => if isBusinessNumber hol n then some n else firstFrom hol fuel (n + 1)

/-- The date a payment due on `y m d` settles on: the due date itself if it is
a business day, otherwise the next business day (a due date is never moved
earlier). -/
@[leanto] def settleOnOrAfter (y m d : Nat) (holidays : List Nat) : Option (Nat × Nat × Nat) :=
  if !validDate y m d then none
  else
    let n := dayNumber y m d
    (firstFrom (holidaySet holidays) (fuelFor 1 holidays.length) n).map civilOf

/-- Whether a list of holidays has no duplicates, as a host checks it before it
loads a calendar. -/
@[leanto] def holidaysDistinct (holidays : List Nat) : Bool :=
  holidays.eraseDups.length == holidays.length

/-- The number of distinct holidays in a list (duplicates count once). -/
@[leanto] def distinctHolidays (holidays : List Nat) : Nat :=
  (holidaySet holidays).size

/-- The number of calendar days between a trade and its settlement, when the
settlement is `n` business days after it. -/
@[leanto] def calendarLag (y m d : Nat) (n : Nat) (holidays : List Nat) : Option Nat := do
  let (sy, sm, sd) ← settlement y m d n holidays
  daysBetween y m d sy sm sd

/-- The settlement date for a batch of trades, each with its own lag. A trade
with an invalid date is `none` in the list. -/
@[leanto] def settleAll (trades : List (Nat × Nat × Nat × Nat)) (holidays : List Nat) : List (Option (Nat × Nat × Nat)) :=
  trades.map fun (y, m, d, n) => settlement y m d n holidays

/-- The number of trades in a batch whose settlement could be computed. -/
@[leanto] def settledCount (trades : List (Nat × Nat × Nat × Nat)) (holidays : List Nat) : Nat :=
  ((settleAll trades holidays).filter Option.isSome).length

/-- The weekday of a settlement date, Monday-first. -/
@[leanto] def settlementWeekday (y m d : Nat) (n : Nat) (holidays : List Nat) : Option Nat :=
  (settlement y m d n holidays).bind fun (sy, sm, sd) => weekday sy sm sd

end Business
