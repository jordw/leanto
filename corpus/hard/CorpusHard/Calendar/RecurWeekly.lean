import Leanto
import CorpusHard.Calendar.Recur

/-! # Calendar: weekly recurrences (hard corpus, program 13, second module)

The weekly rules of the scheduler: a bitmask of weekdays (bit 0 Monday, bit 6
Sunday) counted over a date range. The bit test is `2 ^ weekday`, which leanto
does not yet lower (`Nat.pow` has no primitive, see the report), so these
functions sit in their own module; the rest of `Recur` is measured on its own.

A mask of 0 counts nothing; a mask with a bit above 6 is refused, since there is
no such weekday. The count is a fold over the days of the range, so it is
linear in the length of the range, which the host bounds. -/

namespace Recur

open Recur

/-- The number of occurrences of a weekly rule: the weekdays in `mask` (bit 0 is
Monday, bit 6 Sunday), from the start date through the end date. -/
@[leanto] def weeklyCount (y m d : Nat) (mask : Nat) (y2 m2 d2 : Nat) : Option Nat :=
  if mask ≥ 128 || !validDate y m d || !validDate y2 m2 d2 then none
  else
    let s := dayNumber y m d
    let e := dayNumber y2 m2 d2
    if e < s then some 0
    else
      let days := List.range (e - s + 1)
      some (days.foldl (fun acc k =>
        let wd := weekdayOfNumber (s + k)
        if (mask / 2 ^ wd) % 2 == 1 then acc + 1 else acc) 0)

/-- The number of Mondays in a range: a common report figure. -/
@[leanto] def mondaysBetween (y m d y2 m2 d2 : Nat) : Option Nat :=
  weeklyCount y m d 1 y2 m2 d2

/-- The number of weekdays in a range, by mask, as a ratio of the range: a
rough load figure, at most 100 percent of the range's days. -/
@[leanto] def weeklyLoadPct (y m d : Nat) (mask : Nat) (y2 m2 d2 : Nat) : Option Nat := do
  let c ← weeklyCount y m d mask y2 m2 d2
  let total ← daysBetween y m d y2 m2 d2
  pure (if total + 1 == 0 then 0 else c * 100 / (total + 1))

end Recur
