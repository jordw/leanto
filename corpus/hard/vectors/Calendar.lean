import CorpusHard.Calendar.Recur
import CorpusHard.Calendar.RecurWeekly
import CorpusHard.Calendar.Business
import Corpus.Enc

/-! Lean's results for the Calendar program (hard corpus): recurring dates
(weekdays, every-N-days, monthly and weekly schedules) and business-day
settlement with holidays. Inputs are chosen by the author: a leap day (2024-02-29),
a century year (1900-02-28), the last day of a month, an invalid date (2023-02-29),
a holiday on the settlement day, and a settlement that crosses a year end.
Expected results are Lean's own values (`Corpus.enc`). -/

def dates : List (Nat × Nat × Nat) :=
  [(2024, 2, 29), (1900, 2, 28), (2000, 2, 29), (2023, 2, 29), (2024, 12, 31), (2025, 1, 1), (2026, 7, 4)]

def holidaySets : List (List Nat) := [[], [1, 2, 3, 60], [1, 2, 3, 60, 365]]

def casesWeekday : List Lean.Json :=
  dates.map fun (y, m, d) => Corpus.case [Corpus.enc y, Corpus.enc m, Corpus.enc d] (Corpus.enc (Recur.weekday y m d))

def casesIsBusinessDay : List Lean.Json :=
  (dates.flatMap fun dt => holidaySets.map fun h => (dt, h)).map fun ((y, m, d), h) =>
    Corpus.case [Corpus.enc y, Corpus.enc m, Corpus.enc d, Corpus.enc h] (Corpus.enc (Recur.isBusinessDay y m d h))

def casesDaysBetween : List Lean.Json :=
  ([((2024, 2, 28), (2024, 3, 1)), ((2023, 12, 31), (2024, 1, 1)), ((2024, 3, 1), (2024, 2, 1)), ((2026, 7, 4), (2026, 7, 4))] :
    List ((Nat × Nat × Nat) × (Nat × Nat × Nat))).map fun ((y1, m1, d1), (y2, m2, d2)) =>
    Corpus.case [Corpus.enc y1, Corpus.enc m1, Corpus.enc d1, Corpus.enc y2, Corpus.enc m2, Corpus.enc d2]
      (Corpus.enc (Recur.daysBetween y1 m1 d1 y2 m2 d2))

def casesEveryNDays : List Lean.Json :=
  ([(2024, 1, 1, 7, 2024, 2, 1), (2024, 1, 1, 0, 2024, 2, 1), (2024, 3, 1, 14, 2024, 1, 1)] :
    List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)).map fun (y, m, d, s, y2, m2, d2) =>
    Corpus.case [Corpus.enc y, Corpus.enc m, Corpus.enc d, Corpus.enc s, Corpus.enc y2, Corpus.enc m2, Corpus.enc d2]
      (Corpus.enc (Recur.everyNDays y m d s y2 m2 d2))

def casesMonthlyCount : List Lean.Json :=
  ([(2024, 1, 31, 2024, 12), (2024, 2, 29, 2025, 2), (2024, 5, 1, 2024, 4)] : List (Nat × Nat × Nat × Nat × Nat)).map fun (y, m, d, y2, m2) =>
    Corpus.case [Corpus.enc y, Corpus.enc m, Corpus.enc d, Corpus.enc y2, Corpus.enc m2]
      (Corpus.enc (Recur.monthlyCount y m d y2 m2))

def casesMonthlyDays : List Lean.Json :=
  ([(2024, 1, 31, 2024, 12), (2024, 2, 29, 2025, 2)] : List (Nat × Nat × Nat × Nat × Nat)).map fun (y, m, d, y2, m2) =>
    Corpus.case [Corpus.enc y, Corpus.enc m, Corpus.enc d, Corpus.enc y2, Corpus.enc m2]
      (Corpus.enc (Recur.monthlyDays y m d y2 m2))

def casesMonthDays : List Lean.Json :=
  ([(2024, 2), (2023, 2), (1900, 2), (2000, 2), (2024, 4), (2024, 13)] : List (Nat × Nat)).map fun (y, m) =>
    Corpus.case [Corpus.enc y, Corpus.enc m] (Corpus.enc (Recur.monthDays y m))

def casesIsLastDay : List Lean.Json :=
  dates.map fun (y, m, d) => Corpus.case [Corpus.enc y, Corpus.enc m, Corpus.enc d] (Corpus.enc (Recur.isLastDay y m d))

def casesWeekdayName : List Lean.Json :=
  [0, 1, 6, 7].map fun i => Corpus.case [Corpus.enc i] (Corpus.enc (Recur.weekdayName i))

def casesNextWeekday : List Lean.Json :=
  ([(2024, 2, 29, 0), (2024, 2, 29, 3), (2024, 2, 29, 6), (2024, 12, 31, 1)] : List (Nat × Nat × Nat × Nat)).map fun (y, m, d, t) =>
    Corpus.case [Corpus.enc y, Corpus.enc m, Corpus.enc d, Corpus.enc t] (Corpus.enc (Recur.nextWeekday y m d t))

def casesKthWeekly : List Lean.Json :=
  ([(2024, 2, 29, 0), (2024, 2, 29, 5), (2024, 2, 29, 52), (2023, 2, 29, 1)] : List (Nat × Nat × Nat × Nat)).map fun (y, m, d, k) =>
    Corpus.case [Corpus.enc y, Corpus.enc m, Corpus.enc d, Corpus.enc k] (Corpus.enc (Recur.kthWeekly y m d k))

def casesWeeklyCount : List Lean.Json :=
  ([(2024, 1, 1, 0b0000010, 2024, 1, 31), (2024, 1, 1, 0b1111111, 2024, 1, 7), (2024, 1, 1, 0, 2024, 1, 31)] :
    List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)).map fun (y, m, d, mk, y2, m2, d2) =>
    Corpus.case [Corpus.enc y, Corpus.enc m, Corpus.enc d, Corpus.enc mk, Corpus.enc y2, Corpus.enc m2, Corpus.enc d2]
      (Corpus.enc (Recur.weeklyCount y m d mk y2 m2 d2))

def casesMondaysBetween : List Lean.Json :=
  ([(2024, 1, 1, 2024, 1, 31), (2024, 1, 2, 2024, 1, 1), (2024, 1, 1, 2024, 1, 1)] :
    List (Nat × Nat × Nat × Nat × Nat × Nat)).map fun (y, m, d, y2, m2, d2) =>
    Corpus.case [Corpus.enc y, Corpus.enc m, Corpus.enc d, Corpus.enc y2, Corpus.enc m2, Corpus.enc d2]
      (Corpus.enc (Recur.mondaysBetween y m d y2 m2 d2))

def casesWeeklyLoadPct : List Lean.Json :=
  ([(2024, 1, 1, 0b0000010, 2024, 1, 31), (2024, 1, 1, 0b1111111, 2024, 1, 7)] :
    List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)).map fun (y, m, d, mk, y2, m2, d2) =>
    Corpus.case [Corpus.enc y, Corpus.enc m, Corpus.enc d, Corpus.enc mk, Corpus.enc y2, Corpus.enc m2, Corpus.enc d2]
      (Corpus.enc (Recur.weeklyLoadPct y m d mk y2 m2 d2))

def casesSettlement : List Lean.Json :=
  (dates.flatMap fun dt => [0, 1, 3].flatMap fun n => holidaySets.map fun h => (dt, n, h)).map fun ((y, m, d), n, h) =>
    Corpus.case [Corpus.enc y, Corpus.enc m, Corpus.enc d, Corpus.enc n, Corpus.enc h]
      (Corpus.enc (Business.settlement y m d n h))

def casesNextBusinessDay : List Lean.Json :=
  (dates.flatMap fun dt => holidaySets.map fun h => (dt, h)).map fun ((y, m, d), h) =>
    Corpus.case [Corpus.enc y, Corpus.enc m, Corpus.enc d, Corpus.enc h] (Corpus.enc (Business.nextBusinessDay y m d h))

def countSpans : List ((Nat × Nat × Nat) × (Nat × Nat × Nat)) :=
  [((2024, 2, 26), (2024, 3, 4)), ((2024, 12, 20), (2025, 1, 6)), ((2024, 3, 4), (2024, 3, 4))]

def casesCountBusinessDays : List Lean.Json :=
  (countSpans.flatMap fun p => holidaySets.map fun h => (p, h)).map fun (((y1, m1, d1), (y2, m2, d2)), h) =>
    Corpus.case [Corpus.enc y1, Corpus.enc m1, Corpus.enc d1, Corpus.enc y2, Corpus.enc m2, Corpus.enc d2, Corpus.enc h]
      (Corpus.enc (Business.countBusinessDays y1 m1 d1 y2 m2 d2 h))

def casesBusinessIsBusinessDay : List Lean.Json :=
  (dates.flatMap fun dt => holidaySets.map fun h => (dt, h)).map fun ((y, m, d), h) =>
    Corpus.case [Corpus.enc y, Corpus.enc m, Corpus.enc d, Corpus.enc h] (Corpus.enc (Business.isBusinessDay y m d h))

def casesSettleOnOrAfter : List Lean.Json :=
  (dates.flatMap fun dt => holidaySets.map fun h => (dt, h)).map fun ((y, m, d), h) =>
    Corpus.case [Corpus.enc y, Corpus.enc m, Corpus.enc d, Corpus.enc h] (Corpus.enc (Business.settleOnOrAfter y m d h))

def casesHolidaysDistinct : List Lean.Json :=
  holidaySets.map fun h => Corpus.case [Corpus.enc h] (Corpus.enc (Business.holidaysDistinct h))

def casesDistinctHolidays : List Lean.Json :=
  holidaySets.map fun h => Corpus.case [Corpus.enc h] (Corpus.enc (Business.distinctHolidays h))

def casesCalendarLag : List Lean.Json :=
  (dates.flatMap fun dt => [0, 2].flatMap fun n => holidaySets.map fun h => (dt, n, h)).map fun ((y, m, d), n, h) =>
    Corpus.case [Corpus.enc y, Corpus.enc m, Corpus.enc d, Corpus.enc n, Corpus.enc h]
      (Corpus.enc (Business.calendarLag y m d n h))

def trades : List (Nat × Nat × Nat × Nat) := [(2024, 2, 28, 2), (2024, 12, 27, 1), (2024, 2, 29, 0), (2025, 1, 1, 1)]

def casesSettleAll : List Lean.Json :=
  holidaySets.map fun h => Corpus.case [Corpus.enc trades, Corpus.enc h] (Corpus.enc (Business.settleAll trades h))

def casesSettledCount : List Lean.Json :=
  holidaySets.map fun h => Corpus.case [Corpus.enc trades, Corpus.enc h] (Corpus.enc (Business.settledCount trades h))

def casesSettlementWeekday : List Lean.Json :=
  (dates.flatMap fun dt => [0, 2].flatMap fun n => holidaySets.map fun h => (dt, n, h)).map fun ((y, m, d), n, h) =>
    Corpus.case [Corpus.enc y, Corpus.enc m, Corpus.enc d, Corpus.enc n, Corpus.enc h]
      (Corpus.enc (Business.settlementWeekday y m d n h))

def main : IO Unit :=
  IO.println (Lean.Json.mkObj [
    ("Recur.weekday", Lean.Json.arr casesWeekday.toArray),
    ("Recur.isBusinessDay", Lean.Json.arr casesIsBusinessDay.toArray),
    ("Recur.daysBetween", Lean.Json.arr casesDaysBetween.toArray),
    ("Recur.everyNDays", Lean.Json.arr casesEveryNDays.toArray),
    ("Recur.monthlyCount", Lean.Json.arr casesMonthlyCount.toArray),
    ("Recur.monthlyDays", Lean.Json.arr casesMonthlyDays.toArray),
    ("Recur.monthDays", Lean.Json.arr casesMonthDays.toArray),
    ("Recur.isLastDay", Lean.Json.arr casesIsLastDay.toArray),
    ("Recur.weekdayName", Lean.Json.arr casesWeekdayName.toArray),
    ("Recur.nextWeekday", Lean.Json.arr casesNextWeekday.toArray),
    ("Recur.kthWeekly", Lean.Json.arr casesKthWeekly.toArray),
    ("Recur.weeklyCount", Lean.Json.arr casesWeeklyCount.toArray),
    ("Recur.mondaysBetween", Lean.Json.arr casesMondaysBetween.toArray),
    ("Recur.weeklyLoadPct", Lean.Json.arr casesWeeklyLoadPct.toArray),
    ("Business.settlement", Lean.Json.arr casesSettlement.toArray),
    ("Business.nextBusinessDay", Lean.Json.arr casesNextBusinessDay.toArray),
    ("Business.countBusinessDays", Lean.Json.arr casesCountBusinessDays.toArray),
    ("Business.isBusinessDay", Lean.Json.arr casesBusinessIsBusinessDay.toArray),
    ("Business.settleOnOrAfter", Lean.Json.arr casesSettleOnOrAfter.toArray),
    ("Business.holidaysDistinct", Lean.Json.arr casesHolidaysDistinct.toArray),
    ("Business.distinctHolidays", Lean.Json.arr casesDistinctHolidays.toArray),
    ("Business.calendarLag", Lean.Json.arr casesCalendarLag.toArray),
    ("Business.settleAll", Lean.Json.arr casesSettleAll.toArray),
    ("Business.settledCount", Lean.Json.arr casesSettledCount.toArray),
    ("Business.settlementWeekday", Lean.Json.arr casesSettlementWeekday.toArray)
  ]).compress
