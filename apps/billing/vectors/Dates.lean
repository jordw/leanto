import Billing

/-! `Specs.Billing.daysRoundTrip` is tested, not proved: check it for every
day from 1970-01-01 to 2399-12-31 (more than a full 400-year cycle of the
Gregorian calendar, after which the conversions repeat). Exits 1 on the
first day that fails. Run by run.sh. -/

open Billing

def main : IO UInt32 := do
  let last := (Date.mk 2400 1 1).toDays
  for n in [0:last] do
    let d := Date.ofDays n
    unless d.toDays == n && d.valid do
      IO.eprintln s!"daysRoundTrip fails at day {n} ({repr d})"
      return 1
  IO.println s!"daysRoundTrip holds for all {last} days from 1970-01-01 to 2399-12-31"
  return 0
