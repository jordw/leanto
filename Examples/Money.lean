import Leanto

/-!
# Money: formatting and parsing amounts in cents

`format` writes an amount of cents the way a US-dollar price is shown:
`-123456 ↦ "-$1,234.56"`, `0 ↦ "$0.00"`, `5 ↦ "$0.05"`. `parse` reads it
back. It accepts exactly two spellings of each amount (proved in
`Proofs/Money.lean`):

* what `format` writes, and
* the same without the thousands separators (`"$1234.56"`).

Everything else is rejected: a missing `$` or cents, one or three cent
digits, leading zeros (`"$01.00"`), misplaced separators (`"$12,34.56"`),
`"-$0.00"` (zero has no sign), spaces, `+`.
-/

namespace Examples.Money

/-- The decimal digits of `n`, most significant first, without leading zeros. -/
@[leanto, leanto_cost_lint "depth is the number of decimal digits; the append copies at most that many characters per level, bounded for money amounts"] def digits (n : Nat) : List Char :=
  if n < 10 then [Char.ofNat (48 + n)]
  else digits (n / 10) ++ [Char.ofNat (48 + n % 10)]

/-- A separator before every third digit from the right: `1234567 ↦ 1,234,567`. -/
@[leanto, leanto_cost_lint "input is one char per decimal digit, so the quadratic term is bounded by the digit count of a money amount"] def groupThousands (ds : List Char) : List Char :=
  if ds.length ≤ 3 then ds
  else groupThousands (ds.take (ds.length - 3)) ++ ',' :: ds.drop (ds.length - 3)
termination_by ds.length

/-- `"$1,234.56"`, with a leading `-` for negative amounts. -/
@[leanto] def format (cents : Int) : String :=
  let n := cents.natAbs
  let sign := if cents < 0 then "-" else ""
  let frac := if n % 100 < 10 then '0' :: digits (n % 100) else digits (n % 100)
  sign ++ "$" ++ String.ofList (groupThousands (digits (n / 100)) ++ '.' :: frac)

/-- The value of a list of decimal digits. -/
@[leanto] def digitsValue (ds : List Char) : Nat :=
  ds.foldl (fun acc c => acc * 10 + (c.toNat - 48)) 0

/-- Digits without leading zeros (but `0` itself is fine). -/
@[leanto] def canonical (ds : List Char) : Bool :=
  match ds with
  | [] => false
  | ['0'] => true
  | d :: _ => d != '0' && ds.all Char.isDigit

/-- The amount after the sign: `1,234.56` or `1234.56`, in cents. -/
@[leanto] def parseUnsigned (cs : List Char) : Option Nat :=
  let whole := cs.takeWhile (· != '.')
  match cs.dropWhile (· != '.') with
  | ['.', a, b] =>
    let ds := whole.filter (· != ',')
    -- the separators, if any, must be exactly where `format` puts them
    if canonical ds && a.isDigit && b.isDigit && (whole == ds || whole == groupThousands ds) then
      some (digitsValue ds * 100 + digitsValue [a, b])
    else none
  | _ => none

/-- Read an amount written by `format` (or without its separators). -/
@[leanto] def parse (s : String) : Option Int :=
  match s.toList with
  | '-' :: '$' :: rest =>
    match parseUnsigned rest with
    | some n => if n == 0 then none else some (-(n : Int))
    | none => none
  | '$' :: rest => (parseUnsigned rest).map (Int.ofNat ·)
  | _ => none

/-! ## Float and Int64: conversion, percentages, a wrapping ledger

These are the amounts a real billing app settles: a currency conversion at
a `Float` rate rounded to a whole cent, a discount/interest percentage,
truncating splits across billing periods, and a ledger that holds cents as
`Int64`. The rounding, division and wraparound follow `Float` and `Int64`
exactly as Lean defines them (§3.4 of docs/design.md), so the generated
gives the same answers in every language.

The rounding is `Float.round`, which is C's `round`: to the nearest cent,
**ties half-away-from-zero** (`round 123.5 = 124`, `round (-123.5) = -124`,
`round 124.5 = 125`). It is deliberately *not* banker's rounding; the
`Proofs`-free `apps/billing` app implements that by hand when it needs it.
-/

/-- Round a Float number of cents to a whole-cent `Int64`: `Float.round`
to the nearest cent (ties half-away-from-zero), then `Float.toInt64`, which
truncates toward zero, maps NaN to 0 and clamps at the `Int64` boundaries
(out-of-range or infinite amounts settle at the boundary rather than
wrapping). -/
@[leanto] def roundCents (x : Float) : Int64 := Float.toInt64 (Float.round x)

/-- Convert an amount of cents to another currency at `rate` target units
per base unit: `amountCents` (exact in a `Float` while `|amountCents| ≤
2^53`) times `rate`, rounded to the nearest cent by `roundCents`. `-12345`
at 1.15 is `-14196.…` cents. -/
@[leanto] def convertCents (amountCents : Int64) (rate : Float) : Int64 :=
  roundCents (amountCents.toFloat * rate)

/-- `pct` percent of `amountCents`, rounded to the nearest cent by
`roundCents`: the discount/interest path that settles a fraction of a cent
into a whole-cent `Int64`. A negative amount or rate reverses the sign as
`Float` arithmetic says. -/
@[leanto] def percentOf (amountCents : Int64) (pct : Float) : Int64 :=
  roundCents (amountCents.toFloat * (pct / 100.0))

/-- Add two amounts of cents. `Int64` wraps modulo 2^64, so an overflowing
ledger folds quietly to its two's-complement value: the wrap is the
behaviour, not an error (`Int64.maxValue + 1 = Int64.minValue`). -/
@[leanto] def centsAdd (a b : Int64) : Int64 := a + b

/-- The running balance of a list of signed cent charges, wrapping on
overflow (`foldl` of `centsAdd`). -/
@[leanto] def ledgerBalance (charges : List Int64) : Int64 := charges.foldl centsAdd 0

/-- Split `amount` into `n` equal `Int64` charges, truncating toward zero
(`n ≠ 0`; `Int64` `/` is the twos-complement machine op, so `-7 / 2 = -3`;
`n = 0` gives 0). The last charge takes the remainder, so a period by
period sum of the quotient plus `chargeRemainder` is exact. -/
@[leanto] def splitCharge (amount : Int64) (n : Int64) : Int64 := amount / n

/-- The cent remainder of `splitCharge`, with the dividend's sign (`Int64`
`%`: `-7 % 2 = -1`), which the last period absorbs. -/
@[leanto] def chargeRemainder (amount : Int64) (n : Int64) : Int64 := amount % n

end Examples.Money
