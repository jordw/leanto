import Leanto

/-! # Rates: currency conversion and display (hard corpus, program 22)

The treasury converts payouts between currencies at a published daily rate and
shows the result to the payee. Three rules matter:

* **Minor units are per currency.** Dollars and euros have 2 decimal places,
  yen has 0, and the Kuwaiti dinar has 3. An amount is kept as an integer of
  minor units, and the number of minor units is the currency's, not a constant.
* **Rates are quoted per US dollar,** as an integer scaled by 10^6, so a cross
  rate is a ratio of two of them and no floating point is involved.
* **Conversion rounds half to even** (banker's rounding) at the target's minor
  unit, once: the same amount converted twice in the same direction never drifts.

A currency the rate table does not know is refused (`none`); a rate of zero is
refused too, since it would make every amount zero.

`pow10` is written out (not `Nat.pow`) so that every currency shares one
computation. -/

namespace Currency

/-- The currencies the treasury pays in. -/
inductive Code where
  | usd
  | eur
  | gbp
  | jpy
  | kwd
  deriving DecidableEq, Repr

/-- A currency from its three-letter code. -/
def Code.ofName : String → Option Code
  | "USD" => some .usd
  | "EUR" => some .eur
  | "GBP" => some .gbp
  | "JPY" => some .jpy
  | "KWD" => some .kwd
  | _ => none

/-- The number of minor units (decimal places) of a currency. -/
def Code.minor : Code → Nat
  | .usd => 2
  | .eur => 2
  | .gbp => 2
  | .jpy => 0
  | .kwd => 3

/-- The rate per US dollar, scaled by 10^6 (so 1 USD = 1000000). -/
def Code.perUsd : Code → Nat
  | .usd => 1000000
  | .eur => 920000
  | .gbp => 790000
  | .jpy => 151500000
  | .kwd => 307000

/-- The three-letter code of a currency. -/
def Code.name : Code → String
  | .usd => "USD"
  | .eur => "EUR"
  | .gbp => "GBP"
  | .jpy => "JPY"
  | .kwd => "KWD"

/-- Ten to the power `n`, without `Nat.pow`. -/
def pow10 : Nat → Nat
  | 0 => 1
  | n + 1 => 10 * pow10 n

/-- `n / d` rounded half to even. Requires `d > 0`. -/
def divHalfEven (n d : Nat) : Nat :=
  let q := n / d
  let rest := n % d
  if 2 * rest > d then q + 1
  else if 2 * rest < d then q
  else if q % 2 == 1 then q + 1
  else q

/-- The minor units of a currency, by code. -/
@[leanto] def minorUnits (code : String) : Option Nat := (Code.ofName code).map Code.minor

/-- The amount in the target currency, in its minor units, for an amount in the
source currency's minor units. `none` for an unknown code. -/
@[leanto] def convert (amount : Nat) (fromCode toCode : String) : Option Nat := do
  let src ← Code.ofName fromCode
  let dst ← Code.ofName toCode
  -- the amount in units of the source, times the target's rate over the source's,
  -- scaled to the target's minor units
  let num := amount * dst.perUsd * pow10 dst.minor
  let den := src.perUsd * pow10 src.minor
  pure (divHalfEven num den)

/-- The same conversion read back: converting `amount` from `fromCode` to
`toCode` and back. Half-even rounding means the round trip is not always the
identity; this function returns the drift in target minor units, as a signed
number. -/
@[leanto] def roundTripDrift (amount : Nat) (fromCode toCode : String) : Option Int := do
  let there ← convert amount fromCode toCode
  let back ← convert there toCode fromCode
  pure ((back : Int) - (amount : Int))

/-- The rate of one currency in another, scaled by 10^6, as an integer. -/
@[leanto] def crossRate (fromCode toCode : String) : Option Nat := do
  let src ← Code.ofName fromCode
  let dst ← Code.ofName toCode
  if src.perUsd == 0 then none
  else pure (divHalfEven (dst.perUsd * 1000000) src.perUsd)

/-- The digits of an amount, padded with leading zeros to `width` digits. -/
def padDigits (n width : Nat) : String :=
  let s := toString n
  String.mk (List.replicate (width - s.length) '0') ++ s

/-- Shows an amount in minor units with its currency: `12.34 USD`, `1.000 KWD`,
`500 JPY`. -/
@[leanto] def format (amount : Nat) (code : String) : Option String := do
  let c ← Code.ofName code
  let m := c.minor
  if m == 0 then pure s!"{amount} {code}"
  else
    let digits := padDigits amount (m + 1)
    let k := digits.length
    pure s!"{digits.take (k - m)}.{digits.drop (k - m)} {code}"

/-- Whether an amount is a whole number of major units (no minor part). -/
@[leanto] def isWhole (amount : Nat) (code : String) : Option Bool := do
  let c ← Code.ofName code
  pure (amount % pow10 c.minor == 0)

/-- The total of payouts, each in its own currency, in US dollar minor units,
with each payout converted once. `none` if a currency is unknown. -/
@[leanto] def totalUsdCents (payouts : List (Nat × String)) : Option Nat :=
  payouts.foldl (fun acc (amount, code) => do
    let t ← acc
    let usd ← convert amount code "USD"
    pure (t + usd)) (some 0)

/-- The number of currencies the treasury pays in. -/
@[leanto] def currencyCount : Nat := 5

/-- Whether a currency's minor units are the same as the dollar's. -/
@[leanto] def sameMinor (a b : String) : Option Bool := do
  let x ← minorUnits a
  let y ← minorUnits b
  pure (x == y)

end Currency
