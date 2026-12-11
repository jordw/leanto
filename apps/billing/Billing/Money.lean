import Leanto

/-!
# Money

Amounts are whole cents in `Int` (credits are negative). Every amount in an
account is in the account's currency; a plan priced in another currency is
rejected when it is chosen, so amounts are never added across currencies.

Fractions of a cent come from percentages (discounts, tax) and proration.
They are rounded **half to even** ("banker's rounding"): to the nearest
cent, and a tie to the even cent, so rounding errors do not drift one way
over many invoices.
-/

namespace Billing

@[leanto] inductive Currency
  | usd | eur | gbp
  deriving BEq, DecidableEq, Repr, Inhabited

@[leanto] def Currency.code : Currency → String
  | .usd => "USD"
  | .eur => "EUR"
  | .gbp => "GBP"

/-- `n / d` rounded to the nearest integer, ties to the even one (`d > 0`;
`d = 0` gives 0). -/
@[leanto] def divRound (n : Int) (d : Nat) : Int :=
  if d = 0 then 0 else
  let q := n / d
  let r := (n % d).toNat
  if 2 * r < d then q
  else if 2 * r > d then q + 1
  else if q % 2 = 0 then q else q + 1

/-- `bps` basis points (hundredths of a percent) of `amount`, rounded. -/
@[leanto] def percentOf (amount : Int) (bps : Nat) : Int :=
  divRound (amount * bps) 10000

/-- The sum of a list of amounts. -/
@[leanto] def sumAmounts (xs : List Int) : Int := xs.foldl (· + ·) 0

/-- `1234567` ↦ `"1,234,567"`. -/
@[leanto_cost_lint "the list holds one char per decimal digit of an amount, so the quadratic term is bounded by the digit count"] def groupDigits (s : String) : String :=
  let cs := s.toList
  let n := cs.length
  String.ofList <| (cs.zipIdx.foldl (fun acc (c, i) =>
    if i > 0 && (n - i) % 3 == 0 then acc ++ [',', c] else acc ++ [c]) [])

/-- `-123456` in USD ↦ `"-$1,234.56"`. -/
@[leanto] def formatMoney (c : Currency) (cents : Int) : String :=
  let n := cents.natAbs
  let sym := match c with | .usd => "$" | .eur => "€" | .gbp => "£"
  let frac := n % 100
  let fracStr := if frac < 10 then "0" ++ toString frac else toString frac
  (if cents < 0 then "-" else "") ++ sym ++ groupDigits (toString (n / 100)) ++ "." ++ fracStr

end Billing
