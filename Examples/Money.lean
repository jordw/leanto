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

/-- `digits` as a loop: `acc` is the digits after those of `n`. -/
def digitsGo (n : Nat) (acc : List Char) : List Char :=
  if n < 10 then Char.ofNat (48 + n) :: acc
  else digitsGo (n / 10) (Char.ofNat (48 + n % 10) :: acc)
def digitsLoop (n : Nat) : List Char := digitsGo n []
theorem digitsGo_eq (n : Nat) (acc : List Char) : digitsGo n acc = digits n ++ acc := by
  fun_induction digitsGo n acc with
  | case1 n acc h => rw [digits]; simp [h]
  | case2 n acc h ih => rw [digits, ih]; simp [h]
@[csimp] theorem digits_eq_loop : @digits = @digitsLoop := by
  funext n; simp [digitsLoop, digitsGo_eq]

/-- A separator before every third digit from the right: `1234567 ↦ 1,234,567`. -/
@[leanto, leanto_cost_lint "input is one char per decimal digit, so the quadratic term is bounded by the digit count of a money amount"] def groupThousands (ds : List Char) : List Char :=
  if ds.length ≤ 3 then ds
  else groupThousands (ds.take (ds.length - 3)) ++ ',' :: ds.drop (ds.length - 3)
termination_by ds.length

/-- `groupThousands` as a loop from the right, over the digits last first. -/
def groupThousandsGo (acc : List Char) : List Char → List Char
  | a :: b :: c :: d :: ds => groupThousandsGo (',' :: c :: b :: a :: acc) (d :: ds)
  | ds => ds.reverseAux acc
def groupThousandsLoop (ds : List Char) : List Char := groupThousandsGo [] ds.reverse
theorem groupThousandsGo_eq (acc ds : List Char) : groupThousandsGo acc ds = groupThousands ds.reverse ++ acc := by
  fun_induction groupThousandsGo acc ds with
  | case1 acc a b c d ds ih =>
    have h : (a :: b :: c :: d :: ds).reverse = (d :: ds).reverse ++ [c, b, a] := by simp
    have n : ((d :: ds).reverse ++ [c, b, a]).length - 3 = (d :: ds).reverse.length := by simp
    rw [ih, h, groupThousands.eq_def ((d :: ds).reverse ++ [c, b, a]), ite_eq_right (by simp), n, List.take_left, List.drop_left]
    simp
  | case2 acc ds h =>
    have : ds.reverse.length ≤ 3 := by
      match ds, h with
      | [], _ | [_], _ | [_, _], _ | [_, _, _], _ => simp
      | a :: b :: c :: d :: ds, h => exact (h a b c d ds rfl).elim
    rw [groupThousands, ite_eq_left this, List.reverseAux_eq]
@[csimp] theorem groupThousands_eq_loop : @groupThousands = @groupThousandsLoop := by
  funext ds; simp [groupThousandsLoop, groupThousandsGo_eq]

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

/-! ## Conversion, percentages, a ledger

What a billing app settles: a currency conversion rounded to a whole cent, a
discount or interest percentage, splits across billing periods, and a
ledger. Every amount is a whole number of cents and every rate a whole
number of ten-thousandths, so nothing is approximate and nothing overflows.

Rounding is to the nearest cent, halves away from zero: 1.5 cents is 2 and
-1.5 cents is -2. It is not banker's rounding.
-/

/-- `n / d` to the nearest whole number, halves away from zero; 0 when `d` is 0. -/
@[leanto] def roundDiv (n : Int) (d : Nat) : Int :=
  let q := (2 * n.natAbs + d) / (2 * d)
  if n < 0 then -(q : Int) else q

/-- Convert cents to another currency at `rate` ten-thousandths of a target
unit per unit: a rate of 1.15 is `11500`. -/
@[leanto] def convertCents (amountCents rate : Int) : Int := roundDiv (amountCents * rate) 10000

/-- A percentage of `amountCents`, in hundredths of a percent: 12.5% is `1250`.
A negative amount or percentage gives a negative result. -/
@[leanto] def percentOf (amountCents pct : Int) : Int := roundDiv (amountCents * pct) 10000

/-- Add two amounts of cents. -/
@[leanto] def centsAdd (a b : Int) : Int := a + b

/-- The balance of a list of signed charges. -/
@[leanto] def ledgerBalance (charges : List Int) : Int := charges.foldl centsAdd 0

/-- One of `n` equal charges that `amount` is split into, rounded toward zero:
`-7` in 2 is `-3`. 0 when `n` is 0. The last charge takes `chargeRemainder`. -/
@[leanto] def splitCharge (amount n : Int) : Int :=
  let q := amount.natAbs / n.natAbs
  if (amount < 0) == (n < 0) then (q : Int) else -(q : Int)

/-- What `splitCharge` leaves over, with the sign of `amount`: `-7` in 2 leaves `-1`. -/
@[leanto] def chargeRemainder (amount n : Int) : Int := amount - splitCharge amount n * n

end Examples.Money
