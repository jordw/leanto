import Leanto
/-! An order's price: volume tiers, coupons, tax per category, and the discount shared out over the lines. Money is whole cents. -/
namespace Small.Fixtures.Pricing
open Leanto (EncodeJson DecodeJson)

inductive Category where
  | food | books | general
  deriving Repr, BEq, DecidableEq, EncodeJson, DecodeJson

structure Item where
  sku : String
  category : Category
  unitCents : Nat
  qty : Nat
  deriving Repr, BEq, EncodeJson, DecodeJson

inductive Coupon where
  | percent (code : String) (basisPoints : Nat)
  | amount (code : String) (cents : Nat) (minSpend : Nat)
  | freeShipping (code : String)
  deriving Repr, BEq, EncodeJson, DecodeJson

structure Order where
  items : List Item
  coupon : Option Coupon
  country : String
  /-- Credit (positive) or what the customer owes (negative). -/
  balance : Int
  deriving Repr, EncodeJson, DecodeJson

inductive PriceError where
  | empty
  | badQuantity (sku : String)
  | belowMinimum (needed have_ : Nat)
  | unknownCountry (country : String)
  deriving Repr, BEq, EncodeJson, DecodeJson

structure LinePrice where
  sku : String
  gross : Nat
  discount : Nat
  tax : Nat
  deriving Repr, EncodeJson, DecodeJson

structure Quote where
  lines : List LinePrice
  shipping : Nat
  total : Nat
  /-- After the balance: below zero, it stays as credit. -/
  toPay : Int
  deriving Repr, EncodeJson, DecodeJson

/-- Off the unit price, in basis points. -/
def tiers : List (Nat × Nat) := [(100, 1500), (50, 1000), (10, 500)]

def tierOff (qty : Nat) : Nat := ((tiers.find? (fun t => qty ≥ t.1)).map (·.2)).getD 0

/-- `n * bp / 10000`, half up. -/
@[leanto] def basisPoints (n bp : Nat) : Nat := (n * bp + 5000) / 10000

@[leanto] def lineGross (i : Item) : Nat :=
  let full := i.unitCents * i.qty
  full - basisPoints full (tierOff i.qty)

def taxRates : Leanto.Map (String × Nat) Nat :=
  Leanto.Map.ofList [(("DE", 0), 700), (("DE", 1), 700), (("DE", 2), 1900), (("GB", 0), 0), (("GB", 1), 0), (("GB", 2), 2000), (("US", 0), 0), (("US", 1), 0), (("US", 2), 0)]

def Category.index : Category → Nat
  | .food => 0 | .books => 1 | .general => 2

def upper (s : String) : String := String.ofList (s.toList.map Char.toUpper)

@[leanto] def taxRate (country : String) (c : Category) : Except PriceError Nat :=
  match taxRates.get? (upper country.trimAscii.toString, c.index) with
  | some r => .ok r
  | none => .error (.unknownCountry country)

/-- `total` over `weights` in proportion, the cents lost to rounding to the last ones with any weight; sums to `total`. -/
@[leanto] def allocate (total : Nat) (weights : List Nat) : List Nat :=
  let sum := weights.foldl (· + ·) 0
  let (parts, _, _) := weights.foldl (fun (acc, given, seen) w =>
    let seen := seen + w
    let upTo := if sum == 0 then 0 else total * seen / sum
    (acc ++ [upTo - given], upTo, seen)) ([], 0, 0)
  parts

def couponOff (gross : Nat) : Option Coupon → Except PriceError Nat
  | some (.percent _ bp) => .ok (basisPoints gross (min bp 10000))
  | some (.amount _ cents minSpend) =>
    if gross < minSpend then .error (.belowMinimum minSpend gross) else .ok (min cents gross)
  | some (.freeShipping _) | none => .ok 0

def shippingFor (afterDiscount : Nat) : Option Coupon → Nat
  | some (.freeShipping _) => 0
  | _ => if afterDiscount ≥ 5000 then 0 else 495

@[leanto] def quote (o : Order) : Except PriceError Quote := do
  if o.items.isEmpty then throw .empty
  if let some bad := o.items.find? (·.qty == 0) then throw (.badQuantity bad.sku)
  let grosses := o.items.map lineGross
  let gross := grosses.foldl (· + ·) 0
  let off ← couponOff gross o.coupon
  let parts := allocate off grosses
  let lines ← (o.items.zip (grosses.zip parts)).mapM fun (i, g, d) => do
    let rate ← taxRate o.country i.category
    pure { sku := i.sku, gross := g, discount := d, tax := basisPoints (g - d) rate : LinePrice }
  let net := lines.foldl (fun a l => a + (l.gross - l.discount) + l.tax) 0
  let shipping := shippingFor (gross - off) o.coupon
  pure { lines, shipping, total := net + shipping, toPay := (net + shipping : Int) - o.balance }

/-- Splits a debt over `n` months, the first ones a cent more; a negative amount is a refund. -/
@[leanto] def instalments (cents : Int) (n : Nat) : List Int :=
  (List.range n).map fun (i : Nat) => cents / n + if (i : Int) < cents % n then 1 else 0

@[leanto] def bestSellers (orders : List Order) (top : Nat) : List (String × Nat) :=
  let counts : Leanto.Map String Nat := orders.foldl (fun m o => o.items.foldl (fun m i => m.insert i.sku (m.getD i.sku 0 + i.qty)) m) {}
  (counts.toList.mergeSort (fun a b => a.2 > b.2 || (a.2 == b.2 && !(b.1 < a.1)))).take top

end Small.Fixtures.Pricing
