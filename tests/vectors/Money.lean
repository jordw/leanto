import Examples.Money

/-! Conformance vectors for `Examples.Money`: Lean's `format` of many
amounts (every digit count up to past 2^64, both signs, every cents
boundary) with `parse` of the result and of its separator-free variant,
and `parse` of strings it must accept or reject, as JSON (§3.5: integers as
strings, `none` as `null`). -/

open Lean Examples.Money

def int (n : Int) : Json := .str (toString n)

def opt : Option Int → Json
  | some n => int n
  | none => .null

def amounts : List Int :=
  let base : List Int := [0, 1, 5, 9, 10, 42, 99, 100, 101, 105, 110, 999, 1000, 1001, 9999, 10000,
    12345, 99999, 100000, 100001, 123456, 999999, 1000000, 9999999, 10000000, 99999999, 100000000,
    123456789, 1000000000, 2147483647, 2147483648, 4294967295, 4294967296,
    9223372036854775807, 9223372036854775808, 18446744073709551615, 18446744073709551616,
    123456789012345678901234567890]
  let powers := (List.range 25).flatMap fun k => [(10 : Int) ^ k, 10 ^ k - 1, 10 ^ k + 1]
  let mixed := (List.range 60).map fun i => (Int.ofNat (i * 7919 * 104729 * (i + 3)) % 10 ^ (i % 17 + 1))
  let pos := base ++ powers ++ mixed
  pos ++ pos.map (- ·)

def strings : List String :=
  [ "$0.00", "$0.05", "-$0.05", "$1,234.56", "-$1,234.56", "$1234.56", "-$1234.56",
    "$1,234,567.89", "$1234567.89", "$999.99", "$1,000.00", "$1000.00",
    -- rejected
    "", "$", "-$", "-", "$.", "$.00", "$0.", "$0.0", "$0.000", "$1.5", "$1", "1.00", "1,234.56",
    "-$0.00", "--$1.00", "$-1.00", "+$1.00", "$+1.00", " $1.00", "$1.00 ", "$ 1.00", "$1 .00",
    "$01.00", "$00.00", "$001,234.00", "$0,123.00", "$0,000.00",
    "$12,34.56", "$1,2345.67", "$1234,567.89", "$1,234567.89", "$,123.00", "$123,.00",
    "$1,,234.00", "$1,234,.00", "$1.234,56", "$1,234.5,6", "$1,234.56.", "$1..00", "$1.0a",
    "$a.00", "$1a.00", "$¹.00", "$١.٠٠", "€1.00", "USD 1.00", "$1,000,000", "$1e3.00",
    "$12,345,678,901,234,567,890.12", "$12345678901234567890.12", "$12,345678901234567890.12"]

/- Conversions and percentages at rates in ten-thousandths, splits, sums and ledgers. -/

def pairs (f : String) (g : Int → Int → Int) (as bs : List Int) : List Json :=
  as.flatMap fun a => bs.map fun b => Json.mkObj [("a", int a), ("b", int b), (f, int (g a b))]

def cents : List Int := [0, 1, 2, 7, 100, 999, 1490, 12345, 123456, 9223372036854775807].flatMap fun n => [n, -n]
def rates : List Int := [0, 1, 100, 3333, 5000, 7333, 10000, 10050, 11500, 12500, 25000, -1000]

def convV : List Json := pairs "convert" convertCents cents rates
def pctV : List Json := pairs "percent" percentOf cents rates
def splitV : List Json := (cents.flatMap fun a => ([0, 1, 2, 3, 4, 10, -3] : List Int).map fun n =>
  Json.mkObj [("amount", int a), ("n", int n), ("split", int (splitCharge a n)), ("remainder", int (chargeRemainder a n))])
def addV : List Json := pairs "sum" centsAdd cents [1, -1, 9223372036854775807]
def ledgerV : List Json := ([[], [100, -30, 5], [9223372036854775807, 1], cents] : List (List Int)).map fun cs =>
  Json.mkObj [("charges", .arr (cs.map int).toArray), ("balance", int (ledgerBalance cs))]

def main : IO Unit := do
  let fmt := amounts.map fun x =>
    let s := format x
    Json.mkObj [("cents", int x), ("format", .str s), ("parse", opt (parse s)),
      ("plain", .str (String.ofList (s.toList.filter (· != ',')))),
      ("parsePlain", opt (parse (String.ofList (s.toList.filter (· != ',')))))]
  let prs := strings.map fun s => Json.mkObj [("input", .str s), ("parse", opt (parse s))]
  IO.println (Json.mkObj [("format", .arr fmt.toArray), ("parse", .arr prs.toArray),
    ("convert", .arr convV.toArray),
    ("percent", .arr pctV.toArray), ("split", .arr splitV.toArray),
    ("add", .arr addV.toArray), ("ledger", .arr ledgerV.toArray)]).pretty
