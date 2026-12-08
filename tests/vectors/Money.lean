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

def intN (n : Int64) : Json := .str (toString n.toInt)
def optN : Option Int64 → Json
  | some n => intN n
  | none => .null

/-- A `Float`'s IEEE-754 bits as a decimal string (§3.5), so a language
test can reconstruct the *exact* double (`Float.toString` is C `%f`, six
decimals, and does not round-trip `5e-324`/`1e300`). -/
def floatBits (x : Float) : Json := .str (toString (Float.toBits x).toNat)

/- ## Float and Int64 (§3.4): round to a cent, convert at a Float rate,
apply a percentage, truncating splits, and the wrapping ledger. `x`/`rate`/
`pct` are `Float.toString` (C `%f`) for readability and `bits`/`rateBits`/
`pctBits` the exact IEEE-754 bits; the answers under test are
`round`/`convert`/`percent`/`split`/`remainder`/`sum`/`balance`. The `Float`
inputs (including `Float.nan`/`inf`) are derived by the Lean here, never by
a person. -/

def roundV : List Json :=
  [1.15, -1.15, 0.0, 2.5, -2.5, 123.5, -123.5, 124.5, -124.5, 0.3333,
   123.456, -0.5, 5e-324, 1e300, Float.nan, Float.inf, -Float.inf].map fun x =>
  Json.mkObj [("x", .str (Float.toString x)), ("bits", floatBits x), ("round", intN (roundCents x))]

def convV : List Json :=
  [(0, 1.25), (7, 0.5), (7, 2.5), (7, 2.0 / 3.0), (100, 1.5), (100, 1.005),
   (100, 0.3333333333), (12345, 1.15), (-12345, 1.15), (123456, 0.733333),
   (1, 0.01), (2, 0.1)].map fun (a, r) =>
  Json.mkObj [("amount", intN (Int64.ofInt a)), ("rate", .str (Float.toString r)),
    ("rateBits", floatBits r), ("convert", intN (convertCents (Int64.ofInt a) r))]

def pctV : List Json :=
  [(0, 100.0), (1, 12.5), (100, 50.0), (100, 3.3333333333), (100, -10.0),
   (100, 1.0 / 3.0), (12345, 15.0), (12345, 7.5), (-12345, 10.0), (7, 2.5)].map fun (a, p) =>
  Json.mkObj [("amount", intN (Int64.ofInt a)), ("pct", .str (Float.toString p)),
    ("pctBits", floatBits p), ("percent", intN (percentOf (Int64.ofInt a) p))]

def splitV : List Json :=
  [(0, 3), (7, 2), (-7, 2), (100, 3), (-100, 3), (100, 1), (999, 10), (-7, 3),
   (Int64.maxValue.toInt, 3), (-9, 4)].map fun (a, n) =>
  let am := Int64.ofInt a
  let nn := Int64.ofInt n
  Json.mkObj [("amount", intN am), ("n", intN nn), ("split", intN (splitCharge am nn)),
    ("remainder", intN (chargeRemainder am nn))]

/-- every ledger and pair, including the wraps `max + 1 = min`, `min + (-1) = max`. -/
def addV : List Json :=
  [(0, 0), (100, 50), (-100, 50), (Int64.maxValue.toInt, 1), (Int64.minValue.toInt, -1),
   (Int64.maxValue.toInt, Int64.maxValue.toInt)].map fun (a, b) =>
  Json.mkObj [("a", intN (Int64.ofInt a)), ("b", intN (Int64.ofInt b)),
    ("sum", intN (centsAdd (Int64.ofInt a) (Int64.ofInt b)))]

def ledgerV : List Json :=
  [([] : List Int64), ([100, -30, 5] : List Int64), ([Int64.maxValue, 1] : List Int64),
   ([-1, Int64.minValue] : List Int64)].map fun cs =>
  Json.mkObj [("charges", .arr (cs.map intN).toArray), ("balance", intN (ledgerBalance cs))]

def main : IO Unit := do
  let fmt := amounts.map fun x =>
    let s := format x
    Json.mkObj [("cents", int x), ("format", .str s), ("parse", opt (parse s)),
      ("plain", .str (String.ofList (s.toList.filter (· != ',')))),
      ("parsePlain", opt (parse (String.ofList (s.toList.filter (· != ',')))))]
  let prs := strings.map fun s => Json.mkObj [("input", .str s), ("parse", opt (parse s))]
  IO.println (Json.mkObj [("format", .arr fmt.toArray), ("parse", .arr prs.toArray),
    ("round", .arr roundV.toArray), ("convert", .arr convV.toArray),
    ("percent", .arr pctV.toArray), ("split", .arr splitV.toArray),
    ("add", .arr addV.toArray), ("ledger", .arr ledgerV.toArray)]).pretty
