import Examples.Validators

/-! Conformance vectors for `Examples.Validators`: Lean's Luhn verdicts and
check digits, and IBAN verdicts and check digits, on published examples,
their corruptions and generated numbers, as JSON. -/

open Lean Examples.Validators

def luhnInputs : List String :=
  let fixed := ["", "0", "00", "1", "18", "26", "79927398713", "79927398710", "79927398711",
    "4111111111111111", "4111111111111112", "5555555555554444", "378282246310005", "6011111111111117",
    "4012888888881881", "1234567812345670", "1234567812345678", "49927398716", "49927398717",
    "356938035643809", "490154203237518", " 4111111111111111", "4111 1111 1111 1111", "4111-1111",
    "abc", "12a4", "٣", "0000000000000000", "9999999999999995", "99999999999999999999999999999999997"]
  -- digit strings of every length up to 40 from a simple generator
  let gen := (List.range 80).map fun i =>
    String.ofList ((List.range (i / 2 + 1)).map fun j => digitChar ((i * 7 + j * j * 13 + j) % 10))
  fixed ++ gen

def ibanInputs : List String :=
  let examples := ["GB82WEST12345698765432", "GB82 WEST 1234 5698 7654 32", "gb82 west 1234 5698 7654 32",
    "DE89370400440532013000", "DE89 3704 0044 0532 0130 00", "FR1420041010050500013M02606",
    "NL91ABNA0417164300", "BE68539007547034", "CH9300762011623852957", "ES9121000418450200051332",
    "IT60X0542811101000000123456", "NO9386011117947", "SA0380000000608010167519",
    "MT84MALT011000012345MTLCAST001S", "LC55HEMM000100010012001200023015", "AL47212110090000000235698741"]
  let broken := ["", "GB", "GB82", "GB82 ", "GB82W", "GB00WEST12345698765432", "GB83WEST12345698765432",
    "GB82WEST12345698765433", "GB82WEST12345698765423", "GB82TEST12345698765432", "1B82WEST12345698765432",
    "G182WEST12345698765432", "GBX2WEST12345698765432", "GB82WEST1234569876543-", "GB82WEST12345698765432!",
    "GB82WEST123456987654320000000000000000", "GB82\tWEST12345698765432", "ÄB82WEST12345698765432",
    "GB82WEST12345698765432 ", "  GB82WEST12345698765432", "GB82WEST1234569876543ß"]
  -- single-character changes of a valid IBAN
  let base := "DE89370400440532013000".toList
  let subst := (List.range base.length).flatMap fun i =>
    [String.ofList (base.set i (digitChar ((digitVal base[i]! + 1) % 10))), String.ofList (base.set i 'Q')]
  examples ++ broken ++ subst

def checkInputs : List (String × String) :=
  [("GB", "WEST12345698765432"), ("DE", "370400440532013000"), ("FR", "20041010050500013M02606"),
   ("NL", "ABNA0417164300"), ("BE", "539007547034"), ("NO", "86011117947"), ("XX", "0"), ("ZZ", "ZZZZ"),
   ("AA", "1"), ("QQ", "000000000000000000000000000000")] ++
  (List.range 40).map fun i =>
    (String.ofList [Char.ofNat (65 + i % 26), Char.ofNat (65 + i * 7 % 26)],
     String.ofList ((List.range (i % 30 + 1)).map fun j =>
       if (i + j) % 3 == 0 then Char.ofNat (65 + (i * j) % 26) else digitChar ((i * 31 + j * 17) % 10)))

def i8 (x : Int8) : Json := .str (toString x.toInt)
def i16 (x : Int16) : Json := .str (toString x.toInt)
def i32 (x : Int32) : Json := .str (toString x.toInt)
def i64 (x : Int64) : Json := .str (toString x.toInt)
def o8 : Option Int8 → Json | some n => i8 n | none => .null
def o16 : Option Int16 → Json | some n => i16 n | none => .null
def o32 : Option Int32 → Json | some n => i32 n | none => .null
def o64 : Option Int64 → Json | some n => i64 n | none => .null

/- ## Fixed-width fields (§3.4 IntN)
The `v`/`x` fields are `Float.toString` (C `%f`) for readability (`bits`
carries the exact IEEE-754 bits a test reconstructs the double from); the
answers under test are `fitsI8/16/32`, `i8/i16/i32/i64` (each `parseI*` of
the input, `none` on overflow), `floatToI32`, `wireCount`, `checksum` and
`valid` (`frameValid`). All expected values are Lean's own (`Float.nan`,
`min`/`max` included). -/

def floatBits (x : Float) : Json := .str (toString (Float.toBits x).toNat)

def fitsV : List Json :=
  let mk (v : List Int64) := v.map fun x => Json.mkObj
    [("v", i64 x), ("fitsI8", .bool (fitsI8 x)), ("fitsI16", .bool (fitsI16 x)),
     ("fitsI32", .bool (fitsI32 x))]
  mk ([0, 1, -1, 127, -128, 128, -129, 255, 256, 32767, -32768, 32768, -32769,
      2147483647, -2147483648, 2147483648, Int64.maxValue, Int64.minValue] : List Int64)

def parsesV : List Json :=
  ["0", "1", "-1", "127", "-128", "128", "-129", "999", "+5", "", "-",
   "abc", "12x4", "32767", "-32768", "32768", "12345", "-12345",
   "2147483647", "-2147483648", "2147483648", "-9999999999",
   "9223372036854775807", "-9223372036854775807", "-9223372036854775808"].map fun s =>
  Json.mkObj [("input", .str s), ("i8", o8 (parseI8 s)), ("i16", o16 (parseI16 s)),
    ("i32", o32 (parseI32 s)), ("i64", o64 (parseInt64 s))]

def ftoiV : List Json :=
  let mk (xs : List Float) := xs.map fun x =>
    Json.mkObj [("x", .str (Float.toString x)), ("bits", floatBits x), ("i32", i32 (floatToI32 x))]
  mk ([0.0, 3.7, -3.7, 300.0, 40000.0, 2147483647.9, 2.2e9, Float.nan,
       1e30, 5e-324, -1e9] : List Float)

def bytesV : List Json :=
  let p255 := String.ofList ((List.range 255).map fun i => digitChar (i % 10))
  let payloads := ["", "0", "9", "123", "4111111111111111", p255]
  payloads.map fun p =>
    Json.mkObj [("payload", .str p), ("wireCount", i8 (wireCount p)),
      ("checksum", i8 (byteChecksum p))]

def framesV : List Json :=
  let p255 := String.ofList ((List.range 255).map fun i => digitChar (i % 10))
  [((3 : Int8), "123"), ((3 : Int8), "12"), ((3 : Int8), "124"), ((0 : Int8), ""),
   ((127 : Int8), "123"), ((-1 : Int8), p255)].map fun (c, p) =>
  let cb := byteChecksum p
  Json.mkObj [("count", i8 c), ("payload", .str p), ("checksum", i8 cb),
    ("valid", .bool (frameValid c cb p))]

def main : IO Unit := do
  let luhn := luhnInputs.map fun s =>
    Json.mkObj [("input", .str s), ("valid", .bool (luhnValid s)),
      ("checkDigit", .str (String.singleton (luhnCheckDigit s)))]
  let iban := ibanInputs.map fun s => Json.mkObj [("input", .str s), ("valid", .bool (ibanValid s))]
  let check := checkInputs.map fun (c, b) =>
    let d := ibanCheckDigits c b
    Json.mkObj [("country", .str c), ("bban", .str b), ("checkDigits", .str d),
      ("valid", .bool (ibanValid (c ++ d ++ b)))]
  IO.println (Json.mkObj [("luhn", .arr luhn.toArray), ("iban", .arr iban.toArray),
    ("ibanCheckDigits", .arr check.toArray),
    ("fits", .arr fitsV.toArray), ("parses", .arr parsesV.toArray),
    ("floatToI32", .arr ftoiV.toArray), ("bytes", .arr bytesV.toArray),
    ("frames", .arr framesV.toArray)]).pretty
