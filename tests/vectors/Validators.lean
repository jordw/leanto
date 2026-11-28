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
    ("ibanCheckDigits", .arr check.toArray)]).pretty
