import Fixtures.JavaHost

/-! Lean's results for Fixtures/JavaHost.lean at the edges of each type
(`0`, `255`, `U+D7FF`, `U+E000`, `U+10FFFF`…), which tests/java/HostChecksTest.java
replays: values in their Lean type give these results, values outside it
(a negative `Nat`, a `UInt8` of 300, a surrogate) are refused by the
generated code. Each case is `{"fn", "args", "result"}`, numbers as strings. -/

open Lean Fixtures.JavaHost

def nat (n : Nat) : Json := .str (toString n)

def case (fn : String) (args : List Json) (result : Json) : Json :=
  Json.mkObj [("fn", .str fn), ("args", .arr args.toArray), ("result", result)]

def main : IO Unit := do
  let nats := [0, 1, 2, 255, 256, 18446744073709551616]
  let u8s : List UInt8 := [0, 1, 127, 255]
  let u16s : List UInt16 := [0, 255, 65535]
  let chars : List Nat := [0, 0x41, 0xD7FF, 0xE000, 0xFFFF, 0x10000, 0x10FFFF]
  let strs := ["", "abc", "é😀", String.singleton (Char.ofNat 0x10FFFF)]
  let cases :=
    nats.map (fun n => case "natFact" [nat n] (.bool (natFact n))) ++
    u8s.map (fun x => case "u8Fact" [nat x.toNat] (.bool (u8Fact x))) ++
    u16s.map (fun x => case "u16Fact" [nat x.toNat] (.bool (u16Fact x))) ++
    chars.map (fun c => case "charFact" [nat c] (.bool (charFact (Char.ofNat c)))) ++
    strs.map (fun s => case "strLen" [.str s] (nat (strLen s))) ++
    [case "nestedSum" [] (nat (nestedSum [some (5, 255), none, some (0, 0), some (2^70, 1)])),
     case "mapSum" [] (nat (mapSum (Std.HashMap.ofList [("a", 1), ("b", 2^65)]))),
     case "readingFact" [nat 2, .str "t", .arr #[nat 0, nat 65535]] (.bool (readingFact ⟨2, "t", [0, 65535], some 'x'⟩)),
     case "boxSum" [nat 1, nat 2, nat 3] (nat (boxSum (boxNats [1, 2, 3]))),
     case "adder" [nat 3, nat 4] (nat (adder 3 4)),
     case "adder2" [nat 1, nat 2, nat 3] (nat (adder2 1 2 3)),
     case "halve" [nat 9] (nat (halve 9)),
     case "addAll" [nat 10, nat 1, nat 2] (.arr ((addAll 10 [1, 2]).map nat).toArray)]
  IO.println (Json.arr cases.toArray).pretty
