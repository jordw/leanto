import Fixtures.Cases

/-! Conformance vectors for `Fixtures.Cases`: `{which, arg, result}` with
Lean's own result. The deep recursions run 20,000 deep (twice JavaScript's
call stack, twenty times Python's); not deeper, because building a list one
`::` at a time is quadratic on the hosts' arrays (findings.md). -/

open Lean Fixtures.Cases

def strings : List String :=
  ["", "0", "5", "05", "587", "-587", "-0", "-", "+5", " 5", "5 ", "2+3", "0xff", "1_000",
   "100_000_000", "_1", "1_", "1__0", "-_1", "-0_1", "١٢", "18446744073709551616",
   "-340282366920938463463374607431768211456", "12a", "--5"]

def main : IO Unit := do
  let deep := ["sumList", "doubleAll", "maxList", "alternate", "evens", "addDigits", "triangle", "isort", "joinWith"].flatMap
    fun w => [0, 1, 7, 1000, 20000].map fun k => (s!"deep.{w}", toString k)
  let parse := ["toNat?", "toInt?", "isNat", "isInt"].flatMap fun w => strings.map (w, ·)
  let affixes := ["startsWith", "endsWith"].flatMap fun w =>
    [("", ""), ("abc", ""), ("abc", "a"), ("abc", "c"), ("abc", "abc"), ("abc", "abcd"), ("ab", "b"),
     ("héllo", "hé"), ("héllo", "lo"), ("😀x", "😀"), ("x😀", "😀"), ("aaa", "aa"),
     ("abc", "c"), ("cba", "c"), ("é", "é"), ("😀", "😀"), ("", "x")].map fun (s, a) => (w, s!"{s}|{a}")
  let jps := ["", "0", "7", "123456789012345678901234567890"].flatMap fun o =>
    ["a", "b"].flatMap fun m => ["-5", "0", "3", "100"].flatMap fun x => ["0", "4", "1000"].map fun c =>
      ("joinPoints", s!"{o},{m},{x},{c}")
  let actions := ["stop", "wake", "move", "close", "pause"]
  let enums := actions.flatMap fun a => actions.map fun b => ("enumEq", s!"{a},{b}")
  let max := 2 ^ 53 - 1
  let nats : List Nat := [0, 1, 2, 7, 1700000000000, max - 1, max, max + 1, max + 5, 10 ^ 20]
  let ints : List Int := [0, 1, -1, 7, -7, 1700000000000, max, -max, (max : Int) + 1, -(max : Int) - 1, 10 ^ 20, -(10 ^ 20)]
  let n53s := nats.flatMap fun a => nats.map fun b => ("n53", s!"{a},{b}")
  let i53s := ints.flatMap fun a => ints.map fun b => ("i53", s!"{a},{b}")
  let leases := [((1700000000000 : Int), (30000 : Nat)), (0, 0), (-5, 10), (max, 1), (-max, max), (max - 3, 10)].map
    fun (f, ms) => ("lease", s!"{f},{ms}")
  -- nested `Option`s: `x` is `none`, `-` is `some none` (`Fixtures.NestedOption`)
  let opts := ["x", "-", "0", "5"]
  let nested := opts.map ("nested.ops", ·) ++
    opts.flatMap (fun a => opts.map fun b => ("nested.eq", s!"{a},{b}")) ++
    ["t,0", "f,0", "t,2", "f,3"].map ("nested.unit", ·) ++
    ["", "-", "3", "-,7,0", "0,-,9", "6,-", "2,4"].map ("nested.list", ·) ++
    ["k0", "-,k0", "3,k0", "0,k0", "3,-,k1", "3,-,k2", "-,5,k1"].map ("nested.map", ·) ++
    ["x,t", "-,f", "4,t"].map ("nested.slots", ·)
  let cases := (deep ++ parse ++ affixes ++ jps ++ enums ++ n53s ++ i53s ++ leases ++ nested).map fun (w, a) =>
    Json.mkObj [("which", .str w), ("arg", .str a), ("result", .str (run w a))]
  IO.println (Json.arr cases.toArray).pretty
