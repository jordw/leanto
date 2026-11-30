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
     ("héllo", "hé"), ("héllo", "lo"), ("😀x", "😀"), ("x😀", "😀"), ("aaa", "aa")].map fun (s, a) => (w, s!"{s}|{a}")
  let jps := ["", "0", "7", "123456789012345678901234567890"].flatMap fun o =>
    ["a", "b"].flatMap fun m => ["-5", "0", "3", "100"].flatMap fun x => ["0", "4", "1000"].map fun c =>
      ("joinPoints", s!"{o},{m},{x},{c}")
  let actions := ["stop", "wake", "move", "close", "pause"]
  let enums := actions.flatMap fun a => actions.map fun b => ("enumEq", s!"{a},{b}")
  let cases := (deep ++ parse ++ affixes ++ jps ++ enums).map fun (w, a) =>
    Json.mkObj [("which", .str w), ("arg", .str a), ("result", .str (run w a))]
  IO.println (Json.arr cases.toArray).pretty
