import Shelf
open Shelf.Rb Shelf.Maps

def pairs : List (String × Nat) := [("a", 1), ("b", 2), ("a", 3), ("c", 0)]

/-- A Lean map as a Ruby Hash literal. -/
def hashRb (m : Std.HashMap String Nat) : String :=
  "{" ++ ", ".intercalate (m.toList.map fun (k, v) => s!"{rb k} => {v}") ++ "}"

def checks : List String := [loadTree "shelf",
  raw "require \"json\"",
  raw "M = Shelf::Maps",
  raw "$m = M.by_name([[\"a\", 1], [\"b\", 2], [\"a\", 3], [\"c\", 0]])",
  raw "$expected = " ++ hashRb (byName pairs),
  chk "to_h" "$m.to_h == $expected" true,
  chk "to_json" "JSON.parse(JSON.generate($m)) == $expected" true,
  chk "select is a Hash" "$m.select { |_, v| v > 0 } == $expected.select { |_, v| v > 0 }" true,
  chk "transform_values" "$m.transform_values { _1 + 1 } == $expected.transform_values { _1 + 1 }" true,
  chk "dig" "$m.dig(\"a\")" ((byName pairs).get? "a"),
  chk "fetch" "$m.fetch(\"b\")" ((byName pairs).get! "b"),
  chk "fetch default" "$m.fetch(\"z\", 7)" 7,
  chk "getOr" "M.get_or($m, \"a\")" (getOr (byName pairs) "a"),
  chk "getOr missing" "M.get_or($m, \"z\")" (getOr (byName pairs) "z"),
  raises "fetch missing" "KeyError" "$m.fetch(\"z\")"]

#eval emit checks
