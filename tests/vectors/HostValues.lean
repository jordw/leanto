import Fixtures.HostValues

/-! Lean's answers for `Fixtures.HostValues` on valid inputs, which
tests/py/host_values_test.py and tests/py/recursion_test.py build in Python
(host values: a map the host keeps changing after passing it in must not
change the answer; recursion through a lambda and through `List.map` over a
nested inductive, deep). Each case is `{"call", "result"}`. -/

open Lean Std Fixtures.HostValues

def m1 : HashMap String Nat := ({} : HashMap String Nat).insert "a" 1

def main : IO Unit := do
  let cases : List (String × String) := [
    ("half 7", toString (half 7)),
    ("total [1, 2, 3]", toString (total [1, 2, 3])),
    ("itemQty pen 2", toString (itemQty { name := "pen", qty := 2 })),
    ("optTotal (some [1, 2])", toString (optTotal (some [1, 2]))),
    ("optTotal none", toString (optTotal none)),
    ("colorCode green", toString (colorCode .green)),
    ("shout café", shout "café"),
    ("boxBump 41", toString (boxBump ⟨41⟩)),
    ("orderSize sample", toString (orderSize sample)),
    ("pairGet (keepPair (1, a=1)) a", toString (pairGet (keepPair (1, m1)) "a")),
    ("boxGet (keepBox a=1) a", toString (boxGet (keepBox ⟨m1⟩) "a")),
    ("shelfGet sample 0 pen", toString (shelfGet sample 0 "pen")),
    ("namedLen ab 3", toString (namedLen { str := "ab", int := 3 })),
    ("depthVia 200", toString (depthVia 200)),
    ("total (spine 200)", toString (spine 200).total),
    ("depth (spine 200)", toString (spine 200).depth),
    ("depthVia 20000", toString (depthVia 20000)),
    ("total (spine 20000)", toString (spine 20000).total),
    ("depth (spine 20000)", toString (spine 20000).depth)
  ]
  let js := cases.map fun (c, r) => Json.mkObj [("call", .str c), ("result", .str r)]
  IO.println ("[\n" ++ ",\n".intercalate (js.map (·.compress)) ++ "\n]")
