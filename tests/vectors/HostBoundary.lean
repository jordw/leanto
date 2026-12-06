import Fixtures.HostBoundary

/-! Lean's results for tests/ts/hostboundary.test.ts, which calls
`Fixtures.HostBoundary` with keys a host built (some with extra properties,
which must not matter) and checks that invalid arguments are refused. One
JSON object: case name → Lean's result, printed with `toString`/`repr`. -/

open Lean Std Fixtures.HostBoundary

def k : Pt := ⟨1, 2⟩
def t : Tagged := ⟨⟨1, 2⟩, .green, "a"⟩

def results : List (String × String) := [
  ("lookup", toString (lookup (HashMap.ofList [(k, 5)]) k)),
  ("lookupMissing", toString (lookup (HashMap.ofList [(k, 5)]) ⟨2, 1⟩)),
  ("bumpBump", toString (let m := bump (bump {} k) k; (size m, lookup m k))),
  ("has", toString (has (HashMap.ofList [(k, 5)]) k)),
  ("dropSize", toString (size (drop (HashMap.ofList [(k, 5)]) k))),
  ("ptEq", toString (ptEq k k)),
  ("tally", toString (tally [k, k, ⟨2, 1⟩, k] k)),
  ("tallyShifted", toString (tallyShifted [k, k, ⟨0, 2⟩])),
  ("bumpTagged", toString (let m := bumpTagged (bumpTagged {} t) t; (sizeTagged m, lookupTagged m t))),
  ("bumpPair", toString (sizePair (bumpPair (bumpPair {} (k, 1)) (k, 1)))),
  ("area", toString (area (.circle 2))),
  ("totalArea", toString (totalArea [.circle 1, .square 3])),
  ("colorCode", toString (colorCode .blue)),
  ("dec", toString (dec 5)),
  ("u8inc", toString (u8inc 255)),
  ("len", toString (len "héllo 😀")),
  ("total", toString (total [1, 2])),
  ("orZero", toString (orZero (some 4))),
  ("units", toString (units ⟨[⟨"a", 2, 7⟩, ⟨"b", 3, 255⟩], some "n", some 1, ⟨"c", 4, 0⟩⟩)),
  ("ptMap", toString (ptMap 1000)),
  ("natMap", toString (natMap 1000)),
  ("pairSum", toString (pairSum (3, 250)))]

def main : IO Unit :=
  IO.println (Json.mkObj (results.map fun (n, r) => (n, Json.str r))).pretty
