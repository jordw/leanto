import Fixtures.GoHost

/-! Lean's results for `Fixtures.GoHost`, which tests/go/gohost_test.go
replays: `{"which", "result"}`, one per line. -/

open Lean Fixtures.GoHost

def case (which : String) (result : String) : Json :=
  Json.mkObj [("which", .str which), ("result", .str result)]

def main : IO Unit := do
  let order : Order := { name := "o", tags := ["a", "b"], color := .green, shape := .circle "c" 2,
                         note := some "n", initial := 'é' }
  let cases := [
    case "total.wrap12" (toString (total (wrap [1, 2]))),
    case "describe" (describe order),
    case "describe.default" (describe { name := "", tags := [], color := .red, shape := .dot,
                                        note := none, initial := 'a' }),
    case "utf8Info" (utf8Info "aéb"),
    case "charNat" (toString (charNat '𝄞')),
    case "circleArea" (toString (circleArea { radius := 5 })),
    case "mapNames" (",".intercalate (mapNames (fun k => toString (k * 2)) [1, 2, 3])),
    case "pathDepth.10000" (toString (pathDepth 10000)),
    case "pathDepth.100000" (toString (pathDepth 100000))]
  IO.println "["
  IO.println (",\n".intercalate (cases.map (·.compress)))
  IO.println "]"
