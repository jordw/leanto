import tests.fixtures.small.Fixtures.Models.Uses.Api
/-! What the functions of Uses/Api.lean say of values that are made here, for report-run.sh. -/
namespace Uses
open Rules
def yes (b : Bool) : String := if b then "y" else "n"
@[leanto] def report (n : Nat) : String :=
  let p : Plain := .node (.leaf n) (.leaf 1)
  let r : Rule := .not (.any ["x", "y"])
  yes (asks (.any ["x"])) ++ yes (asks r) ++ yes (holds "x" (.one r p)) ++ yes (holds "z" (.either (.one (.any []) p) (.one r p))) ++ " " ++
    toString (more p) ++ " " ++ toString (times n 3) ++ " " ++ toString (twice n)
end Uses
