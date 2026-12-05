import Leanto

/-! Declarations named like the JavaScript globals generated code calls
(TypeScript audit #8): in TypeScript they get a `_` (`String_`), so
`String(n)` and `BigInt(xs.length)` still reach the globals. Replayed as
`globals.*` by `Fixtures.Cases.run`. -/

namespace Fixtures.Globals

@[leanto] def String (n : Nat) : Nat := n * 5
@[leanto] def BigInt (n : Nat) : Nat := n + 7
@[leanto] def Number (n : Nat) : Nat := n * n
@[leanto] def Math (n : Nat) : Nat := max n 3

/-- Uses the declarations and, in TypeScript, the globals of the same names
(`toString` is `String(…)`, a length is `BigInt(….length)`). -/
@[leanto] def runGlobals (w arg : _root_.String) : _root_.String :=
  let xs := (arg.splitOn ",").filterMap _root_.String.toNat?
  if w == "all" then
    s!"{String xs.length} {BigInt xs.length} {Number (xs.foldl (· + ·) 0)} {Math (xs.headD 0)} {toString xs}"
  else "unknown"

end Fixtures.Globals
