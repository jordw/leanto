import Leanto

/-! Parameters that nothing reads: of each way that Rust passes one (tests/genout/unused-param.sh). -/
set_option linter.unusedVariables false
namespace Fixtures.UnusedParam

structure Access where
  names : List String
  level : Nat

@[leanto] def allowed (a : Access) (secrets : List String) (n : Nat) : Bool := a.names.length > n
@[leanto] def plain (secrets : Nat) (n : Nat) : Nat := n + 1
@[leanto] def pick (secrets : Access) (o : Option Nat) (on : Bool) : Nat := match o with | some _ => 1 | none => 0

end Fixtures.UnusedParam
