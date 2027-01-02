import tests.fixtures.machine.DeepMacros
/-! Expressions inside one another, more than leanto follows (tests/genout/too-deep.sh): each has a reason that says so. -/
namespace Fixtures.TooDeep
open Fixtures.Deep

set_option maxRecDepth 100000
@[leanto] def sum (n : Nat) : Nat := sum! 1200 n
@[leanto] def pick (n : Nat) : Nat := pick! 1200 n
@[leanto] def lets (n : Nat) : Nat := lets! 1200 n

end Fixtures.TooDeep
