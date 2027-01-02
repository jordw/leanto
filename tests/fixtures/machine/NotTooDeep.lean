import tests.fixtures.machine.DeepMacros
/-! As TooDeep.lean, and not more than leanto follows: every language takes it (tests/genout/too-deep.sh). -/
namespace Fixtures.NotTooDeep
open Fixtures.Deep

set_option maxRecDepth 100000
@[leanto] def sum (n : Nat) : Nat := sum! 150 n
@[leanto] def pick (n : Nat) : Nat := pick! 150 n
@[leanto] def lets (n : Nat) : Nat := lets! 150 n

end Fixtures.NotTooDeep
