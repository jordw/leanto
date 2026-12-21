import Leanto
import tests.fixtures.small.Fixtures.Models.B.Internal
/-! Model C: reaches for model B's internal `installFee`, whose name starts
like an instance's. Gen must refuse it like any other non-public call. -/
namespace Small.Fixtures.Models.C

/-- Calls B's `installFee`, which is not part of B's public API. -/
@[leanto] def feeCall (n : Nat) : Nat := Small.Fixtures.Models.B.installFee n

end Small.Fixtures.Models.C
