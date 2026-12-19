import Leanto
/-! Model B, internal: what B's public operations use but do not publish. -/
namespace Small.Fixtures.Models.B

/-- B's internal helper: not part of B's public API. -/
def helper (n : Nat) : Nat := n + n + 1

/-- B's internal fee: not part of B's public API, though its name starts
like an instance's (`inst…`). -/
def installFee (n : Nat) : Nat := n + 2

/-- `helper`, published. -/
@[leanto] def viaHelper (n : Nat) : Nat := helper n

end Small.Fixtures.Models.B
