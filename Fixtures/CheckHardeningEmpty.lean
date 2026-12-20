import Leanto

/-! Fixture for `tests/machine/check-hardening.sh`: a module with no
`@[leanto_machine]`, no specs and no proofs. `leanto check` on it prints
a note on stderr naming it and still exits 0. -/

namespace Fixtures.CheckHardeningEmpty

/-- A plain definition; nothing for `leanto check` to check. -/
def answer : Nat := 42

end Fixtures.CheckHardeningEmpty
