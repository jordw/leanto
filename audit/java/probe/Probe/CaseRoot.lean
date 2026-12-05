import Leanto
import Probe.Cases.Util
import Probe.Cases.util
/-! Two modules whose names differ only in case (`Probe.Cases.Util`, `Probe.Cases.util`). -/
namespace Probe.CaseRoot
@[leanto] def both (n : Nat) : Nat := Probe.Cases.Util.upper n + Probe.Cases.util.lower n
end Probe.CaseRoot
