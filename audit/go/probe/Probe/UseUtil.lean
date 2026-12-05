import Leanto
import Probe.Util
/-! A helper whose Go name is the import name of another generated package. -/
namespace Probe.UseUtil
def util (n : Nat) : Nat := n + 1
@[leanto] def both (n : Nat) : Nat := Probe.Util.triple (util n)
#eval both 1
end Probe.UseUtil
