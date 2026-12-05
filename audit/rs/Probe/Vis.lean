import Leanto
namespace Probe.Vis
structure Hidden where
  n : Nat
def mkHidden (n : Nat) : Hidden := ⟨n⟩
@[leanto] def exposeHidden (n : Nat) : Hidden := mkHidden n
@[leanto] def takeHidden (h : Hidden) : Nat := h.n
@[leanto] def report : List String := [toString (takeHidden (exposeHidden 3))]
end Probe.Vis
