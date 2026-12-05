import Leanto
-- version 1 of a library: only `get_`
namespace Probe.RenameA
@[leanto] def get_ (xs : List Nat) (i : Nat) : Nat := xs.getD i 2
end Probe.RenameA
