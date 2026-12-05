import Leanto
-- version 2 of the same library: `get?` added above `get_`
namespace Probe.RenameB
@[leanto] def get? (xs : List Nat) (i : Nat) : Option Nat := xs[i]?
@[leanto] def get_ (xs : List Nat) (i : Nat) : Nat := xs.getD i 2
end Probe.RenameB
