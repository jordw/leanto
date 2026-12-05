import Leanto
import Std.Data.HashMap
-- The maps generated code returns (finding #14 of audit/rb/REPORT.md)
namespace Shelf.Maps

@[leanto] def byName (xs : List (String × Nat)) : Std.HashMap String Nat :=
  xs.foldl (fun m (k, v) => m.insert k v) {}

@[leanto] def getOr (m : Std.HashMap String Nat) (k : String) : Nat := m.getD k 0

end Shelf.Maps
