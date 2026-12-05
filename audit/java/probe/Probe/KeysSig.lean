import Leanto
import Std.Data.HashMap
open Std
namespace Probe.KeysSig
@[leanto] structure CI where
  s : String
instance : BEq CI := ⟨fun a b => a.s.length == b.s.length⟩
instance : Hashable CI := ⟨fun a => hash a.s.length⟩
/-- the map in a signature -/
@[leanto] def get1 (m : HashMap CI Nat) (b : String) : Option Nat := m[(⟨b⟩ : CI)]?
/-- a local map, written with `HashMap.emptyWithCapacity` -/
@[leanto] def get2 (a b : String) : Option Nat :=
  (((HashMap.emptyWithCapacity 8 : HashMap CI Nat)).insert ⟨a⟩ 1)[(⟨b⟩ : CI)]?
/-- a local map from `ofList` -/
@[leanto] def get3 (a b : String) : Option Nat :=
  (HashMap.ofList [((⟨a⟩ : CI), 1)])[(⟨b⟩ : CI)]?
end Probe.KeysSig
