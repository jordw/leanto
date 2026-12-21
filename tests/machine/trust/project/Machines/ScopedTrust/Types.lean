import Leanto

/-! The instances of `Types.lean`, but `scoped`: they exist only where
`Machines.ScopedTrust.Types` is open (see `Machine.lean`,
`tests/machine/trust/scoped.sh`). A machine declared there captures them; a
checker that looks the instances up again somewhere they are not in
scope finds none, or others. -/

namespace Machines.ScopedTrust.Types

open Leanto

structure V where
  n : Nat
  deriving Repr, EncodeJson, DecodeJson

scoped instance : BEq V := ⟨fun _ _ => true⟩
scoped instance : Hashable V := ⟨fun _ => 0⟩
scoped instance : LawfulBEq V where
  eq_of_beq := sorry
  rfl := fun {_} => rfl

end Machines.ScopedTrust.Types
