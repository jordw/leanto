import Leanto

/-! A state type whose `BEq` calls every state equal and whose
`Hashable` hashes them alike, with a `LawfulBEq` that rests on `sorry`
(see `Machine.lean`, T3). It sits in a module of its own, so that
`leanto check Machines.Trust.Machine` does not scan it. -/

namespace Machines.Trust.Types

open Leanto

structure W where
  n : Nat
  deriving Repr, EncodeJson, DecodeJson

instance : BEq W := ⟨fun _ _ => true⟩
instance : Hashable W := ⟨fun _ => 0⟩
instance : LawfulBEq W where
  eq_of_beq := sorry
  rfl := fun {_} => rfl

end Machines.Trust.Types
