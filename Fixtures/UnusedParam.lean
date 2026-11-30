import Leanto

/-! Type parameters no field uses. Rust (E0392) and strict TypeScript reject
them, so `leanto gen` drops them (`IR.dropUnusedTypeParams`) for every
language. Every language must compile this. -/

namespace Fixtures.UnusedParam
/-- A type parameter no field uses (a phantom tag). -/
@[leanto] structure Tagged (α : Type) where
  n : Nat
@[leanto] inductive Either (α β : Type) where
  | left (a : α)
  | none
@[leanto] def bump (t : Tagged String) : Tagged String := { n := t.n + 1 }
@[leanto] def leftOr (e : Either Nat String) (d : Nat) : Nat := match e with | .left a => a | .none => d
/-- Generic over the tag: its type parameter only reaches `Tagged`. -/
@[leanto] def retag (t : Tagged α) : Tagged β := { n := t.n }
end Fixtures.UnusedParam
