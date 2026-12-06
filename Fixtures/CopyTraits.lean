import Leanto

/-!
# A generic type at an `Option` keeps its own `==`

`Slot (Option Nat)` is a copy of `Slot` in every language
(`Slot._boxed.OptionT`, docs/design.md §3.3). `Slot`'s `==` is
hand-written, so Rust's `Slot` has no `PartialEq` (it would need `α`'s
instance); its copy must not have a structural one either, which would
disagree with Lean's `==` (audit/rs R14; tests/rs/tests/copy_traits.rs
replays tests/vectors/copytraits.json).
-/

namespace Fixtures.CopyTraits

/-- A slot, equal to another when both are filled or both empty. -/
@[leanto] structure Slot (α : Type) where
  val : Option α

instance : BEq (Slot α) := ⟨fun a b => a.val.isSome == b.val.isSome⟩

@[leanto] def slots : List (Slot (Option Nat)) :=
  [⟨none⟩, ⟨some none⟩, ⟨some (some 1)⟩, ⟨some (some 2)⟩]

@[leanto] def slotEq (a b : Slot (Option Nat)) : Bool := a == b

end Fixtures.CopyTraits
