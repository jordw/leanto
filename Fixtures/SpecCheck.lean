import Leanto.Specs

/-! `#leanto_check_specs` on specs and proofs of this module
(`Leanto.Specs.check`): a spec with two proofs, one of them a `sorry`, and a
universe-polymorphic spec proved only at one universe. -/

namespace Fixtures.SpecCheck

universe u

namespace Spec
def dup : Prop := 1 + 1 = 2
def poly : Prop := ∀ (α : Sort u) (a : α), a = a
def polyAll : Prop := ∀ (α : Sort u) (a : α), a = a
end Spec

theorem dup_ok : Spec.dup := rfl

/-- warning: declaration uses `sorry` -/
#guard_msgs in
theorem dup_bad : Spec.dup := sorry

/-- One instance of `Spec.poly`: not a proof of it. -/
theorem poly_zero : Spec.poly.{0} := fun _ _ => rfl

/-- At a universe parameter of its own: a proof. -/
theorem polyAll_ok.{v} : Spec.polyAll.{v} := fun _ _ => rfl

/--
error: Fixtures.SpecCheck.Spec.poly: no theorem has this spec as its type (or mark the spec @[leanto_unproved])
Fixtures.SpecCheck.dup_bad: depends on sorryAx
-/
#guard_msgs in
#leanto_check_specs Fixtures.SpecCheck Fixtures.SpecCheck
