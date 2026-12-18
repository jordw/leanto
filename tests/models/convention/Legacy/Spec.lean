import Legacy.Api
/-! Legacy's specs: tested only (see the reason in leanto.toml). -/
namespace App.Legacy.Spec

/-- The legacy score never shrinks its input (checked by host tests). -/
@[leanto_unproved]
def legacyScore_ge : Prop :=
  ∀ n, n ≤ App.Legacy.legacyScore n

end App.Legacy.Spec
