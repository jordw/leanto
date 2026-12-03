import Fixtures.Regress

/-! A module under a module that has its own file (`Fixtures.Regress`), using
the parent's functions and types. Rust declared the parent as `foo_`
(`#[path = "foo.rs"]`) but referred to it as `crate::…::foo`, so this did
not compile (code review, 2026-11-29). -/

namespace Fixtures.Regress.Child

@[leanto] def viaParent (n : Nat) : String :=
  Fixtures.Regress.labelOf (.item "p" (Fixtures.Regress.fooBoth n))

#guard viaParent 3 = "p406"

end Fixtures.Regress.Child
