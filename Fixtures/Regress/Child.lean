import Fixtures.Regress

/-! A module under a module that has its own file (`Fixtures.Regress`), using
the parent's functions and types. Rust declared the parent as `foo_`
(`#[path = "foo.rs"]`) but referred to it as `crate::…::foo`, so this did
not compile (code review, 2026-11-29). -/

namespace Fixtures.Regress.Child

@[leanto] def viaParent (n : Nat) : String :=
  Fixtures.Regress.labelOf (.item "p" (Fixtures.Regress.fooBoth n))

#guard viaParent 3 = "p406"

/-- Named like the parent's `labelOf`, which `bothLabels` also uses: Python
imports the parent package under an alias, and imported its `__init__`
instead (`from .. import __init__ as fixtures_regress`: audit/py F3). -/
@[leanto] def labelOf (n : Nat) : String := s!"child{n}"

@[leanto] def bothLabels (n : Nat) : String :=
  labelOf n ++ "/" ++ Fixtures.Regress.labelOf (.item "p" n)

#guard bothLabels 3 = "child3/p3"

end Fixtures.Regress.Child
