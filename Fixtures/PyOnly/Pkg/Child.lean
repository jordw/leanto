import Fixtures.PyOnly.Pkg
/-! Defines its own `labelOf` and uses its parent's: Python imports the parent
package under an alias, and imported its `__init__` instead
(`from ... import __init__ as fixtures_py_only_pkg`: audit/py F3). TypeScript
had the same clash (an import and a local of one name; the import is now
aliased, `labelOf as Pkg_labelOf`). `Fixtures.Cases` replays `bothLabels` in
every language as `nest.both`. -/
namespace Fixtures.PyOnly.Pkg.Child

@[leanto] def labelOf (n : Nat) : String := s!"child{n}"

@[leanto] def bothLabels (n : Nat) : String :=
  labelOf n ++ "/" ++ Fixtures.PyOnly.Pkg.labelOf ⟨n⟩

#guard bothLabels 3 = "child3/pkg3"

end Fixtures.PyOnly.Pkg.Child
