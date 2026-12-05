import Leanto
/-! A module that also has a submodule (`Fixtures.PyOnly.Pkg.Child`): its Python
file is `pkg/__init__.py` (audit/py F3). -/
namespace Fixtures.PyOnly.Pkg

@[leanto] structure Item where
  n : Nat

@[leanto] def labelOf (i : Item) : String := s!"pkg{i.n}"

end Fixtures.PyOnly.Pkg
