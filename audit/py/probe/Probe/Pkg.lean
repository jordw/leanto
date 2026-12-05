import Leanto
/-! A module that also has a submodule (Probe.Pkg.Sub): its Python file is
`pkg/__init__.py`. -/
namespace Probe.Pkg

@[leanto] structure Item where
  n : Nat
  deriving BEq

@[leanto] def mkItem (n : Nat) : Item := ⟨n⟩
@[leanto] def helper (i : Item) : Nat := i.n * 2

end Probe.Pkg
