import Probe.Pkg
import Probe.Pkg.Sub
/-! Uses `Probe.Pkg`'s `Item` and `helper`, and defines its own `Item` and
`helper`: the Python printer must import Pkg's under a module alias. -/
namespace Probe.User

@[leanto] structure Item where
  label : String

@[leanto] def helper (i : Item) : String := i.label ++ "!"

/-- Takes Pkg's `Item` (built by host code from `probe.pkg`). -/
@[leanto] def useBoth (p : Probe.Pkg.Item) (u : Item) : String :=
  s!"{Probe.Pkg.helper p} {helper u}"

@[leanto] def matchPkg (p : Probe.Pkg.Item) : Nat :=
  match p with
  | ⟨n⟩ => Probe.Pkg.helper ⟨n + 1⟩

@[leanto] def mkPkgItem (n : Nat) : Probe.Pkg.Item := Probe.Pkg.mkItem n

@[leanto] def report : String :=
  s!"useBoth = {useBoth (Probe.Pkg.mkItem 5) ⟨"u"⟩}\n" ++
  s!"eq = {Probe.Pkg.mkItem 5 == mkPkgItem 5}\n"

#eval IO.print report

end Probe.User
