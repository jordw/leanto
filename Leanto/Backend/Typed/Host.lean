import Leanto.Backend.Typed.File
import Leanto.Backend.Host
/-!
# End-to-end host theorem for typed backends

`holds` and `text_ok`: what a call of a function in a generated file gives, where the host's
functions are what the theorem takes them for (`Host.lean`), eliminating `ToJS` from the statement.
-/
namespace Leanto.Backend.Typed
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Tree

/-- How a typed backend holds values, where names are as `W` says. -/
def holds {V P : Type} [Held V P] (isData : V → Bool) (W : Tree.W) : Holds V :=
  ⟨Same W, SameL W, isData⟩

/-- A call in a file of the core program's functions, with host functions as `HostFns` says:
    `core_to`, where nothing is left of the proved tree. -/
theorem text_ok {V P β : Type} [Held V P] {T : ModSpec V P β}
    {fn : Nat → Cx β → String → JFn → List Ty → Ty → Option T.Fn}
    {agrees : T.Fn → T.Fn → Bool} {isData : V → Bool}
    [L : Verification.Lang] [J0 : JHost] [Oracle]
    (hOK : ∀ [JHost], @LangOK L _)
    (hStep : ∀ [JHost], CallStep T fn agrees)
    {C : ToJS.Cfg} {Pr : Prog} {cx : Unit' → String → Cx β} {files} {W : Tree.W} {M : T.Mod}
    (hT : C.TypesOK) (hh : HostFns C.D (holds isData W) (T.modHost M))
    (hJ : (ToJS.toJS C Pr).isSome = true) (hW : Held.ok (V := V) (P := P) W = true)
    (hB : ∀ u f, Base T.state (W.names u.fns) (cx u f))
    (hM : W.fns ∈ files.map (·.fns))
    (hN : (T.builtins ++ (T.modFns M).map T.fnName).Nodup)
    (H : ∀ p ∈ Pr, fnWritten C (fnAgrees T.fnName fn agrees cx (T.modFns M)) files p = true)
    {f g ps b ts r vs v}
    (hf : Pr.lookup f = some (ps, b)) (hS : C.sig f = some (ts, r))
    (hg : W.fns.lookup f = some g) (hsig : W.sigs.lookup f = some (ts, r))
    (hv : Ev Pr (ps.zip vs) b v) :
    ∀ us, AreHeld C.D (holds isData W) ts vs us →
      ∃ u, IsHeld C.D (holds isData W) r v u ∧ Gives (T.modCall · M g us) u := by
  intro us ⟨ws, hr, hs⟩
  obtain ⟨JP, hJ⟩ := Option.isSome_iff_exists.1 hJ
  obtain ⟨host, hosted, ok⟩ := hosts (S := holds isData W) (fun a b _ => Same.unique hW a b) hh
  letI J1 : JHost := ⟨J0.ty, host⟩
  obtain ⟨w, u, a, b, d⟩ := core_to (T := T) (@hOK J1) (@hStep J1) hT ok hJ
    (file_of hB hJ hN H) hosted hM hf hS (RepL.types (J := J0) (J' := J1) rfl hr) hg hsig hs hv
  exact ⟨u, ⟨w, Rep.types (J := J1) (J' := J0) rfl a, b⟩, d⟩

end Leanto.Backend.Typed
