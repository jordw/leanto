import Leanto.Backend.Rust.RustFnProof
import Leanto.Backend.File
/-!
# A file, function by function

`fnAgrees` compares a function of a file with the tree that the proofs are about; the kernel works it out. `core_to_rs` is
what then holds of the file: a call of a function in it gives what the core program gives.
-/
namespace Leanto.Backend.Rust.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data)
open Leanto.Backend.Tree
open Model
attribute [local instance] rustLang

abbrev world (s : Spelling) (types : Table Data) (fns : Table String) (sigs : Table (List Ty × Ty)) : W :=
  Typed.world s types fns sigs
/-- What is known in the file `u`. -/
def unit (s : Spelling) (types : Table Data) (sigs : Table (List Ty × Ty)) (u : Unit') : Cx :=
  { types, sigs, fns := u.fns, field := named s.fields, variant := named s.variants, free := fun l x => freeFrom l (spell s.vars x) (l.length + 1) 1
    taken := u.used ++ (world s types u.fns sigs).reserved }
theorem unit_bases {s : Spelling} {types fns sigs} (h : (world s types fns sigs).ok = true) (u : Unit') : Base ((world s types fns sigs).names u.fns) (unit s types sigs u) where
  w := rfl
  ok := h
  free := fun _ _ => freeFrom_ok _ _ _ _
  reserved := fun _ h => List.mem_append_right _ h
  vars := rfl
  plain := ⟨rfl, rfl, rfl⟩

/-- `find?`, by the names' numbers (Leanto/Core/Names.lean). -/
abbrev findN (M : List Code.Fn) (n : String) : Option Code.Fn := Typed.findN Code.Fn.name M n
theorem findN_eq (M n) : findN M n = M.find? (·.name == n) := Typed.findN_eq Code.Fn.name M n
/-- What is asked of a function of the proved program that a file has: it agrees with the tree that `fn` writes. -/
def fnAgrees (cx : Unit' → Cx) (M : List Code.Fn) : Agrees :=
  Typed.fnAgrees Code.Fn.name fn agreesFn (fun u _ => cx u) M

theorem file_of {C : ToJS.Cfg} {P : Prog} {JP : JProg} {cx : Unit' → Cx} {files} {W : Tree.W} {M : Module} (hB : ∀ u, Base (W.names u.fns) (cx u)) (hJ : ToJS.toJS C P = some JP)
    (hS : (["Some"] ++ M.fns.map Code.Fn.name).Nodup) (H : ∀ p ∈ P, fnWritten C (fnAgrees cx M.fns) files p = true) : File W (files.map (·.fns)) JP M :=
  Typed.file_of (cx := fun u _ => cx u) (fun u _ => hB u) hJ hS H

/-- From Lean to Rust: what `f` gives in the core language, a call of it in the file gives. -/
theorem core_to_rs [JHost] [Oracle] {C : ToJS.Cfg} {P : Prog} {JP : JProg} {Fs} {W : Tree.W} {M : Module} (hT : C.TypesOK) (hh : ToJS.HostOK C.D) (hJ : ToJS.toJS C P = some JP)
    (hF : File W Fs JP M) (hH : HostOk W M) (hW : W.fns ∈ Fs) {f g ps b ts r ts' r' xs ws vs v} (hf : P.lookup f = some (ps, b)) (hS : C.sig f = some (ts, r)) (hr : RepL C.D ts xs ws)
    (hg : W.fns.lookup f = some g) (hsig : W.sigs.lookup f = some (ts', r')) (s : SameL W ts' ws vs) (hv : Ev P (ps.zip xs) b v) :
    ∃ w u, Rep C.D r v w ∧ Same W r' w u ∧ Gives (Model.call · M g vs) u :=
  Typed.core_to rustOK callStep hT hh hJ hF hH hW hf hS hr hg hsig s hv
end Leanto.Backend.Rust.Tree
