import Leanto.Backend.Go.GoFnProof
import Leanto.Backend.File
/-!
# A file, function by function

`fnAgrees` compares a function of a file with the tree that the proofs are about; the kernel works it out. `core_to_go` is what
then holds of the file: a call of a function in it gives what the core program gives.
-/
namespace Leanto.Backend.Go.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Tree
open Check.Read Model
attribute [local instance] goLang

def world (s : Spelling) (types : Table Data) (fns : Table String) (sigs : Table (List Ty × Ty)) : W := ⟨types, named s.fields, named s.variants, fns, sigs⟩
/-- What is known in the function `f` of the file `u`. (`s.vars`: names without the number at their end.) -/
def unit (s : Spelling) (types : Table Data) (sigs : Table (List Ty × Ty)) (u : Unit') (f : String) : Cx :=
  let vars := (u.vars.lookup f).getD []
  { types, sigs, fns := u.fns, field := named s.fields, variant := named s.variants, vars
    free := fun l x => freeFrom l (spell s.vars x) (l.length + 1) 1
    taken := vars.map (·.2.1) ++ u.used ++ (world s types u.fns sigs).reserved }
/-- No two variables have one name, and none has a name that means something else. -/
def varsOk (no : Table Unit) : List (String × String × Ty) → Bool
  | [] => true
  | (_, y, _) :: vs => !no.has y && !Names.has (vs.map (·.2.1)) y && varsOk no vs
theorem varsOk_iff {no} : ∀ {vs}, varsOk no vs = true → (vs.map (·.2.1)).Nodup ∧ ∀ y ∈ vs.map (·.2.1), no.has y = false
  | [], _ => ⟨.nil, nofun⟩
  | (x, y, t) :: vs, h => by
    simp only [varsOk, Bool.and_eq_true, Bool.not_eq_true', Names.has_eq, List.contains_eq_mem, decide_eq_false_iff_not] at h
    obtain ⟨a, b⟩ := varsOk_iff h.2
    refine ⟨List.nodup_cons.2 ⟨h.1.2, a⟩, fun z hz => ?_⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · simpa using h.1.1
    · exact b z hz
/-- No variable has a name that means something else, in each of the files. -/
def noneOf (s : Spelling) (types : Table Data) (sigs : Table (List Ty × Ty)) (files : List Unit') : Bool :=
  files.all fun u => (world s types u.fns sigs).reserved.all u.no.has
theorem unit_base {s : Spelling} {types fns sigs} (h : (world s types fns sigs).ok = true) {u : Unit'} {f}
    (hn : (world s types u.fns sigs).reserved.all u.no.has = true) (hv : varsOk u.no (unit s types sigs u f).vars = true) : Base ((world s types fns sigs).names u.fns) (unit s types sigs u f) where
  w := rfl
  ok := h
  free := fun _ _ => freeFrom_ok _ _ _ _
  reserved := fun _ h => List.mem_append_right _ h
  apart := (varsOk_iff hv).1
  names := fun y hy => ⟨List.mem_append_left _ (List.mem_append_left _ hy), fun h => by have := List.all_eq_true.1 hn y h; rw [(varsOk_iff hv).2 y hy] at this; cases this⟩
  unset := rfl
  facts := rfl
  nots := rfl
theorem unit_bases {s : Spelling} {types fns sigs} (h : (world s types fns sigs).ok = true) {files} (hn : noneOf s types sigs files = true) (u : Unit') (hu : u ∈ files) (f : String) :
    varsOk u.no (unit s types sigs u f).vars = true → Base ((world s types fns sigs).names u.fns) (unit s types sigs u f) := unit_base h (List.all_eq_true.1 hn u hu)
theorem unit_sigs {s : Spelling} {types fns sigs} (u : Unit') (f : String) : (unit s types sigs u f).sigs = (world s types fns sigs).sigs := rfl

/-- `find?`, by the names' numbers (Leanto/Core/Names.lean). -/
def findN (M : List Fun) (n : String) : Option Fun := M.find? fun g => Names.same g.name n
theorem findN_eq (M n) : findN M n = M.find? (·.name == n) := by unfold findN; congr 1; funext g; rw [Names.same_eq]
/-- What is asked of a function of the proved program that a file has: it agrees with the tree that `fn` writes. -/
def fnAgrees (cx : Unit' → String → Cx) (M : List Fun) : Agrees := fun u f fn' g =>
  let c := cx u f
  match c.sigs.lookup f with
  | none => false
  | some (ts, t) => match fn 1000 c g fn' ts t, entry Fun.name M (u.own.lookup g) g with
    | some tr, some gf => decide fn'.params.Nodup && varsOk u.no c.vars && decide (gf.params.map (·.1) = tr.params.map (·.1)) && agreesS tr.body gf.body
    | _, _ => false

theorem file_of {C : ToJS.Cfg} {P : Prog} {JP : JProg} {cx : Unit' → String → Cx} {files} {W : Tree.W} {M : Module}
    (hB : ∀ u ∈ files, ∀ f, varsOk u.no (cx u f).vars = true → Base (W.names u.fns) (cx u f)) (hC : ∀ u f, (cx u f).sigs = W.sigs) (hJ : ToJS.toJS C P = some JP)
    (hS : (builtins ++ M.fns.map Fun.name).Nodup) (H : ∀ p ∈ P, fnWritten C (fnAgrees cx M.fns) files p = true) : File W (files.map (·.fns)) JP M := by
  refine ⟨absent hS, fun fs hfs f fn' g ts t hf hg hsig => ?_⟩
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hfs
  obtain ⟨u', hu', _, h⟩ := written_at hJ H hu hf hg
  simp only [fnAgrees, hC, hsig] at h
  split at h
  · rename_i tr gf h1 h2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨a, b⟩, d⟩, e⟩ := h
    exact ⟨a, _, List.mem_map_of_mem hu', _, hB u' hu' f b, 1000, tr, gf, h1, entry_eq (List.nodup_append.1 hS).2.1 h2, d, e⟩
  · cases h

/-- From Lean to Go: what `f` gives in the core language, a call of it in the file gives. -/
theorem core_to_go [JHost] [Oracle] {C : ToJS.Cfg} {P : Prog} {JP : JProg} {Fs} {W : Tree.W} {M : Module} (hT : C.TypesOK) (hh : ToJS.HostOK C.D) (hJ : ToJS.toJS C P = some JP)
    (hF : File W Fs JP M) (hH : HostOk W M) (hW : W.fns ∈ Fs) {f g ps b ts r ts' r' xs ws vs v} (hf : P.lookup f = some (ps, b)) (hS : C.sig f = some (ts, r)) (hr : RepL C.D ts xs ws)
    (hg : W.fns.lookup f = some g) (hsig : W.sigs.lookup f = some (ts', r')) (s : SameL W ts' ws vs) (hv : Ev P (ps.zip xs) b v) :
    ∃ w u, Rep C.D r v w ∧ Same W r' w u ∧ Gives (Model.call · M g vs) u := by
  obtain ⟨fn', w, a, b, d, e⟩ := @Leanto.Verification.ToJS.toJS_ok goLang _ goOK _ _ _ _ hT hh hJ _ _ _ _ _ _ _ _ hf hS hr hv
  obtain ⟨n, hd⟩ := Deep.call a (runs_deep b d)
  obtain ⟨u, h1, h2⟩ := call_ok hF hH hW hg hsig s (hd n (Nat.le_refl _))
  exact ⟨w, u, e, h2, h1⟩
end Leanto.Backend.Go.Tree
