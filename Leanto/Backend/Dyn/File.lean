import Leanto.Backend.Dyn.FnProof
import Leanto.Backend.Dyn.Values
import Leanto.Backend.Host
/-!
# Files of Python, Ruby and Java, function by function

`fnAgrees` compares a function of a file with the tree that the proofs are about; the kernel works it out. `file_of` is what then
holds of the files, and `core_to` what it says: a call of a function in one gives what the core program gives.
-/
namespace Leanto.Backend.Dyn.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Check.Read hiding Lang
open Leanto.Backend.Go (Data)
open Leanto.Backend.Tree Leanto.Backend.Dyn

/-- `words`: the names of the constructors that hold nothing. -/
def world (s : Spelling) (words : Table String) (types : Table Data) (fns : Table String) (sigs : Table (List Ty × Ty)) : W :=
  ⟨types, Backend.Tree.named s.fields, Backend.Tree.named s.variants, Backend.Tree.named words, fns, sigs⟩
/-- What is known in the function `f` of the file `u`. -/
def unit (s : Spelling) (words : Table String) (types : Table Data) (sigs : Table (List Ty × Ty)) (u : Unit') (f : String) : Cx :=
  { types, sigs, fns := u.fns, field := Backend.Tree.named s.fields, variant := Backend.Tree.named s.variants, word := Backend.Tree.named words, vars := (u.vars.lookup f).getD [], free := fun _ x => x }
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
/-- What `taken` has, no variable may be called, in each of the files. -/
def noneOf (taken : List String) (files : List Unit') : Bool := files.all fun u => taken.all u.no.has
theorem unit_base [Hold] {s : Spelling} {words types fns sigs} {taken : List String} (h : (world s words types fns sigs).okTypes = true) {u : Unit'} {f}
    (hn : taken.all u.no.has = true) (hv : varsOk u.no (unit s words types sigs u f).vars = true) : Base ((world s words types fns sigs).names u.fns) (· ∈ taken) (unit s words types sigs u f) where
  w := rfl
  ok := h
  fit := by
    obtain ⟨h1, h2⟩ := varsOk_iff hv
    refine ⟨fun x x' y t t' a b => ?_, fun x y t a hy => ?_⟩
    · exact congrArg (·.1) (nodup_inj h1 (lookup_mem a) (lookup_mem b) rfl)
    · have := h2 y (List.mem_map_of_mem (f := (·.2.1)) (lookup_mem a)); rw [List.all_eq_true.1 hn y hy] at this; cases this
  unset := rfl
  facts := rfl
  nots := rfl
theorem unit_bases [Hold] {s : Spelling} {words types fns sigs} {taken : List String} (h : (world s words types fns sigs).okTypes = true) {files} (hn : noneOf taken files = true) (u : Unit') (hu : u ∈ files) (f : String) :
    varsOk u.no (unit s words types sigs u f).vars = true → Base ((world s words types fns sigs).names u.fns) (· ∈ taken) (unit s words types sigs u f) := unit_base h (List.all_eq_true.1 hn u hu)
theorem unit_sigs {s : Spelling} {words types fns sigs} (u : Unit') (f : String) : (unit s words types sigs u f).sigs = (world s words types fns sigs).sigs := rfl

/-- `find?`, by the names' numbers (Leanto/Core/Names.lean). -/
def findN (M : List Fun) (n : String) : Option Fun := M.find? fun g => Names.same g.name n
theorem findN_eq (M n) : findN M n = M.find? (·.name == n) := by unfold findN; congr 1; funext g; rw [Names.same_eq]
/-- The parameters of a function, with their types. -/
def paramsOf (g : Fun) (ts : List Ty) : List (X × Ty) := (g.params.map fun p => X.id p.1).zip ts
/-- What is asked of a function of the proved program that a file has: after checks of its arguments it is the tree that `fn` writes. -/
def fnAgrees (wr : Wr) (how : How) (bad : X → Ty → S → Bool) (cx : Unit' → String → Cx) (M : List Fun) : Agrees := fun u f fn' g =>
  let c := cx u f
  match c.sigs.lookup f with
  | none => false
  | some (ts, t) => match fn wr how 1000 c g fn' ts t, entry Fun.name M (u.own.lookup g) g with
    | some tr, some gf =>
      let k := gf.body.length - tr.body.length
      decide fn'.params.Nodup && varsOk u.no c.vars && decide (gf.params.map (·.1) = tr.params.map (·.1)) && decide (gf.params.map (·.1)).Nodup &&
        (gf.body.take k).all (isCheck bad (paramsOf gf ts)) && oneSs (bareS (gf.body.drop k)) tr.body
    | _, _ => false

variable [Verification.Lang] [Dy] [Hold]
/-- A check of one type lets the values that have it pass. -/
def BadOk (W : Dyn.W) (M : Module) (bad : X → Ty → S → Bool) (Ok : Dyn.Env → Prop) : Prop :=
  ∀ {e t s σ w v}, bad e t s = true → Ok σ → Evals M σ e v → Same W t w v → Gives (stmt · M σ s) (.next σ)
omit [Verification.Lang] [Dy] in
theorem at_same {W : Dyn.W} : ∀ {ps : List String} {ts ws vs}, SameL W ts ws vs → ∀ {e t}, (e, t) ∈ (ps.map X.id).zip ts → ∃ p v w, e = .id p ∧ (p, v) ∈ ps.zip vs ∧ Same W t w v
  | [], _, _, _, _, _, _, h => by simp at h
  | p :: ps, _, _, _, .nil, _, _, h => by simp at h
  | p :: ps, _, _, _, .cons h1 h2, e, t, h => by
    simp only [List.map_cons, List.zip_cons_cons] at h ⊢
    rcases List.mem_cons.1 h with e | h'
    · cases e; exact ⟨p, _, _, rfl, .head _, h1⟩
    · obtain ⟨p, v, w, a, b, c⟩ := at_same h2 h'; exact ⟨p, v, w, a, .tail _ b, c⟩
omit [Verification.Lang] in
theorem passes {W : Dyn.W} {M : Module} {bad} {Ok : Dyn.Env → Prop} (hb : BadOk W M bad Ok) {g : Fun} {ts} {cs : List S} (hn : (g.params.map (·.1)).Nodup)
    (ho : ∀ vs, Ok ((g.params.map (·.1)).zip vs)) (h : cs.all (isCheck bad (paramsOf g ts)) = true) : Passes W M (g.params.map (·.1)) ts cs := fun {ws vs} hv =>
  checks_pass (fun e t q hm hq => by
    obtain ⟨p, v, w, rfl, h1, h2⟩ := at_same (ps := g.params.map (·.1)) hv (by rw [List.map_map]; exact hm)
    exact hb hq (ho vs) (ev_var (at_zip hn h1) (same_held h2)) h2) h

variable [JHost]
omit [JHost] in
theorem file_of {wr : Wr} {how : How} {bad} {C : ToJS.Cfg} {P : Prog} {JP : JProg} {cx : Unit' → String → Cx} {files} {W : Dyn.W} {M : Module} {taken : List String} {Ok : Dyn.Env → Prop}
    (hB : ∀ u ∈ files, ∀ f, varsOk u.no (cx u f).vars = true → Base (W.names u.fns) (· ∈ taken) (cx u f)) (hC : ∀ u f, (cx u f).sigs = W.sigs) (hJ : ToJS.toJS C P = some JP)
    (hS : (M.fns.map Fun.name).Nodup) (hT : ∀ f ∈ M.fns, f.name ∈ taken) (hb : BadOk W M bad Ok) (hO : ∀ σ, Clear (· ∈ taken) σ → Ok σ)
    (H : ∀ p ∈ P, fnWritten C (fnAgrees wr how bad cx M.fns) files p = true) : File wr how W (· ∈ taken) (files.map (·.fns)) JP M := by
  refine ⟨fun fs hfs f fn' g ts t hf hg hsig => ?_⟩
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hfs
  obtain ⟨u', hu', _, h⟩ := written_at hJ H hu hf hg
  simp only [fnAgrees, hC, hsig] at h
  split at h
  · rename_i tr gf h1 h2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨a, b⟩, d⟩, e⟩, e1⟩, e2⟩ := h
    have hfind := entry_eq hS h2
    have hname : gf.name = g := by simpa using List.find?_some hfind
    have base := hB u' hu' f b
    refine ⟨hname ▸ hT _ (List.mem_of_find?_eq_some hfind), a, _, List.mem_map_of_mem hu', _, base, 1000, tr, gf, _, _, h1, hfind, d, (List.take_append_drop _ _).symm, oneSs_eq e2,
      passes hb e (fun vs => hO _ fun y hy => ?_) e1⟩
    -- no parameter has the name of a function or a class
    refine look_none fun hm => ?_
    obtain ⟨⟨_, v⟩, hm', rfl⟩ := List.mem_map.1 hm
    have hm := (List.of_mem_zip hm').1
    rw [d] at hm
    unfold fn at h1
    obtain ⟨ps, h3, h1⟩ := Option.bind_eq_some_iff.1 h1
    obtain ⟨_, _, h1⟩ := Option.bind_eq_some_iff.1 h1
    cases h1
    simp only [List.map_map, Function.comp_def, List.map_id'] at hm
    obtain ⟨x, _, t', hx⟩ := (Flow.names_ok h3).2 _ hm
    exact base.fit.clear _ _ _ hx hy
  · cases h

/-- From Lean to the language: what `f` gives in the core language, a call of it in the file gives. -/
theorem core_to [LangOK] [Oracle] {wr : Wr} {how : How} {R : String → Prop} {C : ToJS.Cfg} {P : Prog} {JP : JProg} {Fs} {W : Dyn.W} {M : Module} (hT : C.TypesOK) (hh : ToJS.HostOK C.D) (hJ : ToJS.toJS C P = some JP)
    (hF : File wr how W R Fs JP M) (L : ∀ fs K, CallOk (W.names fs) R K M → Laws wr (W.names fs) R K M)
    (hH : ∀ fs K, CallOk (W.names fs) R K M → HowOk how (W.names fs) R K M) (hW : W.fns ∈ Fs) {f g ps b ts r ts' r' xs ws vs v} (hf : P.lookup f = some (ps, b)) (hS : C.sig f = some (ts, r)) (hr : RepL C.D ts xs ws)
    (hg : W.fns.lookup f = some g) (hsig : W.sigs.lookup f = some (ts', r')) (s : SameL W ts' ws vs) (hv : Ev P (ps.zip xs) b v) :
    ∃ w u, Rep C.D r v w ∧ Same W r' w u ∧ Gives (Dyn.call · M g vs) u := by
  obtain ⟨fn', w, a, b, d, e⟩ := ToJS.toJS_ok hT hh hJ hf hS hr hv
  obtain ⟨n, hd⟩ := Deep.call a (runs_deep b d)
  obtain ⟨_, _, u, h1, h2⟩ := calls_ok hF L hH n _ hW f ws w g ts' r' vs (hd n (Nat.le_refl _)) hg hsig s
  exact ⟨w, u, e, h2, h1⟩
end Leanto.Backend.Dyn.Tree
