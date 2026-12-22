import Leanto.Backend.Rust.RustFnProof
import Leanto.Verification.ToJSProof
/-!
# A file, function by function

`fnWritten` compares a function of a file with the tree that the proofs are about; the kernel works it out. `core_to_rs` is
what then holds of the file: a call of a function in it gives what the core program gives.
-/
namespace Leanto.Backend.Rust.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data)
open Model
attribute [local instance] rustLang

/-! ## Names -/

/-- The first of `x`, `x2`, `x3`, … that isn't in the list, of `n` that are tried; then one that is longer than all of it. -/
def freeFrom (l : List String) (x : String) : Nat → Nat → String
  | 0, _ => x ++ String.join l ++ "_"
  | n + 1, k => let y := if k = 1 then x else x ++ Nat.repr k; if Names.has l y then freeFrom l x n (k + 1) else y
theorem length_join : ∀ {l : List String} {y}, y ∈ l → y.length ≤ (String.join l).length
  | a :: l, y, h => by
    rw [String.join_cons, String.length_append]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := length_join h; omega
theorem freeFrom_ok (l x) : ∀ n k, freeFrom l x n k ∉ l
  | 0, _ => fun h => by
    have := length_join h
    simp only [freeFrom, String.length_append] at this
    have e : "_".length = 1 := rfl
    omega
  | n + 1, k => by
    simp only [freeFrom]; generalize (if k = 1 then x else x ++ Nat.repr k) = y; split
    · exact freeFrom_ok l x n _
    · rename_i h; rw [Names.has_eq] at h; simpa using h

/-- How names of the program are written: those that aren't as they are. -/
structure Spelling where
  vars : List (String × String)
  fields : List (String × String)
  variants : List (String × String)
def spell (t : List (String × String)) (x : String) : String := (Names.look x t).getD x
def Spelling.w (s : Spelling) (types : List (String × Data)) (fns : List (String × String)) (sigs : Sigs) : W := ⟨types, spell s.fields, spell s.variants, fns, sigs⟩
def Spelling.cx (s : Spelling) (types : List (String × Data)) (fns : List (String × String)) (sigs : Sigs) (kw : List String) : Cx :=
  { types, sigs, fns, field := spell s.fields, variant := spell s.variants, free := fun l x => freeFrom l (spell s.vars x) (l.length + 1) 1
    taken := kw ++ (s.w types fns sigs).reserved }
theorem Spelling.base {s : Spelling} {types fns sigs kw} (h : (s.w types fns sigs).ok = true) : Base (s.w types fns sigs) (s.cx types fns sigs kw) where
  w := rfl
  ok := h
  free := fun _ _ => freeFrom_ok _ _ _ _
  reserved := fun _ h => List.mem_append_right _ h
  vars := rfl
  plain := ⟨rfl, rfl, rfl⟩

/-! ## The check -/

/-- `find?`, by the names' numbers (Leanto/Core/Names.lean). -/
def findN (M : List Read.Fn) (n : String) : Option Read.Fn := M.find? fun g => Names.same g.name n
theorem findN_eq (M n) : findN M n = M.find? (·.name == n) := by unfold findN; congr 1; funext g; rw [Names.same_eq]
/-- What is asked of a function of the proved program that the file has: it agrees with the tree that `fn` writes. -/
def fnAgrees (c : Cx) (M : List Read.Fn) (f : String) (fn' : JFn) (g : String) : Bool :=
  match Names.look f c.sigs with
  | none => false
  | some (ts, t) => match fn 1000 c g fn' ts t, findN M g with
    | some tr, some gf => decide fn'.params.Nodup && decide (gf.params = tr.params) && gf.loop == tr.loop && agreesB tr.body gf.body
    | _, _ => false
/-- A function of the core program translates, and the file has it, or it is none that this is said of. -/
def fnWritten (C : ToJS.Cfg) (c : Cx) (M : List Read.Fn) (p : String × List String × E) : Bool :=
  match ToJS.fnJS C 200 p.1 p.2.1 p.2.2 with
  | none => false
  | some fn' => match Names.look p.1 c.fns with
    | none => true
    | some g => fnAgrees c M p.1 fn' g

theorem fnsJS_lookup {C} : ∀ {Q : Prog} {JP : JProg} {f fn}, ToJS.fnsJS C 200 Q = some JP → JP.lookup f = some fn →
    ∃ ps e, (f, ps, e) ∈ Q ∧ ToJS.fnJS C 200 f ps e = some fn
  | [], _, _, _, h, hl => by cases h; cases hl
  | (g, ps, e) :: Q, JP, f, fn, h, hl => by
    simp only [ToJS.fnsJS, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨g', hg, JP', hJ, h⟩ := h
    cases h
    simp only [List.lookup] at hl
    split at hl
    · rename_i he; cases hl; have := eq_of_beq he; subst this; exact ⟨ps, e, .head _, hg⟩
    · obtain ⟨ps', e', hm, h⟩ := fnsJS_lookup hJ hl; exact ⟨ps', e', .tail _ hm, h⟩
theorem file_of {C : ToJS.Cfg} {P : Prog} {JP : JProg} {c : Cx} {W : Tree.W} {M : Module} (hc : c.w = W) (hJ : ToJS.toJS C P = some JP)
    (hS : M.fns.find? (·.name == "Some") = none) (H : ∀ p ∈ P, fnWritten C c M.fns p = true) : File W c JP M := by
  subst hc
  refine ⟨hS, fun f fn' g ts t hf hg hsig => ?_⟩
  unfold ToJS.toJS at hJ; split at hJ
  case isFalse => cases hJ
  obtain ⟨ps, e, hm, he⟩ := fnsJS_lookup hJ hf
  have h := H _ hm
  simp only [fnWritten, he, Names.look_eq, findN_eq, show c.fns.lookup f = some g from hg, fnAgrees, show c.sigs.lookup f = some (ts, t) from hsig] at h
  split at h
  · rename_i tr gf h1 h2
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨a, b⟩, d⟩, e⟩ := h
    exact ⟨a, 1000, tr, gf, h1, h2, b, d, e⟩
  · cases h

/-- `fnWritten` of the first `k`. -/
def writtenUpTo (C : ToJS.Cfg) (c : Cx) (M : List Read.Fn) : Nat → Prog → Bool
  | 0, _ => true
  | _, [] => true
  | k + 1, p :: l => fnWritten C c M p && writtenUpTo C c M k l
theorem written_upTo {C c M} : ∀ {k : Nat} {l : Prog}, writtenUpTo C c M k l = true → (∀ p ∈ l.drop k, fnWritten C c M p = true) → ∀ p ∈ l, fnWritten C c M p = true
  | 0, _, _, h => h
  | _ + 1, [], _, _ => nofun
  | k + 1, p :: l, hk, h => by
    simp only [writtenUpTo, Bool.and_eq_true] at hk
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact hk.1
    · exact written_upTo hk.2 h q hq
theorem written_nil {C c M} : ∀ p ∈ ([] : Prog), fnWritten C c M p = true := nofun
/-- So the whole program translates. -/
theorem written_isSome {C : ToJS.Cfg} {c M} {P : Prog} (hD : C.D.all (fun (_, d) => ToJS.okShape C.D d) = true) (H : ∀ p ∈ P, fnWritten C c M p = true) : (ToJS.toJS C P).isSome = true := by
  refine ToJS.toJS_isSome_of hD ?_
  clear hD
  induction P with
  | nil => trivial
  | cons p l ih =>
    refine ⟨?_, ih fun q h => H q (.tail _ h)⟩
    have h := H p (.head _)
    unfold fnWritten at h
    split at h
    · cases h
    · rename_i e; simp [ToJS.fnOK, e]

theorem runs_deep [JHost] {JP : JProg} {fn ws w} (hl : fn.params.length = ws.length) (h : ToJS.Runs JP fn ws w) : Deep fun d => DRuns (Depth JP d) fn ws w := by
  unfold ToJS.Runs at h; split at h
  · rename_i e; exact h.deep.map fun _ h => ⟨hl, by rw [ite_eq_left e]; exact h⟩
  · rename_i e; exact h.deep.map fun _ h => ⟨hl, by rw [ite_eq_right e]; exact h⟩

/-- From Lean to Rust: what `f` gives in the core language, a call of it in the file gives. -/
theorem core_to_rs [JHost] [Oracle] {C : ToJS.Cfg} {P : Prog} {JP : JProg} {c : Cx} {W : Tree.W} {M : Module} (hT : C.TypesOK) (hh : ToJS.HostOK C.D) (hJ : ToJS.toJS C P = some JP)
    (hB : Base W c) (hF : File W c JP M) (hH : HostOk W M) {f g ps b ts r ts' r' xs ws vs v} (hf : P.lookup f = some (ps, b)) (hS : C.sig f = some (ts, r)) (hr : RepL C.D ts xs ws)
    (hg : W.fns.lookup f = some g) (hsig : W.sigs.lookup f = some (ts', r')) (s : SameL W ts' ws vs) (hv : Ev P (ps.zip xs) b v) :
    ∃ w u, Rep C.D r v w ∧ Same W r' w u ∧ Gives (Model.call · M g vs) u := by
  obtain ⟨fn', w, a, b, d, e⟩ := @Leanto.Verification.ToJS.toJS_ok rustLang _ rustOK _ _ _ _ hT hh hJ _ _ _ _ _ _ _ _ hf hS hr hv
  obtain ⟨n, hd⟩ := Deep.call a (runs_deep b d)
  obtain ⟨u, h1, h2⟩ := call_ok hB hF hH hg hsig s (hd n (Nat.le_refl _))
  exact ⟨w, u, e, h2, h1⟩
end Leanto.Backend.Rust.Tree
