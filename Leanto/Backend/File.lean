import Leanto.Backend.Known
import Leanto.Core.Names
import Leanto.Verification.ToJSProof
/-!
# Files, function by function

For every language whose file is compared with the trees that the proofs are about: what a file and those that it imports have,
the check that the kernel works out (`fnWritten`), and what it says of the program (`written_at`).
-/
namespace Leanto.Backend.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS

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
  fields : Table String
  variants : Table String
def spell (t : List (String × String)) (x : String) : String := (Names.look x t).getD x
def named (t : Table String) (x : String) : String := (t.lookup x).getD x
theorem lookup_of_look {α} {l : List (String × α)} {f a} (h : Names.look f l = some a) : l.lookup f = some a := by rwa [Names.look_eq] at h
theorem same_names {a b : String} (h : Names.same a b = true) : a = b := by rw [Names.same_eq] at h; exact eq_of_beq h

/-! ## The check -/

/-- A file: the functions that it has, and where each is among all of them; the names there of the program's, whether they are its own
or another file's; and the names that no variable was given. Where the check is told them, `vars`: each function's variables; and
`no`: the names that none may have. -/
structure Unit' where
  own : Table Nat
  fns : Table String
  used : List String
  vars : Table (List (String × String × Ty)) := .empty
  no : Table Unit := .empty
/-- `n` is the name of `f` in the file that has it. -/
def isAt (files : List Unit') (f n : String) : Bool :=
  files.any fun u => u.own.has n && match u.fns.lookup f with | some m => Names.same m n | none => false
/-- What is asked of a function of the proved program, in the file that has it by a name. -/
abbrev Agrees := Unit' → String → JFn → String → Bool
/-- A function of the core program translates, and in each file that names it, the file has it, or another does by the same name. -/
def fnWritten (C : ToJS.Cfg) (A : Agrees) (files : List Unit') (p : String × List String × E) : Bool :=
  match ToJS.fnJS C 200 p.1 p.2.1 p.2.2 with
  | none => false
  | some fn' => files.all fun u => match u.fns.lookup p.1 with
    | none => true
    | some g => if u.own.has g then A u p.1 fn' g else isAt files p.1 g

theorem fnsJS_lookup [Lang] {C} : ∀ {Q : Prog} {JP : JProg} {f fn}, ToJS.fnsJS C 200 Q = some JP → JP.lookup f = some fn →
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
/-- A function of the proved program that a file names is as asked, in the file that has it. -/
theorem written_at [Lang] {C : ToJS.Cfg} {P : Prog} {JP : JProg} {A : Agrees} {files} (hJ : ToJS.toJS C P = some JP) (H : ∀ p ∈ P, fnWritten C A files p = true) {u f fn' g}
    (hu : u ∈ files) (hf : JP.lookup f = some fn') (hg : u.fns.lookup f = some g) : ∃ u' ∈ files, u'.fns.lookup f = some g ∧ A u' f fn' g = true := by
  unfold ToJS.toJS at hJ; split at hJ
  case isFalse => cases hJ
  obtain ⟨ps, e, hm, he⟩ := fnsJS_lookup hJ hf
  have h := H _ hm
  simp only [fnWritten, he, List.all_eq_true] at h
  have main : ∀ u ∈ files, u.fns.lookup f = some g → u.own.has g = true → A u f fn' g = true := fun u hu hg ho => by
    simpa only [hg, ho, ite_true] using h u hu
  cases ho : u.own.has g with
  | true => exact ⟨u, hu, hg, main u hu hg ho⟩
  | false =>
    have h := h u hu
    simp only [hg, ho, Bool.false_eq_true, ite_false, isAt, List.any_eq_true, Bool.and_eq_true] at h
    obtain ⟨u', hu', h1, h2⟩ := h
    split at h2
    · rename_i m hm; have := same_names h2; subst this; exact ⟨u', hu', hm, main u' hu' hm h1⟩
    · cases h2

/-- `fnWritten` of the first `k`. -/
def writtenUpTo (C : ToJS.Cfg) (A : Agrees) (files : List Unit') : Nat → Prog → Bool
  | 0, _ => true
  | _, [] => true
  | k + 1, p :: l => fnWritten C A files p && writtenUpTo C A files k l
theorem written_upTo {C A files} : ∀ {k : Nat} {l : Prog}, writtenUpTo C A files k l = true → (∀ p ∈ l.drop k, fnWritten C A files p = true) → ∀ p ∈ l, fnWritten C A files p = true
  | 0, _, _, h => h
  | _ + 1, [], _, _ => nofun
  | k + 1, p :: l, hk, h => by
    simp only [writtenUpTo, Bool.and_eq_true] at hk
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact hk.1
    · exact written_upTo hk.2 h q hq
theorem written_nil {C A files} : ∀ p ∈ ([] : Prog), fnWritten C A files p = true := nofun
/-- So the whole program translates. -/
theorem written_isSome {C : ToJS.Cfg} {A files} {P : Prog} (hD : C.D.all (fun (_, d) => ToJS.okShape C.D d) = true) (H : ∀ p ∈ P, fnWritten C A files p = true) : (ToJS.toJS C P).isSome = true := by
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

theorem runs_deep [Lang] [JHost] {JP : JProg} {fn ws w} (hl : fn.params.length = ws.length) (h : ToJS.Runs JP fn ws w) : Deep fun d => DRuns (Depth JP d) fn ws w := by
  unfold ToJS.Runs at h; split at h
  · rename_i e; exact h.deep.map fun _ h => ⟨hl, by rw [ite_eq_left e]; exact h⟩
  · rename_i e; exact h.deep.map fun _ h => ⟨hl, by rw [ite_eq_right e]; exact h⟩

end Leanto.Backend.Tree
