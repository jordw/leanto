import Leanto.Backend.Dyn.OpProof
/-!
# What a file's names mean, for Python, Ruby and Java

A function or a value that the language or its runtime has is called by a name that is no variable, nor a function or class of the files (`Builtin`).
And the case that a value takes, where each label asks for the string that it is for.
-/
namespace Leanto.Backend.Dyn.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Check.Read hiding Lang
open Leanto.Backend.Tree Leanto.Backend.Dyn

/-- What is asked of the files' names: `R`, those that aren't variables. -/
structure Builtin (builtins : List String) (W : W) (R : String → Prop) (M : Module) : Prop where
  types : W.okTypes = true
  builtin : ∀ f, f ∈ builtins → R f ∧ M.fns.find? (·.name == f) = none
  noClass : ∀ f, f ∈ builtins → M.cls f = none
/-- No variable has the name of what the language and its runtime have. -/
def FreeOf (builtins : List String) (σ : Dyn.Env) : Prop := ∀ f ∈ builtins, σ.lookup f = none

variable [Dy] {builtins : List String} {W : Dyn.W} {R : String → Prop} {M : Module} {σ : Dyn.Env} {f : String} {xs : List X} {vs : List Val} {v u : Val}
omit [Dy] in
theorem FreeOf.add (h : FreeOf builtins σ) {y} (hy : y ∉ builtins) : FreeOf builtins ((y, u) :: σ) := fun f hf => by
  rw [look_cons_ne (by rintro rfl; exact hy hf)]; exact h f hf
omit [Dy] in
theorem Builtin.free (hE : Builtin builtins W R M) (hc : Clear R σ) : FreeOf builtins σ := fun f hf => hc _ (hE.builtin f hf).1
theorem Builtin.call (hE : Builtin builtins W R M) (hc : FreeOf builtins σ) (hf : f ∈ builtins) (h : EvalsL M σ xs vs) (hv : Dy.fn (isOf M) f vs = some v) : Evals M σ (.call (.id f) xs) v :=
  ev_fn (withFn_none h) h (hc f hf) (hE.builtin f hf).2 (hE.noClass f hf) hv
theorem Builtin.word (hE : Builtin builtins W R M) (hc : Clear R σ) (hf : f ∈ builtins) (hv : Dy.global f = some v) : Evals M σ (.id f) v :=
  ev_name (hE.free hc f hf) hv

omit [Dy] in
theorem gives_one_value {α} {f : Nat → Option α} {a b : α} (h : Gives f a) (h' : Gives f b) : a = b := by
  obtain ⟨n, h⟩ := h; obtain ⟨m, h'⟩ := h'
  have h := h (max n m) (by omega); rw [h' (max n m) (by omega)] at h; exact (Option.some.inj h).symm
theorem case_ok {v s} {label : String → Option X} (hl : ∀ n y, label n = some y → isCase M v y = decide (s = n)) {d : List S} : ∀ {as : List Arm} {cs : List (List X × Option String × List S)},
    as.mapM (fun (ns, b) => do some (← ns.mapM label, (none : Option String), b)) = some cs → caseOf M v cs (some d) = some (none, chosen s d as)
  | [], _, h => by cases h; rfl
  | (ns, b) :: as, _, h => by
    rw [List.mapM_cons] at h
    obtain ⟨_, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨cs, h2, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    obtain ⟨ys, h3, e⟩ := Option.bind_eq_some_iff.1 h1
    cases e
    have : ∀ {ns : List String} {ys}, ns.mapM label = some ys → ys.any (isCase M v) = ns.contains s := by
      intro ns
      induction ns with
      | nil => intro _ h; cases h; rfl
      | cons n ns ih =>
        intro _ h
        rw [List.mapM_cons] at h
        obtain ⟨y, h1, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨ys, h2, h⟩ := Option.bind_eq_some_iff.1 h
        cases h; rw [List.any_cons, hl _ _ h1, ih h2, List.contains_cons, Bool.beq_eq_decide_eq]
    rw [caseOf, this h3, chosen]; split
    · rfl
    · exact case_ok hl h2
end Leanto.Backend.Dyn.Tree
