import Leanto.Backend.Dyn.Classes
import Leanto.Backend.Dyn.Named
/-!
# A file of Python, Ruby or Java, and what it says of itself

`Known'`: what the kernel works out of a file besides that its functions agree with the trees. `Says`: what a language proves of files that are so.
From that the theorems of its files follow, of the functions (`Says.text_ok`) and of those that the host calls (`Says.wrapped_ok`).
-/
namespace Leanto.Backend.Dyn.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Check.Read hiding Lang
open Leanto.Backend.Go (Data)
open Leanto.Backend.Tree Leanto.Backend.Dyn

/-- What isn't a variable: what the language and its runtime have, and the files' functions and classes. -/
def taken (builtins : List String) (fns : List Fun) (cs : List Cls) : List String := builtins ++ (fns.map Fun.name ++ cs.map Cls.name)
/-- What the file says of itself: its names differ, its types are known, and its classes are those of the types. -/
structure Known' (builtins : List String) (classesOk : W → List Cls → Bool) (W : Dyn.W) (fns : List Fun) (cs : List Cls) : Prop where
  types : W.okTypes = true
  names : (taken builtins fns cs).Nodup
  classes : classesOk W cs = true

section
variable {builtins : List String} {W : Dyn.W} {M : Module}
/-- No function has the name of what the language has. -/
theorem no_fn (h : (taken builtins M.fns M.classes).Nodup) : ∀ f ∈ builtins, M.fns.find? (·.name == f) = none :=
  absent (by rw [taken, ← List.append_assoc] at h; exact (List.nodup_append.1 h).1)
/-- And no class, nor that of a function. -/
theorem no_cls (h : (taken builtins M.fns M.classes).Nodup) : ∀ f ∈ builtins ++ M.fns.map Fun.name, M.cls f = none :=
  absent (name := Cls.name) (by rw [taken, ← List.append_assoc] at h; exact h)
theorem Known'.builtin {classesOk} (h : Known' builtins classesOk W M.fns M.classes) : Builtin builtins W (· ∈ taken builtins M.fns M.classes) M :=
  ⟨h.types, fun f hf => ⟨List.mem_append_left _ hf, no_fn h.names f hf⟩, fun f hf => no_cls h.names f (List.mem_append_left _ hf)⟩
theorem class_names {t f fs} (hW : W.okTypes = true) (h : Class W t f fs) : (fs.map (W.field ·.1)).Nodup := by
  cases h with
  | struct hd _ hc => exact ((W.fine hW hd).names _ _ (by rw [hc]; exact .head _)).2.1
  | boxed hd _ hc => exact ((W.fine hW hd).names _ _ (by rw [hc]; exact .tail _ (.head _))).2.1
  | union hd _ hc => exact ((W.fine hW hd).names _ _ (lookup_mem hc)).2.1
end

variable [Verification.Lang] [Hold] [Dy]
/-- What a language proves: its files are so for the names of each of them; the checks of arguments (`bad`) let pass what is of the type; and in
such a file what the trees are made of means what it should. -/
structure Says (builtins : List String) (classesOk : W → List Cls → Bool) (bad : W → X → Ty → S → Bool) (wr : Wr) (how : How) : Prop where
  lang : ∀ [JHost], LangOK
  whole : Whole
  again : ∀ {W cs}, classesOk W cs = true → ∀ fs, classesOk (W.names fs) cs = true
  checks : ∀ {W} {M : Module}, Known' builtins classesOk W M.fns M.classes → BadOk W M (bad W) (FreeOf builtins)
  ready : ∀ [JHost] {W K} {M : Module}, Known' builtins classesOk W M.fns M.classes → CallOk W (· ∈ taken builtins M.fns M.classes) K M → HostOk W M →
    Laws wr W (· ∈ taken builtins M.fns M.classes) K M ∧ HowOk how W (· ∈ taken builtins M.fns M.classes) K M

variable {builtins : List String} {classesOk : W → List Cls → Bool} {bad : W → X → Ty → S → Bool} {wr : Wr} {how : How}
theorem Says.text_ok (S : Says builtins classesOk bad wr how) [J0 : JHost] [O : Oracle] {C : ToJS.Cfg} {P : Prog} {cx : Unit' → String → Cx} {files} {W : Dyn.W} {fns : List Fun} {cs : List Cls} {h : Nat → List Val → Option Val} (hT : C.TypesOK) (hh : HostFns C.D (holds W) h)
    (hJ : (ToJS.toJS C P).isSome = true) (hW : W.okTypes = true) (hN : (taken builtins fns cs).Nodup) (hD : classesOk W cs = true)
    (hB : ∀ u ∈ files, ∀ f, Base (W.names u.fns) (· ∈ taken builtins fns cs) (cx u f)) (hC : ∀ u f, (cx u f).sigs = W.sigs) (hM : W.fns ∈ files.map (·.fns))
    (H : ∀ p ∈ P, fnWritten C (fnAgrees wr how (bad W) cx fns) files p = true)
    {f g ps b ts r vs v} (hf : P.lookup f = some (ps, b)) (hS : C.sig f = some (ts, r)) (hg : W.fns.lookup f = some g) (hsig : W.sigs.lookup f = some (ts, r)) (hv : Ev P (ps.zip vs) b v) :
    ∀ us, AreHeld C.D (holds W) ts vs us → ∃ u, IsHeld C.D (holds W) r v u ∧ Gives (Dyn.call · ⟨fns, cs, h⟩ g us) u :=
  text_of (M := ⟨fns, cs, h⟩) S.lang hT hh hJ hW S.whole hB hC hM (by
      have := hN; rw [taken, List.nodup_append, List.nodup_append] at this; exact this.2.1.1)
    (fun _ hf => List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem hf))) (S.checks (M := ⟨fns, cs, h⟩) ⟨hW, hN, hD⟩) (fun _ h' f hf => h' f (List.mem_append_left _ hf))
    (fun fs _ a b => S.ready (M := ⟨fns, cs, h⟩) ⟨hW, hN, S.again hD fs⟩ a b) H hf hS hg hsig hv
/-- What the function `t` gives, `f`, which checks what it is given and calls it, gives. -/
theorem Says.wrapped_ok (S : Says builtins classesOk bad wr how) [J0 : JHost] {D : Types} {W : Dyn.W} {fns : List Fun} {cs : List Cls} {h : Nat → List Val → Option Val} (hW : W.okTypes = true) (hN : (taken builtins fns cs).Nodup) (hD : classesOk W cs = true)
    {ts r vs v f t} (hw : isWrapper (bad W) (taken builtins fns cs) fns f t ts = true)
    (H : ∀ us, AreHeld D (holds W) ts vs us → ∃ u, IsHeld D (holds W) r v u ∧ Gives (Dyn.call · ⟨fns, cs, h⟩ t us) u) :
    ∀ us, AreHeld D (holds W) ts vs us → ∃ u, IsHeld D (holds W) r v u ∧ Gives (Dyn.call · ⟨fns, cs, h⟩ f us) u :=
  wrapped_of (M := ⟨fns, cs, h⟩) (S.checks (M := ⟨fns, cs, h⟩) ⟨hW, hN, hD⟩) (fun _ h' f hf => h' f (List.mem_append_left _ hf))
    (fun _ hf => List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem hf))) (fun h => withFn_none h) hw H
end Leanto.Backend.Dyn.Tree
