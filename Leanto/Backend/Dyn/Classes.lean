import Leanto.Backend.Dyn.Host
import Leanto.Backend.Dyn.OpProof
/-!
# The classes of a file and the types that they are for

`classesOf` has what classes a type's values are of; each language says when one is as it should be.
-/
namespace Leanto.Backend.Dyn.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data Kind)
open Check.Read hiding Lang
open Leanto.Backend.Tree Leanto.Backend.Dyn

/-- A class whose objects have what they are made with. -/
def plainCls (name : String) (fs : List String) (checks : List S := []) : Cls := { name, params := fs, inits := fs.map fun f => (f, .id f), checks }
/-- The classes that a type's values are of, with their fields. -/
def classesOf (W : W) (d : Data) : List (String × List (String × Ty)) := match d.shape with
  | .struct => d.ctors.map fun (_, fs) => (d.base, fs)
  | .nul => if d.kind = .list then [] else (d.ctors.drop 1).map fun (_, fs) => (d.base, fs)
  | .union => d.ctors.map fun (k, fs) => (W.ctor d k, fs)
  | _ => []
def findC (cs : List Cls) (n : String) : Option Cls := cs.find? fun c => Names.same c.name n
theorem findC_eq (cs n) : findC cs n = cs.find? (·.name == n) := by unfold findC; congr 1; funext g; rw [Names.same_eq]
def idsOf : List (String × X) → List String → Bool
  | [], [] => true
  | (g, .id x) :: is, f :: fs => Names.same g f && Names.same x f && idsOf is fs
  | _, _ => false
theorem idsOf_eq : ∀ {is : List (String × X)} {fs}, idsOf is fs = true → is = fs.map fun f => (f, X.id f)
  | [], [], _ => rfl
  | (g, .id x) :: is, f :: fs, h => by
    simp only [idsOf, Bool.and_eq_true] at h
    rw [same_names h.1.1, same_names h.1.2, idsOf_eq h.2]; rfl
theorem data_in {W : Dyn.W} {t d} (hd : W.data t = some d) : ∃ l, (l, d) ∈ W.types.list := by
  unfold Dyn.W.data at hd; split at hd
  · exact ⟨_, Table.mem hd⟩
  · cases hd
theorem class_in {W : Dyn.W} {t f fs} (h : Class W t f fs) : ∃ l d, W.data t = some d ∧ (l, d) ∈ W.types.list ∧ (f, fs) ∈ classesOf W d := by
  cases h with
  | struct hd hs hc => obtain ⟨l, hl⟩ := data_in hd; exact ⟨l, _, hd, hl, by simp [classesOf, hs, hc]⟩
  | boxed hd hb hc => obtain ⟨l, hl⟩ := data_in hd; exact ⟨l, _, hd, hl, by simp [classesOf, hb.1, hb.2, hc]⟩
  | union hd hs hc => obtain ⟨l, hl⟩ := data_in hd; exact ⟨l, _, hd, hl, by simp only [classesOf, hs]; exact List.mem_map_of_mem (f := fun p : String × List (String × Ty) => (W.ctor _ p.1, p.2)) (lookup_mem hc)⟩
section
variable [Hold]
theorem fields_same {W : Dyn.W} : ∀ {fs : List (String × Ty)} {ws vs}, SameL W (fs.map (·.2)) ws vs → ∀ {e t}, (e, t) ∈ ((fs.map (W.field ·.1)).map (X.mem (.id "self") ·)).zip (fs.map (·.2)) →
    ∃ p v w, e = .mem (.id "self") p ∧ (p, v) ∈ (fs.map (W.field ·.1)).zip vs ∧ Same W t w v
  | [], _, _, _, _, _, h => by simp at h
  | (f, u) :: fs, _, _, .cons h1 h2, e, t, h => by
    simp only [List.map_cons, List.zip_cons_cons] at h ⊢
    rcases List.mem_cons.1 h with e | h'
    · cases e; exact ⟨_, _, _, rfl, .head _, h1⟩
    · obtain ⟨p, v, w, a, b, c⟩ := fields_same h2 h'; exact ⟨p, v, w, a, .tail _ b, c⟩
end
end Leanto.Backend.Dyn.Tree
