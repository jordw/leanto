import Leanto.Backend.Known
import Leanto.Backend.TypeScript.TSTree
/-!
# What statements of the proved tree do, by how they look

Whether they leave, and which variables get values, for every language whose statements are written from the proved ones.
-/
namespace Leanto.Backend.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.TypeScript (leaves leavesS leavesC)

variable [Lang] [JHost] {K : Calls} {ρ : JEnv} {x : String} {ss : List JS}

/-! ## Statements that leave -/

omit [Lang] [JHost] in
theorem leaves_look {cs : List (String × List JS)} {s b} (h : cs.lookup s = some b) (hl : leavesC cs = true) : leaves b = true := by
  induction cs with
  | nil => cases h
  | cons c cs ih =>
    obtain ⟨n, c⟩ := c
    simp only [leavesC, Bool.and_eq_true] at hl
    simp only [List.lookup] at h; split at h
    · cases h; exact hl.1
    · exact ih h hl.2
theorem dsel_leaves {s b} (h : DSel K ρ s b) (hl : leavesS s = true) : leaves b = true := by
  cases h with
  | block => simpa only [leavesS] using hl
  | @ifS _ _ t => simp only [leavesS, Bool.and_eq_true] at hl; cases t; exact hl.2; exact hl.1
  | @switch _ _ s cs d =>
    simp only [leavesS, Bool.and_eq_true] at hl
    cases hc : cs.lookup s with
    | none => exact hl.2
    | some b => exact leaves_look hc hl.1
theorem no_next {ρ ss o} : DSs K ρ ss o → leaves ss = true → ∀ {ρ'}, o ≠ .next ρ'
  | .nil, h, _ => by simp only [leaves, Bool.false_eq_true] at h
  | .const _ hs, h, _ | .decl hs, h, _ | .set _ hs, h, _ => no_next hs (by simpa only [leaves, leavesS, Bool.false_or] using h)
  | .ret _, _, _ | .cont, _, _ | .subRet _ _, _, _ | .subCont _ _, _, _ => nofun
  | .subNext sel hb hs, h, _ => by
    simp only [leaves, Bool.or_eq_true] at h
    rcases h with h | h
    · exact absurd rfl (no_next hb (dsel_leaves sel h))
    · exact no_next hs h
/-! ## The variables that get values -/

section
variable {q : JE} {a bb : List JS} {tt : Bool}
omit [Lang] [JHost] in
theorem if_gives {z} (h : giving1 z (.ifS q a bb) = true) : giving z (if tt then a else bb) = true := by
  simp only [giving1, Bool.and_eq_true] at h; cases tt; exact h.2; exact h.1
omit [Lang] [JHost] in
theorem if_sets : (∀ x ∈ sets a, x ∈ sets1 (.ifS q a bb)) ∧ ∀ x ∈ sets bb, x ∈ sets1 (.ifS q a bb) := by
  constructor <;> intro x hx <;> simp only [sets1, List.mem_append]; exact .inl hx; exact .inr hx
end
omit [Lang] [JHost] in
theorem look_giving {cs : List (String × List JS)} {s b} (h : cs.lookup s = some b) (hl : givingC x cs = true) : giving x b = true := by
  induction cs with
  | nil => cases h
  | cons c cs ih =>
    obtain ⟨n, c⟩ := c
    simp only [givingC, Bool.and_eq_true] at hl
    simp only [List.lookup] at h; split at h
    · cases h; exact hl.1
    · exact ih h hl.2
theorem dsel_giving {s b} (h : DSel K ρ s b) (hl : giving1 x s = true) : giving x b = true := by
  cases h with
  | block => simpa only [giving1] using hl
  | @ifS _ _ t => exact if_gives hl
  | @switch _ _ s cs d =>
    simp only [giving1, Bool.and_eq_true] at hl
    cases hc : cs.lookup s with
    | none => exact hl.2
    | some b => exact look_giving hc hl.1
omit [Lang] [JHost] in
theorem look_sets {cs : List (String × List JS)} {s b} (h : cs.lookup s = some b) : ∀ x ∈ sets b, x ∈ setsC cs := by
  induction cs with
  | nil => cases h
  | cons c cs ih =>
    obtain ⟨n, c⟩ := c
    intro x hx
    simp only [setsC, List.mem_append]
    simp only [List.lookup] at h; split at h
    · cases h; exact .inl hx
    · exact .inr (ih h x hx)
theorem dsel_sets {s b} (h : DSel K ρ s b) : ∀ x ∈ sets b, x ∈ sets1 s := by
  cases h with
  | block => simp only [sets1]; exact fun _ h => h
  | @ifS _ _ t => cases t; exact if_sets.2; exact if_sets.1
  | @switch _ _ s cs d =>
    intro x hx
    simp only [sets1, List.mem_append]
    cases hc : cs.lookup s with
    | none => rw [hc] at hx; exact .inr hx
    | some b => rw [hc] at hx; exact .inl (look_sets hc x hx)
omit [Lang] [JHost] in
theorem giving_tail {s : JS} (h : giving x (s :: ss) = true) : ss = [] ∧ giving1 x s = true ∨ giving x ss = true := by
  cases ss with
  | nil => exact .inl ⟨rfl, by simpa only [giving] using h⟩
  | cons => rw [giving] at h; · exact .inr (Bool.and_eq_true _ _ ▸ h).2
            · nofun

end Leanto.Backend.Tree
