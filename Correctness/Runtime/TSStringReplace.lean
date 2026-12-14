import Correctness.Runtime.TSStringSplit
import Correctness.Runtime.RustStrReplace

namespace Correctness.Runtime.TSString
open Correctness.Runtime.RustStrSplit

theorem spGo_eq_spl (pat : List Char) (hp : pat ≠ []) : ∀ (n : Nat) (acc l : List Char), l.length = n →
    spGo pat hp acc l = spl pat acc l := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro acc l hn
    rw [spGo, spl]
    by_cases hpre : pat <+: l
    · have h2 : pat ≠ [] ∧ pat.isPrefixOf l = true := ⟨hp, List.isPrefixOf_iff_prefix.2 hpre⟩
      rw [dif_pos hpre, dif_pos h2]
      have h1 := hpre.length_le
      have h3 : 0 < pat.length := List.length_pos_iff.2 hp
      rw [ih (l.drop pat.length).length (by simp only [List.length_drop]; omega) [] _ rfl]
    · have h2 : ¬ (pat ≠ [] ∧ pat.isPrefixOf l = true) := fun h => hpre (List.isPrefixOf_iff_prefix.1 h.2)
      rw [dif_neg hpre, dif_neg h2]
      cases l with
      | nil => rfl
      | cons c t => exact ih t.length (by simp at hn; omega) _ _ rfl


theorem intercalate_toList (rs : List Char) (L : List (List Char)) :
    (String.intercalate (String.ofList rs) (L.map String.ofList)).toList = List.intercalate rs L := by
  rw [String.toList_intercalate]
  simp [List.map_map, Function.comp_def]

end Correctness.Runtime.TSString
