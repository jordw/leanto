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


/- source: runtime/ts/runtime.ts
export function strReplace(s: string, p: string, r: string): string {
  if (p === "") return r + [...s].map((c) => c + r).join("");
  return s.split(p).join(r);
}
-/
/-- -- model: `[...s]` yields one string per code point (`s[Symbol.iterator]()`, `decodeCP`, each
as `String.fromCodePoint`, `encCP`); `a.join(r)` is `List.intercalate`; `s.split(p)` is `splitOn`. -/
def strReplace (A P R : Units) : Units :=
  if P = [] then R ++ ((decodeCP A).map fun cp => encCP cp ++ R).flatten
  else List.intercalate R (splitOn A P)

theorem enc_flatten_cp (xs : List Char) (R : Units) :
    ((xs.map fun c => c.val.toNat).map fun cp => encCP cp ++ R).flatten
      = (xs.map fun c => enc [c] ++ R).flatten := by
  induction xs with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons, List.flatten_cons, ih, enc, List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem toList_E (rs : List Char) (xs : List Char) :
    (RustStrReplace.E (String.ofList rs) (String.ofList xs)).toList =
      rs ++ (xs.map fun c => [c] ++ rs).flatten := by
  induction xs with
  | nil => simp [RustStrReplace.E]
  | cons c cs ih =>
    have : RustStrReplace.E (String.ofList rs) (String.ofList (c :: cs)) =
        String.ofList rs ++ String.singleton c ++ RustStrReplace.E (String.ofList rs) (String.ofList cs) := by
      simp [RustStrReplace.E]
    rw [this]
    simp only [String.toList_append, ih, String.toList_ofList, String.toList_singleton, List.map_cons,
      List.flatten_cons, List.append_assoc]

theorem enc_flatten (L : List (List Char)) : enc L.flatten = (L.map enc).flatten := by
  induction L with
  | nil => rfl
  | cons a as ih => simp only [List.flatten_cons, List.map_cons, enc_append, ih]

theorem enc_intercalate (rs : List Char) (L : List (List Char)) :
    enc (List.intercalate rs L) = List.intercalate (enc rs) (L.map enc) := by
  have hm : ∀ L : List (List Char), (List.intersperse rs L).map enc = List.intersperse (enc rs) (L.map enc) := by
    intro L
    induction L with
    | nil => rfl
    | cons a as ih =>
      cases as with
      | nil => rfl
      | cons b bs =>
        simp only [List.intersperse_cons_cons, List.map_cons] at ih ⊢
        rw [ih]
  rw [List.intercalate, List.intercalate, enc_flatten, hm]

/-- `strReplace` is Lean's `String.replace` with a `String` pattern, for every string, pattern
and replacement. -/
theorem strReplace_correct (xs ps rs : List Char) :
    strReplace (enc xs) (enc ps) (enc rs) =
      enc (String.replace (String.ofList xs) (String.ofList ps) (String.ofList rs)).toList := by
  by_cases hne : ps = []
  · subst hne
    have h0 : String.ofList ([] : List Char) = "" := rfl
    rw [h0, RustStrReplace.replace_empty]
    unfold strReplace
    simp only [enc_nil_eq, ↓reduceIte]
    have := decodeCP_enc xs []
    rw [List.append_nil, decodeCP_nil, List.append_nil] at this
    rw [this, enc_flatten_cp]
    rw [toList_E, enc_append, enc_flatten]
    simp only [List.map_map, Function.comp_def, enc_append]
  · have hR : enc ps ≠ [] := by
      cases ps with
      | nil => exact absurd rfl hne
      | cons c cs => intro h; have := enc_length_pos c cs; rw [h] at this; simp at this
    have hp : (String.ofList ps).toList ≠ [] := by simpa using hne
    rw [RustStrReplace.replace_nonempty _ _ _ hp]
    unfold strReplace
    simp only [hR, ↓reduceIte]
    rw [splitOn_correct, splitOn_spl xs ps hne]
    have e1 : Rs (String.ofList ps) (String.ofList rs) hp (String.ofList xs) =
        String.intercalate (String.ofList rs) (((spl ps [] xs)).map String.ofList) := by
      unfold Rs
      rw [spGo_eq_spl _ _ _ _ _ rfl]
      simp
    rw [e1, intercalate_toList, enc_intercalate]
    simp [List.map_map, Function.comp_def]

end Correctness.Runtime.TSString
