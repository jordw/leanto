import Specs.{{name}}

/-!
# Proofs of `Specs/{{name}}.lean`

One theorem per promise — approved (`Specs/`) or proposed
(`proposals/`) — its type the promise's name. Lean checks each proof
when it builds; `{{check}}` checks that every promise has one, drafts
included (a draft stays proved until adopted or dropped). While a
proof here is being repaired, `{{gen_dev}}` regenerates host code from
the rules alone; `{{gen}}` (which refuses until the proof is fixed)
writes the committed output.
The tactics these use, and what to do when one fails:
https://github.com/jordw/leanto/blob/main/docs/proofs.md
-/

namespace {{name}}

theorem discountNeverRaises : Spec.discountNeverRaises := by
  intro cents percent
  simp only [discounted]
  omega

/-- Adding up from `start` is `start` plus adding up from zero. -/
theorem foldl_total (start : Nat) (items : List LineItem) :
    items.foldl (fun acc item => acc + item.total) start
      = start + items.foldl (fun acc item => acc + item.total) 0 := by
  induction items generalizing start with
  | nil => simp
  | cons item rest ih => simp only [List.foldl_cons]; rw [ih, ih (0 + _)]; omega

theorem subtotalOfAppend : Spec.subtotalOfAppend := by
  intro a b
  rcases a with ⟨a⟩
  rcases b with ⟨b⟩
  simp only [subtotal, List.append_toArray, List.foldl_toArray', List.foldl_append]
  rw [foldl_total]

end {{name}}
