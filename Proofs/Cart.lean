import proposals.Cart

/-! # Proofs: the proposed cart spec (`proposals/Cart.lean`) -/

namespace Examples.Cart.ProofCart
open Examples.Cart

theorem foldl_sub (l : List LineItem) (a : Nat) :
    l.foldl (fun acc i => acc + i.unitCents * i.qty) a = a + subtotal l := by
  induction l generalizing a with
  | nil => simp [subtotal]
  | cons x xs ih =>
    have h0 : subtotal (x :: xs) = x.unitCents * x.qty + subtotal xs := by
      simp only [subtotal, List.foldl_cons, Nat.zero_add]
      rw [ih]; rfl
    simp only [List.foldl_cons]
    rw [ih, h0]; omega

theorem subtotal_cons (x : LineItem) (xs : List LineItem) :
    subtotal (x :: xs) = x.unitCents * x.qty + subtotal xs := by
  simp only [subtotal, List.foldl_cons, Nat.zero_add]
  rw [foldl_sub]; rfl

theorem subtotal_append (a b : List LineItem) : subtotal (a ++ b) = subtotal a + subtotal b := by
  induction a with
  | nil => simp [subtotal]
  | cons x xs ih => rw [List.cons_append, subtotal_cons, subtotal_cons, ih]; omega

theorem subtotal_perm {a b : List LineItem} (h : a.Perm b) : subtotal a = subtotal b := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [subtotal_cons, subtotal_cons, ih]
  | swap x y l => rw [subtotal_cons, subtotal_cons, subtotal_cons, subtotal_cons]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem _root_.Examples.Cart.subtotalAdditive : Spec.subtotalAdditive :=
  fun a b => ⟨subtotal_append a b, subtotal_perm⟩

theorem _root_.Examples.Cart.subtotalLine : Spec.subtotalLine := by
  intro sku unitCents qty
  rw [subtotal_cons]; simp [subtotal]

theorem _root_.Examples.Cart.tierPctOrdered : Spec.tierPctOrdered := by
  refine ⟨fun t => ?_, ?_, ?_⟩
  · cases t <;> simp [tierPct]
  · simp [tierPct]
  · simp [tierPct]

end Examples.Cart.ProofCart
