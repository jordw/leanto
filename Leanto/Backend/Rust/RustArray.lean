import Leanto.Backend.Rust.RustList
import Leanto.Backend.Rust.RustStd
/-!
# The steps of the Rust runtime's `iter`

What `List::iter` gives, and what each `next` leaves. That the runtime's own text does this is `RustRtList.lean`.
-/
namespace Correctness.Runtime.RustArray
open Correctness.Runtime.Rust Correctness.Runtime.RustList
variable {α : Type}

/-! ## `iter` -/

/- source: Leanto/Backend/Rust/rt.rs
    /// This list's elements in its first block, the last one first.
    fn items(&self) -> &[T] {
        self.0.as_ref().map_or(&[], |b| &b.items[..self.1])
    }
-/
def items : L α → List α | .none => [] | .some items _ n => items.take n
/- source: Leanto/Backend/Rust/rt.rs
    pub fn iter(&self) -> Iter<'_, T> {
        Iter { items: self.items().iter().rev(), list: self }
    }
-/
/-- What is left of the block, and the list that the block is of. -/
def iter (l : L α) : List α × L α := ((items l).reverse, l)
/- source: Leanto/Backend/Rust/rt.rs
    fn next(&mut self) -> Option<&'a T> {
        loop {
            if let Some(x) = self.items.next() {
                return Some(x);
            }
            self.list = &self.list.0.as_ref()?.tail;
            self.items = self.list.items().iter().rev();
        }
    }
-/
def next : List α → L α → Option (α × List α × L α)
  | x :: xs, l => some (x, xs, l)
  | [], .none => none
  | [], .some _ t _ => next (items t).reverse t
termination_by xs l => (sizeOf l, xs.length)

/-- The elements that are still to come. -/
def left (xs : List α) : L α → List α | .none => xs | .some _ t _ => xs ++ t.val
theorem left_items (l : L α) : left (items l).reverse l = l.val := by cases l <;> rfl
/-- `next` gives the first of them and leaves the rest, or there are none. -/
theorem next_ok (xs : List α) (l : L α) :
    (∃ x xs' l', next xs l = some (x, xs', l') ∧ left xs l = x :: left xs' l') ∨ (next xs l = none ∧ left xs l = []) := by
  induction l generalizing xs with
  | none => cases xs with
    | nil => right; simp [next, left]
    | cons x xs => left; exact ⟨x, xs, .none, by simp [next], rfl⟩
  | some i t n ih => cases xs with
    | nil =>
      have h := ih (items t).reverse
      rw [left_items] at h; rw [next]; exact h
    | cons x xs => left; exact ⟨x, xs, .some i t n, by simp [next], rfl⟩

end Correctness.Runtime.RustArray
