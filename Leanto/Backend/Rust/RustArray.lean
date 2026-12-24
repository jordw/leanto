import Leanto.Backend.Rust.RustList
import Leanto.Backend.Rust.RustStd
/-!
# The Rust runtime's arrays, and what goes between arrays, lists and strings

An `Array` is `Arc<Vec<T>>`, here its elements. Taken for granted: `Arc::make_mut`, `Arc::try_unwrap` and `clone` give the vector
that the `Arc` holds, copied or not; `Vec`, slices and iterators do as they are documented to; `s.chars()` gives the characters of
`s`, and collecting characters gives the string that has them. `top` is `usize::MAX`, which no vector is as long as.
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
theorem left_iter (l : L α) : left (iter l).1 (iter l).2 = l.val := left_items l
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

/-- `self.iter().nth(n)`: `next`, after `n` of them. -/
def iterNth : Nat → List α → L α → Option α
  | 0, xs, l => (next xs l).map (·.1)
  | n + 1, xs, l => (next xs l).bind fun (_, xs', l') => iterNth n xs' l'
theorem iterNth_ok : ∀ (n : Nat) (xs : List α) (l : L α), iterNth n xs l = (left xs l)[n]?
  | 0, xs, l => by rcases next_ok xs l with ⟨x, xs', l', a, b⟩ | ⟨a, b⟩ <;> simp [iterNth, a, b]
  | n + 1, xs, l => by
    rcases next_ok xs l with ⟨x, xs', l', a, b⟩ | ⟨a, b⟩
    · simp [iterNth, a, b, iterNth_ok n xs' l']
    · simp [iterNth, a, b]
/- source: Leanto/Backend/Rust/rt.rs
    pub fn nth(&self, n: usize) -> &T {
        self.iter().nth(n).expect("a list that is long enough")
    }
-/
def nth (l : L α) (n : Nat) : Option α := iterNth n (iter l).1 (iter l).2
theorem nth_ok (l : L α) (n : Nat) : nth l n = l.val[n]? := by rw [nth, iterNth_ok, left_iter]
/- source: Leanto/Backend/Rust/rt.rs
    pub fn ends_at(&self, n: usize) -> bool {
        self.iter().nth(n).is_none()
    }
-/
def endsAt (l : L α) (n : Nat) : Bool := (iterNth n (iter l).1 (iter l).2).isNone
theorem endsAt_ok (l : L α) (n : Nat) : endsAt l n = l.val[n]?.isNone := by rw [endsAt, iterNth_ok, left_iter]

/-! ## Arrays -/

/- source: Leanto/Backend/Rust/num.rs
    pub fn to_usize(&self) -> Option<usize> {
        self.to_u64().and_then(|n| usize::try_from(n).ok())
    }
-/
def toUsize (top : Nat) (n : N) : Option Nat := n.toU64.bind fun n => if n ≤ top then some n else none
/- source: Leanto/Backend/Rust/rt.rs
pub fn index(n: &Nat) -> usize {
    n.to_usize().unwrap_or(usize::MAX)
}
-/
def index (top : Nat) (n : N) : Nat := (toUsize top n).getD top
theorem index_ok {top : Nat} (ht : top < 2 ^ 64) {n : N} (hn : n.Ok) : index top n = min n.val top := by
  unfold index toUsize
  rcases N.toU64_spec hn with ⟨h, h'⟩ | ⟨h, h'⟩
  · rw [h]; simp only [Option.bind_some]; split <;> simp <;> omega
  · rw [h]; simp; omega
/-- So an element that it finds is the one, and beyond the end there is none. -/
theorem get_index {top : Nat} (ht : top < 2 ^ 64) {n : N} (hn : n.Ok) {xs : List α} (hx : xs.length ≤ top) : xs[index top n]? = xs[n.val]? := by
  rw [index_ok ht hn]
  by_cases h : n.val ≤ top
  · rw [Nat.min_eq_left h]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
/- source: Leanto/Backend/Rust/num.rs
    pub fn from_usize(n: usize) -> Nat {
        Nat(N::Small(n as u64))
    }
-/
def ofUsize (n : Nat) : N := .small n
/- source: Leanto/Backend/Rust/rt.rs
    pub fn size(&self) -> Nat {
        Nat::from_usize(self.0.len())
    }
-/
def size (xs : List α) : N := ofUsize xs.length
theorem size_ok {top : Nat} (ht : top < 2 ^ 64) {xs : List α} (hx : xs.length ≤ top) : (size xs).Ok ∧ (size xs).val = xs.length :=
  ⟨by show xs.length < 2 ^ 64; omega, rfl⟩
/- source: Leanto/Backend/Rust/rt.rs
pub fn set<T: Clone>(i: &Nat, x: T, mut xs: Array<T>) -> Array<T> {
    Arc::make_mut(&mut xs.0)[index(i)] = x;
    xs
}
-/
/-- `none`: the panic of an index out of range. -/
def set (top : Nat) (i : N) (x : α) (xs : List α) : Option (List α) := if index top i < xs.length then some (xs.set (index top i) x) else none
theorem set_ok {top : Nat} (ht : top < 2 ^ 64) {i : N} (hi : i.Ok) (x : α) {xs : List α} (hx : xs.length ≤ top) :
    set top i x xs = if i.val < xs.length then some (xs.set i.val x) else none := by
  unfold set; rw [index_ok ht hi]
  by_cases h : i.val < xs.length
  · rw [Nat.min_eq_left (by omega)]
  · rw [ite_eq_right h, ite_eq_right (by omega)]
/- source: Leanto/Backend/Rust/rt.rs
pub fn push<T: Clone>(x: T, mut xs: Array<T>) -> Array<T> {
    Arc::make_mut(&mut xs.0).push(x);
    xs
}
-/
def push (x : α) (xs : List α) : List α := xs ++ [x]
/- source: Leanto/Backend/Rust/rt.rs
pub fn append<T: Clone>(mut xs: Array<T>, ys: &Array<T>) -> Array<T> {
    Arc::make_mut(&mut xs.0).extend_from_slice(ys);
    xs
}
-/
def append (xs ys : List α) : List α := xs ++ ys
/- source: Leanto/Backend/Rust/rt.rs
pub fn slice<T: Clone>(xs: &Array<T>, i: &Nat, j: &Nat) -> Array<T> {
    let end = index(j).min(xs.len());
    xs[index(i).min(end)..end].to_vec().into()
}
-/
def slice (top : Nat) (xs : List α) (i j : N) : List α :=
  let end_ := min (index top j) xs.length
  (xs.take end_).drop (min (index top i) end_)
theorem slice_ok {top : Nat} (ht : top < 2 ^ 64) {xs : List α} {i j : N} (hi : i.Ok) (hj : j.Ok) (hx : xs.length ≤ top) :
    slice top xs i j = (xs.drop i.val).take (j.val - i.val) := by
  apply List.ext_getElem?
  intro k
  simp only [slice, index_ok ht hi, index_ok ht hj, List.getElem?_drop, List.getElem?_take]
  split <;> split <;> first
    | (congr 1; omega)
    | rfl
    | (rw [List.getElem?_eq_none (by omega)])
    | (symm; rw [List.getElem?_eq_none (by omega)])

/-! ## Between arrays, lists and strings -/

/- source: Leanto/Backend/Rust/rt.rs
    fn from(mut xs: Vec<T>) -> List<T> {
        xs.reverse();
        List::of(xs, List::new())
    }
-/
def ofVec (xs : List α) : L α := L.of xs.reverse .none
theorem ofVec_ok (xs : List α) : (ofVec xs).Ok ∧ (ofVec xs).val = xs := by
  have := L.of_ok (items := xs.reverse) (t := .none) trivial
  exact ⟨this.1, by rw [ofVec, this.2]; simp [L.val]⟩
/- source: Leanto/Backend/Rust/rt.rs
pub fn list_of<T: Clone>(xs: &Array<T>) -> List<T> {
    xs.to_vec().into()
}
-/
def listOf (xs : List α) : L α := ofVec xs
/-- What an iterator gives until it ends: `n` is at least how many there are. -/
def collect : Nat → List α → L α → List α
  | 0, _, _ => []
  | n + 1, xs, l => match next xs l with | some (x, xs', l') => x :: collect n xs' l' | none => []
theorem collect_ok : ∀ (n : Nat) (xs : List α) (l : L α), (left xs l).length ≤ n → collect n xs l = left xs l
  | 0, xs, l, h => (List.length_eq_zero_iff.1 (Nat.le_zero.1 h)).symm
  | n + 1, xs, l, h => by
    rcases next_ok xs l with ⟨x, xs', l', a, b⟩ | ⟨a, b⟩
    · rw [b] at h ⊢; simp only [collect, a]; rw [collect_ok n xs' l' (by simpa using h)]
    · simp [collect, a, b]
/- source: Leanto/Backend/Rust/rt.rs
pub fn array<T: Clone>(l: &List<T>) -> Array<T> {
    l.iter().cloned().collect::<Vec<T>>().into()
}
-/
def array (l : L α) : List α := collect l.val.length (iter l).1 (iter l).2
theorem array_ok (l : L α) : array l = l.val := by rw [array, collect_ok _ _ _ (by rw [left_iter]; exact Nat.le_refl _), left_iter]
/- source: Leanto/Backend/Rust/rt.rs
pub fn into_vec<T: Clone>(xs: Array<T>) -> Vec<T> {
    Arc::try_unwrap(xs.0).unwrap_or_else(|v| (*v).clone())
}
-/
def intoVec (xs : List α) : List α := xs
/- source: Leanto/Backend/Rust/rt.rs
pub fn reverse<T: Clone>(l: List<T>) -> List<T> {
    reverse_onto(l, List::new())
}
-/
def reverse (a : Bool) (alone : Nat → Bool) (l : L α) : L α := L.reverseOnto a alone l .none
theorem reverse_ok (a alone) {l : L α} (h : l.Ok) : (reverse a alone l).Ok ∧ (reverse a alone l).val = l.val.reverse := by
  have := L.reverseOnto_ok a alone h (r := .none) trivial
  exact ⟨this.1, by rw [reverse, this.2]; simp [L.val]⟩
/- source: Leanto/Backend/Rust/rt.rs
pub fn chars(s: &str) -> List<char> {
    List::of(s.chars().rev().collect(), List::new())
}
-/
def chars (s : String) : L Char := L.of s.toList.reverse .none
theorem chars_ok (s : String) : (chars s).Ok ∧ (chars s).val = s.toList := ofVec_ok s.toList
/- source: Leanto/Backend/Rust/rt.rs
pub fn string(l: &List<char>) -> String {
    l.iter().collect()
}
-/
def string (l : L Char) : String := String.ofList (collect l.val.length (iter l).1 (iter l).2)
theorem string_ok (l : L Char) : string l = String.ofList l.val := by rw [string, collect_ok _ _ _ (by rw [left_iter]; exact Nat.le_refl _), left_iter]

end Correctness.Runtime.RustArray
