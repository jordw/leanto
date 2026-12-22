/-!
# The Rust runtime's `List` is Lean's

`cons` and `reverse_onto` (rt.rs) change a block in place if `Arc::get_mut` finds that nothing else holds it. The proofs
are for every answer that it gives (`alone`), so they don't rest on when a value is dropped.

Taken for granted: rt.rs has no `unsafe`, so a value that something else holds doesn't change; `Vec` and `Arc` do as they
are documented to; `iter` gives the elements of one block after another (`val`).
-/
namespace Correctness.Runtime.RustList
/- source: Leanto/Backend/Rust/rt.rs
pub struct List<T>(Option<Arc<Block<T>>>, usize);
-/
/- source: Leanto/Backend/Rust/rt.rs
struct Block<T> {
    items: Vec<T>,
    tail: List<T>,
}
-/
/-- `List(None, 0)`, or `List(Some(Block { items, tail }), n)`. -/
inductive L (α : Type) where
  | none
  | some (items : List α) (tail : L α) (n : Nat)

namespace L
variable {α : Type}
def val : L α → List α
  | .none => []
  | .some items tail n => (items.take n).reverse ++ tail.val
def Ok : L α → Prop
  | .none => True
  | .some items tail n => 0 < n ∧ n ≤ items.length ∧ tail.Ok

/- source: Leanto/Backend/Rust/rt.rs
pub fn cons<T>(head: T, mut tail: List<T>) -> List<T> {
    let n = tail.1;
    if let Some(block) = tail.0.as_mut().and_then(Arc::get_mut) {
        block.items.truncate(n);
        block.items.push(head);
        tail.1 = n + 1;
        return tail;
    }
    List(Some(Arc::new(Block { items: vec![head], tail })), 1)
}
-/
def cons (alone : Bool) (x : α) (l : L α) : L α :=
  match l, alone with
  | .some items tail n, true => .some (items.take n ++ [x]) tail (n + 1)
  | l, _ => .some [x] l 1
/- source: Leanto/Backend/Rust/rt.rs
    pub fn is_empty(&self) -> bool {
        self.0.is_none()
    }
-/
def isEmpty : L α → Bool | .none => true | .some .. => false
/- source: Leanto/Backend/Rust/rt.rs
    pub fn head(&self) -> &T {
        &self.block().items[self.1 - 1]
    }
-/
/-- `Option.none`: the panic of `expect` or of an index out of range. -/
def head : L α → Option α | .none => Option.none | .some items _ n => items[n - 1]?
/- source: Leanto/Backend/Rust/rt.rs
    pub fn tail(mut self) -> List<T> {
        if self.1 > 1 {
            self.1 -= 1;
            return self;
        }
        self.block().tail.clone()
    }
-/
def tail : L α → Option (L α)
  | .none => Option.none
  | .some items t n => if n > 1 then Option.some (.some items t (n - 1)) else Option.some t
/- source: Leanto/Backend/Rust/rt.rs
    fn of(items: Vec<T>, tail: List<T>) -> List<T> {
        let n = items.len();
        if n == 0 { tail } else { List(Some(Arc::new(Block { items, tail })), n) }
    }
-/
def of (items : List α) (t : L α) : L α := if items.length = 0 then t else .some items t items.length
/- source: Leanto/Backend/Rust/rt.rs
pub fn reverse_onto<T: Clone>(mut l: List<T>, rest: List<T>) -> List<T> {
    let n = l.1;
    if rest.is_empty()
        && let Some(block) = l.0.as_mut().and_then(Arc::get_mut)
        && block.tail.is_empty()
    {
        block.items.truncate(n);
        block.items.reverse();
        return l;
    }
    l.iter().fold(rest, |r, x| cons(x.clone(), r))
}
-/
/-- Each `cons` of the fold has its own answer from `get_mut`. -/
def revSlow (alone : Nat → Bool) : List α → L α → L α
  | [], r => r
  | x :: xs, r => revSlow alone xs (cons (alone xs.length) x r)
def reverseOnto (a : Bool) (alone : Nat → Bool) (l rest : L α) : L α :=
  match rest, l, a with
  | .none, .some items .none n, true => .some (items.take n).reverse .none n
  | rest, l, _ => revSlow alone l.val rest

theorem cons_ok (a) (x : α) {l : L α} (h : l.Ok) : (cons a x l).Ok ∧ (cons a x l).val = x :: l.val := by
  cases l <;> cases a <;> simp_all [cons, Ok, val] <;> try omega
  rename_i items t n
  rw [List.take_of_length_le (by simp; omega)]; simp
theorem isEmpty_eq {l : L α} (h : l.Ok) : l.isEmpty = l.val.isEmpty := by
  cases l with
  | none => rfl
  | some items t n =>
    obtain ⟨h0, h1, _⟩ := h
    cases hv : (L.some items t n).val with
    | nil => simp [val] at hv; have := hv.1; rcases this with h | h <;> simp_all
    | cons => rfl
theorem last {items : List α} {n} (h0 : 0 < n) (h1 : n ≤ items.length) :
    ∃ x, items[n - 1]? = Option.some x ∧ (items.take n).reverse = x :: (items.take (n - 1)).reverse := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨items[m], by simp, ?_⟩
  rw [List.take_succ_eq_append_getElem (by omega)]; simp
theorem uncons {l : L α} (h : l.Ok) {x xs} (hv : l.val = x :: xs) :
    l.head = Option.some x ∧ ∃ t, l.tail = Option.some t ∧ t.Ok ∧ t.val = xs := by
  cases l with
  | none => simp [val] at hv
  | some items t n =>
    obtain ⟨h0, h1, h2⟩ := h
    obtain ⟨y, hy, hr⟩ := last h0 h1
    rw [val, hr] at hv; simp at hv; obtain ⟨rfl, rfl⟩ := hv
    refine ⟨hy, ?_⟩
    by_cases hn : n > 1
    · exact ⟨.some items t (n - 1), by simp [tail, hn], ⟨by omega, by omega, h2⟩, rfl⟩
    · refine ⟨t, by simp [tail, hn], h2, ?_⟩
      have : n - 1 = 0 := by omega
      simp [this]
theorem of_ok {items : List α} {t : L α} (h : t.Ok) : (of items t).Ok ∧ (of items t).val = items.reverse ++ t.val := by
  unfold of; split
  · rename_i h0; simp_all [List.length_eq_zero_iff]
  · exact ⟨⟨by omega, Nat.le_refl _, h⟩, by simp [val]⟩
theorem revSlow_ok (al) (xs : List α) {r : L α} (h : r.Ok) : (revSlow al xs r).Ok ∧ (revSlow al xs r).val = xs.reverse ++ r.val := by
  induction xs generalizing r with
  | nil => exact ⟨h, rfl⟩
  | cons x xs ih =>
    have hc := cons_ok (al xs.length) x h
    have := ih hc.1
    exact ⟨this.1, by rw [revSlow, this.2, hc.2]; simp⟩
theorem reverseOnto_ok (a al) {l r : L α} (hl : l.Ok) (hr : r.Ok) :
    (reverseOnto a al l r).Ok ∧ (reverseOnto a al l r).val = l.val.reverse ++ r.val := by
  unfold reverseOnto; split
  · obtain ⟨h0, h1, _⟩ := hl
    refine ⟨⟨h0, by simp; omega, trivial⟩, ?_⟩
    simp only [val, List.append_nil, List.reverse_reverse]
    rw [List.take_of_length_le (by simp; omega)]; simp
  · exact revSlow_ok al _ hr
end L
end Correctness.Runtime.RustList
