import Leanto.Runtime.Rust
import Leanto.Bounded
import Std.Data.HashMap
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-!
# Rust runtime: `Nat53`/`Int53`, `char`, `List` and `Map`/`TreeMap` equal Lean's

Model-based proofs about `runtime/rs/rt.rs` (continued from `Rust.lean`): the
`Nat53`/`Int53` islands (Kani checks the add, sub, mul, neg and conversions;
the division and remainder it left open are proved here), `char_of_nat`, and
the `List` and ordered-map operations the generated Rust calls.

Each function is quoted verbatim in a source block (checked by
tests/correctness/run.sh) and transcribed over the host clauses below.

## Trusted: host clauses (the `-- model:` definitions of this file)

* H-i128: `i128`/`u128` `+ - *` on values that came from an `i64`/`u64` are
  exact (no operation here overflows: the products are below 2^127).
* H-ord: `Ord::min`, `max`, `clamp`; `u64::saturating_sub`, `checked_div`,
  `checked_rem`; `i128::div_euclid`, `rem_euclid` for a nonzero divisor.
* H-vec: `VecDeque`/`Vec` operations behave as the corresponding `List`
  operations (the standard library's documented behaviour); a closure that is
  a Rust `FnMut` is a pure function (generated closures are pure; the
  statefulness of `FnMut` is not modelled).
* H-btree: `BTreeMap<K, V>` is a finite map ordered by `K: Ord`, kept as a
  strictly increasing association list; `get`, `insert`, `remove`, `range`
  and iteration are the standard library's documented behaviour.
-/

namespace Correctness.Runtime.RustStd
open HostRust Correctness.Runtime.Rust

/-! ## Nat53 and Int53 -/

/-- The bound of `Nat53` and `Int53`. -/
def MAX53 : Nat := 9007199254740991

-- model: Rust `Ord::min`/`Ord::max` on integers, and `Ord::clamp(lo, hi)` (`lo` if below, `hi` if above, else the value).
def hostMin (a b : Nat) : Nat := if a ≤ b then a else b
def hostClamp (x lo hi : Int) : Int := if x < lo then lo else if x > hi then hi else x
-- model: Rust `u64::saturating_sub`: `a - b`, or 0 if it would be negative.
def u64SaturatingSub (a b : Nat) : Nat := a - b
-- model: Rust `u64::checked_div` / `checked_rem`: `None` when the divisor is 0, else the quotient / remainder.
def u64CheckedDiv (a b : Nat) : Option Nat := if b = 0 then none else some (a / b)
def u64CheckedRem (a b : Nat) : Option Nat := if b = 0 then none else some (a % b)
-- model: Rust `i128::div_euclid` / `rem_euclid` (divisor ≠ 0): Euclidean division, `a = b*q + r`, `0 ≤ r < |b|`.
def i128DivEuclid (a b : Int) : Int := a / b
def i128RemEuclid (a b : Int) : Int := a % b

/- source: runtime/rs/rt.rs
fn sat53(x: i128) -> i64 {
    x.clamp(-(MAX53 as i128), MAX53 as i128) as i64
}
-/
def sat53 (x : Int) : Int := hostClamp x (-(MAX53 : Int)) MAX53

/- source: runtime/rs/rt.rs
fn satn53(x: u128) -> u64 {
    x.min(MAX53 as u128) as u64
}
-/
def satn53 (x : Nat) : Nat := hostMin x MAX53

/- source: runtime/rs/rt.rs
pub fn n53_of_nat(n: &Nat) -> u64 {
    n.to_u64().map_or(MAX53, |v| v.min(MAX53))
}
-/
def n53OfNat (n : N) : Nat := (n.toU64.map (fun v => hostMin v MAX53)).getD MAX53

/- source: runtime/rs/rt.rs
pub fn i53_of_int(n: &Int) -> i64 {
    match n.to_i64() {
        Some(v) => sat53(v as i128),
        None if *n > 0i64 => MAX53_I,
        None => -MAX53_I,
    }
}
-/
def i53OfInt (n : Z) : Int :=
  match n.toI64 with
  | some v => sat53 v
  | none => if 0 < n.toBig then MAX53 else -(MAX53 : Int)

/- source: runtime/rs/rt.rs
pub fn add_n53(a: u64, b: u64) -> u64 {
    satn53(a as u128 + b as u128)
}
-/
def addN53 (a b : Nat) : Nat := satn53 (a + b)

/- source: runtime/rs/rt.rs
pub fn sub_n53(a: u64, b: u64) -> u64 {
    a.saturating_sub(b).min(MAX53)
}
-/
def subN53 (a b : Nat) : Nat := hostMin (u64SaturatingSub a b) MAX53

/- source: runtime/rs/rt.rs
pub fn mul_n53(a: u64, b: u64) -> u64 {
    satn53(a as u128 * b as u128)
}
-/
def mulN53 (a b : Nat) : Nat := satn53 (a * b)

/- source: runtime/rs/rt.rs
pub fn div_n53(a: u64, b: u64) -> u64 {
    a.checked_div(b).unwrap_or(0).min(MAX53)
}
-/
def divN53 (a b : Nat) : Nat := hostMin ((u64CheckedDiv a b).getD 0) MAX53

/- source: runtime/rs/rt.rs
pub fn mod_n53(a: u64, b: u64) -> u64 {
    a.checked_rem(b).unwrap_or(a).min(MAX53)
}
-/
def modN53 (a b : Nat) : Nat := hostMin ((u64CheckedRem a b).getD a) MAX53

/- source: runtime/rs/rt.rs
pub fn add_i53(a: i64, b: i64) -> i64 {
    sat53(a as i128 + b as i128)
}
-/
def addI53 (a b : Int) : Int := sat53 (a + b)

/- source: runtime/rs/rt.rs
pub fn sub_i53(a: i64, b: i64) -> i64 {
    sat53(a as i128 - b as i128)
}
-/
def subI53 (a b : Int) : Int := sat53 (a - b)

/- source: runtime/rs/rt.rs
pub fn mul_i53(a: i64, b: i64) -> i64 {
    sat53(a as i128 * b as i128)
}
-/
def mulI53 (a b : Int) : Int := sat53 (a * b)

/- source: runtime/rs/rt.rs
pub fn neg_i53(a: i64) -> i64 {
    sat53(-(a as i128))
}
-/
def negI53 (a : Int) : Int := sat53 (-a)

/- source: runtime/rs/rt.rs
pub fn div_i53(a: i64, b: i64) -> i64 {
    if b == 0 { 0 } else { sat53((a as i128).div_euclid(b as i128)) }
}
-/
def divI53 (a b : Int) : Int := if b = 0 then 0 else sat53 (i128DivEuclid a b)

/- source: runtime/rs/rt.rs
pub fn mod_i53(a: i64, b: i64) -> i64 {
    if b == 0 { sat53(a as i128) } else { sat53((a as i128).rem_euclid(b as i128)) }
}
-/
def modI53 (a b : Int) : Int := if b = 0 then sat53 a else sat53 (i128RemEuclid a b)

/- source: runtime/rs/rt.rs
pub fn n53_to_i53(a: u64) -> i64 {
    a.min(MAX53) as i64
}
-/
def n53ToI53 (a : Nat) : Int := (hostMin a MAX53 : Nat)

/- source: runtime/rs/rt.rs
pub fn i53_to_n53(a: i64) -> u64 {
    (a.max(0) as u64).min(MAX53)
}
-/
def i53ToN53 (a : Int) : Nat := hostMin (max a 0).toNat MAX53

theorem sat53_eq (x : Int) : sat53 x = Leanto.Int53.clamp x := by
  unfold sat53 hostClamp Leanto.Int53.clamp MAX53 Leanto.max53
  simp only [Int.min_def, Int.max_def]
  repeat' split
  all_goals omega

theorem satn53_eq (x : Nat) : satn53 x = Nat.min x Leanto.max53 := by
  unfold satn53 hostMin MAX53 Leanto.max53
  simp only [Nat.min_def]

theorem n53OfNat_correct {n : N} (hn : n.Ok) :
    n53OfNat n = (Leanto.Nat53.ofNat n.val).val := by
  rw [Leanto.Nat53.val_ofNat]
  have h := N.toU64_spec hn
  unfold n53OfNat
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1]; simp only [Option.map_some, Option.getD_some]
    unfold hostMin MAX53 Leanto.max53; simp only [Nat.min_def]
  · rw [h1]; simp only [Option.map_none, Option.getD_none]
    unfold MAX53 Leanto.max53; simp only [Nat.min_def]
    have : 2 ^ 64 ≤ n.val := h2
    split <;> omega

theorem i53OfInt_correct {n : Z} (hn : n.Ok) :
    i53OfInt n = (Leanto.Int53.ofInt n.val).val := by
  rw [Leanto.Int53.val_ofInt, ← sat53_eq]
  unfold i53OfInt
  cases n with
  | small v => rfl
  | big b =>
    have hb : ¬ I64 b := hn
    simp only [I64] at hb
    simp only [Z.toI64, Z.toBig, Z.val]
    unfold sat53 hostClamp MAX53
    repeat' split
    all_goals omega

theorem addN53_correct (a b : Leanto.Nat53) : addN53 a.val b.val = (a + b).val := by
  unfold addN53; rw [satn53_eq, Leanto.Nat53.val_add]

theorem subN53_correct (a b : Leanto.Nat53) : subN53 a.val b.val = (a - b).val := by
  have := a.le
  unfold subN53 hostMin u64SaturatingSub MAX53
  rw [Leanto.Nat53.val_sub]
  unfold Leanto.max53 at this
  split <;> omega

theorem mulN53_correct (a b : Leanto.Nat53) : mulN53 a.val b.val = (a * b).val := by
  unfold mulN53; rw [satn53_eq, Leanto.Nat53.val_mul]

theorem divN53_correct (a b : Leanto.Nat53) : divN53 a.val b.val = (a / b).val := by
  have := a.le
  rw [Leanto.Nat53.val_div]
  unfold divN53 hostMin u64CheckedDiv MAX53
  unfold Leanto.max53 at this
  by_cases hb : b.val = 0
  · simp [hb]
  · have : a.val / b.val ≤ a.val := Nat.div_le_self _ _
    simp [hb]; first | omega | (split <;> omega)

theorem modN53_correct (a b : Leanto.Nat53) : modN53 a.val b.val = (a % b).val := by
  have := a.le
  rw [Leanto.Nat53.val_mod]
  unfold modN53 hostMin u64CheckedRem MAX53
  unfold Leanto.max53 at this
  by_cases hb : b.val = 0
  · simp [hb]; first | omega | (split <;> omega)
  · have : a.val % b.val ≤ a.val := Nat.mod_le _ _
    simp [hb]; first | omega | (split <;> omega)

theorem addI53_correct (a b : Leanto.Int53) : addI53 a.val b.val = (a + b).val := by
  unfold addI53; rw [sat53_eq, Leanto.Int53.val_add]
theorem subI53_correct (a b : Leanto.Int53) : subI53 a.val b.val = (a - b).val := by
  unfold subI53; rw [sat53_eq, Leanto.Int53.val_sub]
theorem mulI53_correct (a b : Leanto.Int53) : mulI53 a.val b.val = (a * b).val := by
  unfold mulI53; rw [sat53_eq, Leanto.Int53.val_mul]

theorem negI53_correct (a : Leanto.Int53) : negI53 a.val = (-a).val := by
  have := a.le
  unfold negI53; rw [sat53_eq, Leanto.Int53.val_neg]
  exact (Leanto.Int53.clamp_of_le (by simpa using this))

theorem divI53_correct (a b : Leanto.Int53) : divI53 a.val b.val = (a / b).val := by
  rw [Leanto.Int53.val_div]
  unfold divI53 i128DivEuclid
  by_cases hb : b.val = 0
  · rw [if_pos hb, hb, Int.ediv_zero]
    unfold Leanto.Int53.clamp; unfold Leanto.max53; omega
  · rw [if_neg hb, sat53_eq]

theorem modI53_correct (a b : Leanto.Int53) : modI53 a.val b.val = (a % b).val := by
  rw [Leanto.Int53.val_mod]
  unfold modI53 i128RemEuclid
  by_cases hb : b.val = 0
  · rw [if_pos hb, sat53_eq, hb, Int.emod_zero]
  · rw [if_neg hb, sat53_eq]

theorem n53ToI53_correct (a : Leanto.Nat53) : n53ToI53 a.val = (Leanto.Nat53.toInt53 a).val := by
  have := a.le
  unfold n53ToI53 hostMin MAX53; unfold Leanto.max53 at this
  show _ = (a.val : Int)
  split <;> omega

theorem i53ToN53_correct (a : Leanto.Int53) : i53ToN53 a.val = (Leanto.Int53.toNat53 a).val := by
  have := a.le
  unfold i53ToN53 hostMin MAX53; unfold Leanto.max53 at this
  show _ = a.val.toNat
  split <;> omega


/-! ## List (`VecDeque` behind an `Arc`)

`List<T>` is a `VecDeque<T>`; `Arc::make_mut` copies it when shared, so every
method is a function on the sequence. The model is Lean's `List T` and the
`VecDeque`/iterator operations are the H-vec clauses below. The length of a
`VecDeque` is at most `isize::MAX` (H-len), so every theorem that converts a
length or an index takes `hlen : xs.length < 2^63`. -/

/-- `usize::MAX` on the 64-bit target. -/
def USIZE_MAX : Nat := 2 ^ 64 - 1

-- model: std `VecDeque::len`, `push_back`, `push_front`, `pop_back`, `front`, `back`, `get`, `truncate`, `drain(..i)`, `remove`, `IndexMut`, `swap`, `swap_remove_back`: the sequence operations of the same names; `len` is at most `isize::MAX` (H-len).
def vdLen {α : Type} (xs : List α) : Nat := xs.length
def vdPushBack {α : Type} (xs : List α) (x : α) : List α := xs ++ [x]
def vdPushFront {α : Type} (xs : List α) (x : α) : List α := x :: xs
def vdPopBack {α : Type} (xs : List α) : List α := xs.dropLast
def vdFront {α : Type} (xs : List α) : Option α := xs.head?
def vdBack {α : Type} (xs : List α) : Option α := xs.getLast?
def vdGet {α : Type} (xs : List α) (i : Nat) : Option α := xs[i]?
def vdTruncate {α : Type} (xs : List α) (n : Nat) : List α := xs.take n
def vdDrainTo {α : Type} (xs : List α) (i : Nat) : List α := xs.drop i
def vdRemove {α : Type} (xs : List α) (i : Nat) : List α := xs.eraseIdx i
def vdSetAt {α : Type} (xs : List α) (i : Nat) (v : α) : List α := xs.set i v
def vdSwap {α : Type} [Inhabited α] (xs : List α) (i j : Nat) : List α :=
  (xs.set i (xs.getD j default)).set j (xs.getD i default)
/-- `swap_remove_back(i)`: remove element `i` and put the last one in its place. -/
def vdSwapRemoveBack {α : Type} [Inhabited α] (xs : List α) (i : Nat) : Option (α × List α) :=
  if i < xs.length then some (xs.getD i default, (xs.set i (xs.getD (xs.length - 1) default)).dropLast) else none
-- model: std `Iterator` adapters `map`, `filter`, `filter_map`, `fold`, `any`, `all`, `find`, `zip`, `enumerate`, `skip`, `take`, `rev`, `partition`, `sum`, `repeat_n`, and `Range`: the sequence operations of the same names, left to right.
def itSkipTake {α : Type} (xs : List α) (s n : Nat) : List α := (xs.drop s).take n

/-- `.to_usize().unwrap_or(usize::MAX)`. -/
def usizeOrMax (n : N) : Nat := (n.toUsize).getD USIZE_MAX

theorem usizeOrMax_spec {n : N} (hn : n.Ok) :
    (n.val < 2 ^ 64 → usizeOrMax n = n.val) ∧ (2 ^ 64 ≤ n.val → usizeOrMax n = USIZE_MAX) := by
  have h := N.toUsize_spec hn
  unfold usizeOrMax
  exact ⟨fun h1 => by rw [h.1 h1]; rfl, fun h1 => by rw [h.2 h1]; rfl⟩

theorem usizeOrMax_take {α : Type} {n : N} (hn : n.Ok) (xs : List α) (hlen : xs.length < 2 ^ 63) :
    xs.take (usizeOrMax n) = xs.take n.val ∧ xs.drop (usizeOrMax n) = xs.drop n.val := by
  have h := usizeOrMax_spec hn
  by_cases h1 : n.val < 2 ^ 64
  · rw [h.1 h1]; exact ⟨rfl, rfl⟩
  · rw [h.2 (by omega)]
    unfold USIZE_MAX
    refine ⟨?_, ?_⟩
    · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
    · rw [List.drop_of_length_le (by omega), List.drop_of_length_le (by omega)]

variable {α β γ : Type}

/- source: runtime/rs/rt.rs
    pub fn length(&self) -> Nat {
        Nat::from_usize(self.0.len())
    }
-/
def listLength (xs : List α) : N := .small (vdLen xs)

theorem listLength_spec (xs : List α) (hlen : xs.length < 2 ^ 63) :
    (listLength xs).Ok ∧ (listLength xs).val = xs.length :=
  ⟨by show xs.length < 2 ^ 64; omega, rfl⟩

/- source: runtime/rs/rt.rs
    pub fn cons(head: T, mut tail: List<T>) -> List<T> {
        tail.make_mut().push_front(head);
        tail
    }
-/
def listCons (head : α) (tail : List α) : List α := vdPushFront tail head

/- source: runtime/rs/rt.rs
    pub fn push(mut self, x: T) -> List<T> {
        self.make_mut().push_back(x);
        self
    }
-/
def listPush (self : List α) (x : α) : List α := vdPushBack self x

/- source: runtime/rs/rt.rs
    pub fn pop(mut self) -> List<T> {
        self.make_mut().pop_back();
        self
    }
-/
def listPop (self : List α) : List α := vdPopBack self

/- source: runtime/rs/rt.rs
    pub fn take_last(&mut self) -> T {
        self.make_mut().pop_back().unwrap()
    }
-/
/-- `none` is the `unwrap` panic on an empty list; otherwise the element and the rest. -/
def listTakeLast (self : List α) : Option (α × List α) :=
  (vdBack self).map (fun x => (x, vdPopBack self))

/- source: runtime/rs/rt.rs
    pub fn append(mut self, ys: List<T>) -> List<T> {
        if self.is_empty() {
            return ys;
        }
        self.make_mut().extend(ys);
        self
    }
-/
def listAppend (self ys : List α) : List α :=
  if self.isEmpty then ys else self ++ ys

/- source: runtime/rs/rt.rs
    pub fn reverse(mut self) -> List<T> {
        let v = self.make_mut();
        v.make_contiguous().reverse();
        self
    }
-/
def listReverse (self : List α) : List α := self.reverse

theorem listCons_correct (h : α) (t : List α) : listCons h t = h :: t := rfl
theorem listPush_correct (xs : List α) (x : α) : listPush xs x = xs ++ [x] := rfl
theorem listPop_correct (xs : List α) : listPop xs = xs.dropLast := rfl
theorem listTakeLast_correct (xs : List α) :
    listTakeLast xs = xs.getLast?.map (fun x => (x, xs.dropLast)) := rfl
theorem listAppend_correct (xs ys : List α) : listAppend xs ys = xs ++ ys := by
  unfold listAppend; split
  · rename_i h; rw [List.isEmpty_iff.mp h]; rfl
  · rfl
theorem listReverse_correct (xs : List α) : listReverse xs = xs.reverse := rfl

/- source: runtime/rs/rt.rs
    pub fn map<U>(self, f: impl FnMut(T) -> U) -> List<U> {
        self.into_iter().map(f).collect()
    }
-/
def listMap (self : List α) (f : α → β) : List β := self.map f

/- source: runtime/rs/rt.rs
    pub fn filter(self, mut p: impl FnMut(&T) -> bool) -> List<T> {
        self.into_iter().filter(|x| p(x)).collect()
    }
-/
def listFilter (self : List α) (p : α → Bool) : List α := self.filter p

/- source: runtime/rs/rt.rs
    pub fn filter_map<U>(self, f: impl FnMut(T) -> Option<U>) -> List<U> {
        self.into_iter().filter_map(f).collect()
    }
-/
def listFilterMap (self : List α) (f : α → Option β) : List β := self.filterMap f

/- source: runtime/rs/rt.rs
    pub fn fold<B>(self, init: B, f: impl FnMut(B, T) -> B) -> B {
        self.into_iter().fold(init, f)
    }
-/
def listFold (self : List α) (init : β) (f : β → α → β) : β := self.foldl f init

/- source: runtime/rs/rt.rs
    pub fn any(&self, p: impl FnMut(&T) -> bool) -> bool {
        self.iter().any(p)
    }
-/
def listAny (self : List α) (p : α → Bool) : Bool := self.any p

/- source: runtime/rs/rt.rs
    pub fn all(&self, p: impl FnMut(&T) -> bool) -> bool {
        self.iter().all(p)
    }
-/
def listAll (self : List α) (p : α → Bool) : Bool := self.all p

/- source: runtime/rs/rt.rs
    pub fn find(&self, mut p: impl FnMut(&T) -> bool) -> Option<T> {
        self.iter().find(|x| p(x)).cloned()
    }
-/
def listFind (self : List α) (p : α → Bool) : Option α := self.find? p

/- source: runtime/rs/rt.rs
    pub fn partition(self, mut p: impl FnMut(&T) -> bool) -> (List<T>, List<T>) {
        let (yes, no): (Vec<T>, Vec<T>) = self.into_iter().partition(|x| p(x));
        (List::from(yes), List::from(no))
    }
-/
def listPartition (self : List α) (p : α → Bool) : List α × List α := self.partition p

/- source: runtime/rs/rt.rs
    pub fn zip<U: Clone>(self, ys: List<U>) -> List<(T, U)> {
        self.into_iter().zip(ys).collect()
    }
-/
def listZip (self : List α) (ys : List β) : List (α × β) := self.zip ys

/- source: runtime/rs/rt.rs
    pub fn foldr<B>(self, init: B, mut f: impl FnMut(T, B) -> B) -> B {
        let xs: Vec<T> = self.into_iter().collect();
        xs.into_iter().rev().fold(init, |acc, x| f(x, acc))
    }
-/
def listFoldr (self : List α) (init : β) (f : α → β → β) : β :=
  self.reverse.foldl (fun acc x => f x acc) init

/- source: runtime/rs/rt.rs
    pub fn zip_with<U: Clone, V>(self, ys: List<U>, mut f: impl FnMut(T, U) -> V) -> List<V> {
        self.into_iter().zip(ys).map(|(x, y)| f(x, y)).collect()
    }
-/
def listZipWith (self : List α) (ys : List β) (f : α → β → γ) : List γ :=
  (self.zip ys).map (fun (x, y) => f x y)

theorem listMap_correct (xs : List α) (f : α → β) : listMap xs f = xs.map f := rfl
theorem listFilter_correct (xs : List α) (p : α → Bool) : listFilter xs p = xs.filter p := rfl
theorem listFilterMap_correct (xs : List α) (f : α → Option β) : listFilterMap xs f = xs.filterMap f := rfl
theorem listFold_correct (xs : List α) (i : β) (f : β → α → β) : listFold xs i f = xs.foldl f i := rfl
theorem listAny_correct (xs : List α) (p : α → Bool) : listAny xs p = xs.any p := rfl
theorem listAll_correct (xs : List α) (p : α → Bool) : listAll xs p = xs.all p := rfl
theorem listFind_correct (xs : List α) (p : α → Bool) : listFind xs p = xs.find? p := rfl
theorem listPartition_correct (xs : List α) (p : α → Bool) :
    listPartition xs p = (xs.filter p, xs.filter (fun x => !p x)) := by
  unfold listPartition; rw [List.partition_eq_filter_filter]; rfl
theorem listZip_correct (xs : List α) (ys : List β) : listZip xs ys = xs.zip ys := rfl
theorem listFoldr_correct (xs : List α) (i : β) (f : α → β → β) : listFoldr xs i f = xs.foldr f i := by
  unfold listFoldr; rw [List.foldr_eq_foldl_reverse]
theorem listZipWith_correct (xs : List α) (ys : List β) (f : α → β → γ) :
    listZipWith xs ys f = List.zipWith f xs ys := by
  unfold listZipWith
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih => cases ys with
    | nil => rfl
    | cons y ys => simp only [List.zip_cons_cons, List.map_cons, List.zipWith_cons_cons, ih]


/-! ### Indexing and slicing: `Nat` positions against `usize` -/

/- source: runtime/rs/rt.rs
    pub fn head(&self) -> Option<T> {
        self.front().cloned()
    }
-/
def listHead (self : List α) : Option α := vdFront self

/- source: runtime/rs/rt.rs
    pub fn last(&self) -> Option<T> {
        self.back().cloned()
    }
-/
def listLast (self : List α) : Option α := vdBack self

/- source: runtime/rs/rt.rs
    pub fn head_d(&self, d: T) -> T {
        self.head().unwrap_or(d)
    }
-/
def listHeadD (self : List α) (d : α) : α := (listHead self).getD d

theorem listHead_correct (xs : List α) : listHead xs = xs.head? := rfl
theorem listLast_correct (xs : List α) : listLast xs = xs.getLast? := rfl
theorem listHeadD_correct (xs : List α) (d : α) : listHeadD xs d = xs.headD d := by
  unfold listHeadD listHead vdFront; cases xs <;> rfl

/- source: runtime/rs/rt.rs
    pub fn get_nat(&self, i: &Nat) -> Option<T> {
        i.to_usize().and_then(|i| self.get(i)).cloned()
    }
-/
def listGetNat (self : List α) (i : N) : Option α := (i.toUsize).bind (fun i => vdGet self i)

/- source: runtime/rs/rt.rs
    pub fn get_d(&self, i: &Nat, d: T) -> T {
        self.get_nat(i).unwrap_or(d)
    }
-/
def listGetD (self : List α) (i : N) (d : α) : α := (listGetNat self i).getD d

/- source: runtime/rs/rt.rs
    pub fn at(&self, i: &Nat) -> T {
        self.get_nat(i).expect("leanto: index in range")
    }
-/
/-- `none` is the `expect` panic. -/
def listAt (self : List α) (i : N) : Option α := listGetNat self i

theorem listGetNat_correct {i : N} (hi : i.Ok) (xs : List α) (hlen : xs.length < 2 ^ 63) :
    listGetNat xs i = xs[i.val]? := by
  have h := N.toUsize_spec hi
  unfold listGetNat
  by_cases h1 : i.val < 2 ^ 64
  · rw [h.1 h1]; rfl
  · rw [h.2 (by omega)]
    simp only [Option.bind_none]
    symm
    exact List.getElem?_eq_none (by omega)

theorem listGetD_correct {i : N} (hi : i.Ok) (xs : List α) (d : α) (hlen : xs.length < 2 ^ 63) :
    listGetD xs i d = xs.getD i.val d := by
  unfold listGetD; rw [listGetNat_correct hi xs hlen, List.getD_eq_getElem?_getD]

/- source: runtime/rs/rt.rs
    pub fn take(self, n: &Nat) -> List<T> {
        let n = n.to_usize().unwrap_or(usize::MAX);
        if n >= self.len() {
            return self;
        }
        let mut v = self.into_deque();
        v.truncate(n);
        List::wrap(v)
    }
-/
def listTake (self : List α) (n : N) : List α :=
  let n := usizeOrMax n
  if n ≥ vdLen self then self else vdTruncate self n

/- source: runtime/rs/rt.rs
    pub fn skip(self, i: usize) -> List<T> {
        if i == 0 {
            return self;
        }
        if i >= self.len() {
            return List::new();
        }
        let mut v = self.into_deque();
        v.drain(..i);
        List::wrap(v)
    }
-/
def listSkip (self : List α) (i : Nat) : List α :=
  if i = 0 then self
  else if i ≥ vdLen self then []
  else vdDrainTo self i

/- source: runtime/rs/rt.rs
    pub fn drop(self, n: &Nat) -> List<T> {
        self.skip(n.to_usize().unwrap_or(usize::MAX))
    }
-/
def listDrop (self : List α) (n : N) : List α := listSkip self (usizeOrMax n)

theorem listTake_correct {n : N} (hn : n.Ok) (xs : List α) (hlen : xs.length < 2 ^ 63) :
    listTake xs n = xs.take n.val := by
  have := (usizeOrMax_take hn xs hlen).1
  unfold listTake vdLen vdTruncate
  dsimp only
  split
  · rename_i h; rw [← this, List.take_of_length_le h]
  · rw [this]

theorem listSkip_correct (xs : List α) (i : Nat) : listSkip xs i = xs.drop i := by
  unfold listSkip vdLen vdDrainTo
  split
  · rename_i h; subst h; rfl
  · split
    · rename_i h h2; exact (List.drop_of_length_le h2).symm
    · rfl

theorem listDrop_correct {n : N} (hn : n.Ok) (xs : List α) (hlen : xs.length < 2 ^ 63) :
    listDrop xs n = xs.drop n.val := by
  unfold listDrop; rw [listSkip_correct, (usizeOrMax_take hn xs hlen).2]

/- source: runtime/rs/rt.rs
fn range_of(len: usize, start: &Nat, stop: &Nat) -> std::ops::Range<usize> {
    let stop = stop.to_usize().unwrap_or(usize::MAX).min(len);
    let start = start.to_usize().unwrap_or(usize::MAX).min(stop);
    start..stop
}
-/
/-- A range as (start, end). -/
def rangeOf (len : Nat) (start stop : N) : Nat × Nat :=
  let stop := hostMin (usizeOrMax stop) len
  let start := hostMin (usizeOrMax start) stop
  (start, stop)

/- source: runtime/rs/rt.rs
    pub fn extract(self, start: &Nat, stop: &Nat) -> List<T> {
        let r = range_of(self.len(), start, stop);
        if r.start == 0 && r.end == self.len() {
            return self;
        }
        self.iter().skip(r.start).take(r.len()).cloned().collect()
    }
-/
def listExtract (self : List α) (start stop : N) : List α :=
  let r := rangeOf (vdLen self) start stop
  if r.1 = 0 ∧ r.2 = vdLen self then self
  else itSkipTake self r.1 (r.2 - r.1)

theorem usizeOrMax_eq {n : N} (hn : n.Ok) :
    usizeOrMax n = if n.val < 2 ^ 64 then n.val else USIZE_MAX := by
  have h := usizeOrMax_spec hn
  by_cases h1 : n.val < 2 ^ 64
  · rw [if_pos h1, h.1 h1]
  · rw [if_neg h1, h.2 (by omega)]

theorem slice_eq (xs : List α) (L sv tv : Nat) (hL : xs.length = L) :
    (xs.drop (min sv (min tv L))).take (min tv L - min sv (min tv L)) = (xs.drop sv).take (tv - sv) := by
  by_cases hs : sv ≤ min tv L
  · have e1 : min sv (min tv L) = sv := by omega
    rw [e1]
    by_cases htl : tv ≤ L
    · have : min tv L = tv := by omega
      rw [this]
    · have : min tv L = L := by omega
      rw [this, List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp; omega)]
  · have e1 : min sv (min tv L) = min tv L := by omega
    rw [e1, Nat.sub_self, List.take_zero]
    by_cases htl : tv ≤ L
    · have : tv - sv = 0 := by omega
      rw [this, List.take_zero]
    · rw [List.drop_of_length_le (by omega)]; simp

theorem hostMin_usz {n : N} (hn : n.Ok) (L : Nat) (hL : L < 2 ^ 63) :
    hostMin (usizeOrMax n) L = min n.val L := by
  rw [usizeOrMax_eq hn]; unfold hostMin USIZE_MAX
  split <;> split <;> omega

/-- `Array.extract xs start stop`, as lists: `(xs.drop start).take (stop - start)`. -/
theorem listExtract_correct {start stop : N} (h1 : start.Ok) (h2 : stop.Ok) (xs : List α)
    (hlen : xs.length < 2 ^ 63) :
    listExtract xs start stop = (xs.drop start.val).take (stop.val - start.val) := by
  unfold listExtract rangeOf vdLen itSkipTake
  dsimp only
  have e2 := hostMin_usz h2 xs.length hlen
  have e1 := hostMin_usz h1 (min stop.val xs.length) (by omega)
  rw [e2, e1]
  rw [← slice_eq xs xs.length start.val stop.val rfl]
  split
  · rename_i h
    rw [h.1, h.2, List.drop_zero, Nat.sub_zero, List.take_of_length_le (by omega)]
  · rfl


/-- `i.to_usize().filter(|i| *i < len)`. -/
def idxBelow (len : Nat) (i : N) : Option Nat := (i.toUsize).filter (fun i => i < len)

theorem idxBelow_spec {i : N} (hi : i.Ok) (len : Nat) (hlen : len < 2 ^ 63) :
    (idxBelow len i = some i.val ∧ i.val < len) ∨ (idxBelow len i = none ∧ len ≤ i.val) := by
  have h := N.toUsize_spec hi
  unfold idxBelow
  by_cases h1 : i.val < 2 ^ 64
  · rw [h.1 h1]
    by_cases h2 : i.val < len
    · left; exact ⟨by simp [h2], h2⟩
    · right; exact ⟨by simp; omega, by omega⟩
  · rw [h.2 (by omega)]; right; exact ⟨rfl, by omega⟩

/- source: runtime/rs/rt.rs
    pub fn erase_idx(mut self, i: &Nat) -> List<T> {
        if let Some(i) = i.to_usize().filter(|i| *i < self.len()) {
            self.make_mut().remove(i);
        }
        self
    }
-/
def listEraseIdx (self : List α) (i : N) : List α :=
  match idxBelow (vdLen self) i with
  | some i => vdRemove self i
  | none => self

/- source: runtime/rs/rt.rs
    pub fn erase_idx_bang(self, i: &Nat) -> List<T> {
        match i.to_usize().filter(|i| *i < self.len()) {
            Some(_) => self.erase_idx(i),
            None => List::new(),
        }
    }
-/
def listEraseIdxBang (self : List α) (i : N) : List α :=
  match idxBelow (vdLen self) i with
  | some _ => listEraseIdx self i
  | none => []

/- source: runtime/rs/rt.rs
    pub fn set(mut self, i: &Nat, v: T) -> List<T> {
        if let Some(i) = i.to_usize().filter(|i| *i < self.len()) {
            self.make_mut()[i] = v;
        }
        self
    }
-/
def listSet (self : List α) (i : N) (v : α) : List α :=
  match idxBelow (vdLen self) i with
  | some i => vdSetAt self i v
  | none => self

theorem listEraseIdx_correct {i : N} (hi : i.Ok) (xs : List α) (hlen : xs.length < 2 ^ 63) :
    listEraseIdx xs i = xs.eraseIdx i.val := by
  unfold listEraseIdx vdLen
  rcases idxBelow_spec hi xs.length hlen with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1]; rfl
  · rw [h1]; exact (List.eraseIdx_of_length_le h2).symm

/-- `Array.eraseIdx!`: out of range gives the empty array (Lean's `default`). -/
theorem listEraseIdxBang_correct {i : N} (hi : i.Ok) (xs : List α) (hlen : xs.length < 2 ^ 63) :
    listEraseIdxBang xs i = if i.val < xs.length then xs.eraseIdx i.val else [] := by
  unfold listEraseIdxBang vdLen
  rcases idxBelow_spec hi xs.length hlen with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, if_pos h2]; exact listEraseIdx_correct hi xs hlen
  · rw [h1, if_neg (by omega)]

/-- `Array.set!`: out of range leaves the array unchanged. -/
theorem listSet_correct {i : N} (hi : i.Ok) (xs : List α) (v : α) (hlen : xs.length < 2 ^ 63) :
    listSet xs i v = xs.set i.val v := by
  unfold listSet vdLen
  rcases idxBelow_spec hi xs.length hlen with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1]; rfl
  · rw [h1]; exact (List.set_eq_of_length_le h2).symm

/- source: runtime/rs/rt.rs
    pub fn modify(mut self, i: &Nat, f: impl FnOnce(T) -> T) -> List<T> {
        if let Some(i) = i.to_usize().filter(|i| *i < self.len()) {
            // take the element out (the last one fills its slot), so that
            // `f` gets it unshared when this list is: cloning it instead
            // would make `f` copy it to update it
            let v = self.make_mut();
            let x = v.swap_remove_back(i).expect("i < len");
            v.push_back(f(x));
            let last = v.len() - 1;
            v.swap(i, last);
        }
        self
    }
-/
def listModify [Inhabited α] (self : List α) (i : N) (f : α → α) : List α :=
  match idxBelow (vdLen self) i with
  | some i =>
    match vdSwapRemoveBack self i with
    | some (x, v) =>
      let v := vdPushBack v (f x)
      let last := vdLen v - 1
      vdSwap v i last
    | none => self
  | none => self

theorem modify_core [Inhabited α] (xs : List α) (i : Nat) (hi : i < xs.length) (fx : α) :
    vdSwap (((xs.set i (xs.getD (xs.length - 1) default)).dropLast) ++ [fx]) i
      (((xs.set i (xs.getD (xs.length - 1) default)).dropLast ++ [fx]).length - 1) = xs.set i fx := by
  apply List.ext_getElem?
  intro j
  unfold vdSwap
  have hl : ((xs.set i (xs.getD (xs.length - 1) default)).dropLast ++ [fx]).length = xs.length := by
    simp; omega
  rw [hl]
  simp only [List.getElem?_set, List.getD_eq_getElem?_getD, List.getElem?_append, List.getElem?_dropLast,
    List.length_dropLast, List.length_set]
  have hn : 0 < xs.length := by omega
  by_cases h1 : xs.length - 1 = j <;> by_cases h2 : i = j <;> by_cases h3 : i < xs.length - 1 <;>
    by_cases h4 : j < xs.length - 1 <;> by_cases h5 : j < xs.length <;> by_cases h6 : i < j <;>
    simp [h1, h2, h3, h4, h5, h6, hl, hi, List.getElem?_eq_none_iff, List.getElem?_cons] <;> (try omega)

theorem listModify_correct [Inhabited α] {i : N} (hi : i.Ok) (xs : List α) (f : α → α)
    (hlen : xs.length < 2 ^ 63) :
    listModify xs i f = if h : i.val < xs.length then xs.set i.val (f xs[i.val]) else xs := by
  unfold listModify vdLen
  rcases idxBelow_spec hi xs.length hlen with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, dif_pos h2]
    dsimp only
    unfold vdSwapRemoveBack
    rw [if_pos h2]
    dsimp only
    have hg : xs.getD i.val default = xs[i.val] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]; rfl
    rw [hg]
    exact modify_core xs i.val h2 _
  · rw [h1, dif_neg (by omega)]


/-! ### Range forms, `replicate`, `range`, `sum`, indices -/

/-- The elements `range_of` selects: `skip(r.start).take(r.len())`. -/
def listRangeSlice (self : List α) (start stop : N) : List α :=
  let r := rangeOf (vdLen self) start stop
  itSkipTake self r.1 (r.2 - r.1)

theorem listRangeSlice_correct {start stop : N} (h1 : start.Ok) (h2 : stop.Ok) (xs : List α)
    (hlen : xs.length < 2 ^ 63) :
    listRangeSlice xs start stop = (xs.drop start.val).take (stop.val - start.val) := by
  unfold listRangeSlice rangeOf vdLen itSkipTake
  dsimp only
  have e2 := hostMin_usz h2 xs.length hlen
  have e1 := hostMin_usz h1 (min stop.val xs.length) (by omega)
  rw [e2, e1, ← slice_eq xs xs.length start.val stop.val rfl]

/- source: runtime/rs/rt.rs
    pub fn fold_range<B>(self, init: B, f: impl FnMut(B, T) -> B, start: &Nat, stop: &Nat) -> B {
        let r = range_of(self.len(), start, stop);
        self.into_iter().skip(r.start).take(r.len()).fold(init, f)
    }
-/
def listFoldRange (self : List α) (init : β) (f : β → α → β) (start stop : N) : β :=
  (listRangeSlice self start stop).foldl f init

/- source: runtime/rs/rt.rs
    pub fn any_range(&self, p: impl FnMut(&T) -> bool, start: &Nat, stop: &Nat) -> bool {
        let r = range_of(self.len(), start, stop);
        self.range(r).any(p)
    }
-/
def listAnyRange (self : List α) (p : α → Bool) (start stop : N) : Bool :=
  (listRangeSlice self start stop).any p

/- source: runtime/rs/rt.rs
    pub fn all_range(&self, p: impl FnMut(&T) -> bool, start: &Nat, stop: &Nat) -> bool {
        let r = range_of(self.len(), start, stop);
        self.range(r).all(p)
    }
-/
def listAllRange (self : List α) (p : α → Bool) (start stop : N) : Bool :=
  (listRangeSlice self start stop).all p

/- source: runtime/rs/rt.rs
    pub fn filter_range(self, mut p: impl FnMut(&T) -> bool, start: &Nat, stop: &Nat) -> List<T> {
        let r = range_of(self.len(), start, stop);
        self.range(r).filter(|x| p(x)).cloned().collect()
    }
-/
def listFilterRange (self : List α) (p : α → Bool) (start stop : N) : List α :=
  (listRangeSlice self start stop).filter p

/-- `Array.foldl f init xs start stop`, `Array.any`, `Array.all`, `Array.filter`: each over
the elements from `start` to `stop` (clamped to the size). -/
theorem listFoldRange_correct {start stop : N} (h1 : start.Ok) (h2 : stop.Ok) (xs : List α)
    (hlen : xs.length < 2 ^ 63) (init : β) (f : β → α → β) :
    listFoldRange xs init f start stop = ((xs.drop start.val).take (stop.val - start.val)).foldl f init := by
  unfold listFoldRange; rw [listRangeSlice_correct h1 h2 xs hlen]
theorem listAnyRange_correct {start stop : N} (h1 : start.Ok) (h2 : stop.Ok) (xs : List α)
    (hlen : xs.length < 2 ^ 63) (p : α → Bool) :
    listAnyRange xs p start stop = ((xs.drop start.val).take (stop.val - start.val)).any p := by
  unfold listAnyRange; rw [listRangeSlice_correct h1 h2 xs hlen]
theorem listAllRange_correct {start stop : N} (h1 : start.Ok) (h2 : stop.Ok) (xs : List α)
    (hlen : xs.length < 2 ^ 63) (p : α → Bool) :
    listAllRange xs p start stop = ((xs.drop start.val).take (stop.val - start.val)).all p := by
  unfold listAllRange; rw [listRangeSlice_correct h1 h2 xs hlen]
theorem listFilterRange_correct {start stop : N} (h1 : start.Ok) (h2 : stop.Ok) (xs : List α)
    (hlen : xs.length < 2 ^ 63) (p : α → Bool) :
    listFilterRange xs p start stop = ((xs.drop start.val).take (stop.val - start.val)).filter p := by
  unfold listFilterRange; rw [listRangeSlice_correct h1 h2 xs hlen]

/- source: runtime/rs/rt.rs
    pub fn replicate(n: &Nat, a: T) -> List<T> {
        let n = n.to_usize().expect("leanto: length out of range");
        List::wrap(std::iter::repeat_n(a, n).collect())
    }
-/
/-- `none` is the `expect` panic (a length that is not a `usize`). -/
def listReplicate (n : N) (a : α) : Option (List α) :=
  (n.toUsize).map (fun n => List.replicate n a)

theorem listReplicate_correct {n : N} (hn : n.Ok) (a : α) :
    (n.val < 2 ^ 64 → listReplicate n a = some (List.replicate n.val a)) ∧
    (2 ^ 64 ≤ n.val → listReplicate n a = none) := by
  have h := N.toUsize_spec hn
  exact ⟨fun h1 => by unfold listReplicate; rw [h.1 h1]; rfl,
         fun h1 => by unfold listReplicate; rw [h.2 h1]; rfl⟩

/- source: runtime/rs/rt.rs
    pub fn range(n: &Nat) -> List<Nat> {
        let n = n.to_u64().expect("leanto: length out of range");
        (0..n).map(Nat::from).collect()
    }
-/
/-- `none` is the `expect` panic (a length that is not a `u64`). -/
def listRange (n : N) : Option (List N) :=
  (n.toU64).map (fun n => (List.range n).map N.small)

theorem listRange_correct {n : N} (hn : n.Ok) :
    (n.val < 2 ^ 64 → ∃ r, listRange n = some r ∧ r.map N.val = List.range n.val ∧ ∀ x ∈ r, x.Ok) ∧
    (2 ^ 64 ≤ n.val → listRange n = none) := by
  have h := N.toU64_spec hn
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨fun _ => ⟨(List.range n.val).map N.small, ?_, ?_, ?_⟩, fun h => by omega⟩
    · unfold listRange; rw [h1]; rfl
    · rw [List.map_map]; exact List.map_id' _
    · intro x hx
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
      show k < 2 ^ 64
      have := List.mem_range.mp hk
      omega
  · exact ⟨fun h => by omega, fun _ => by unfold listRange; rw [h1]; rfl⟩

/- source: runtime/rs/rt.rs
    pub fn sum(&self) -> Nat {
        self.iter().fold(Nat::ZERO, |a, b| a + b)
    }
-/
def listSumNat (self : List N) : N := self.foldl natAdd (.small 0)

theorem listSumNat_correct (xs : List N) (hxs : ∀ x ∈ xs, x.Ok) :
    (listSumNat xs).Ok ∧ (listSumNat xs).val = (xs.map N.val).foldl (· + ·) 0 := by
  unfold listSumNat
  suffices ∀ (acc : N), acc.Ok → ∀ ys : List N, (∀ y ∈ ys, y.Ok) →
      (ys.foldl natAdd acc).Ok ∧ (ys.foldl natAdd acc).val = (ys.map N.val).foldl (· + ·) acc.val by
    exact this (.small 0) (by show 0 < 2 ^ 64; omega) xs hxs
  intro acc hacc ys
  induction ys generalizing acc with
  | nil => intro _; exact ⟨hacc, rfl⟩
  | cons y ys ih =>
    intro hy
    have hs := natAdd_spec hacc (hy y (List.mem_cons_self ..))
    have := ih (natAdd acc y) hs.1 (fun z hz => hy z (List.mem_cons_of_mem _ hz))
    simp only [List.foldl_cons, List.map_cons]
    rw [← hs.2]
    exact this

/- source: runtime/rs/rt.rs
    pub fn map_idx<U>(self, mut f: impl FnMut(Nat, T) -> U) -> List<U> {
        self.into_iter().enumerate().map(|(i, x)| f(Nat::from_usize(i), x)).collect()
    }
-/
def listMapIdx (self : List α) (f : N → α → β) : List β :=
  (self.zipIdx 0).map (fun (x, i) => f (N.small i) x)

/-- `List.mapIdx`: the closure sees each element's index as a `Nat`. -/
theorem listMapIdx_correct (xs : List α) (f : N → α → β) (g : Nat → α → β)
    (hf : ∀ i x, f (N.small i) x = g i x) : listMapIdx xs f = xs.mapIdx g := by
  unfold listMapIdx
  rw [List.mapIdx_eq_zipIdx_map]
  simp only [hf]

/- source: runtime/rs/rt.rs
    pub fn zip_idx(self, n: &Nat) -> List<(T, Nat)> {
        self.into_iter().enumerate().map(|(i, x)| (x, n.clone() + Nat::from_usize(i))).collect()
    }
-/
def listZipIdx (self : List α) (n : N) : List (α × N) :=
  (self.zipIdx 0).map (fun (x, i) => (x, natAdd n (N.small i)))

theorem zipIdx_shift (xs : List α) (n : Nat) :
    xs.zipIdx n = (xs.zipIdx 0).map (fun (x, i) => (x, n + i)) := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.zipIdx_cons, ih (n + 1), ih 1, List.map_cons, List.map_map, Nat.zero_add, Nat.add_zero]
    congr 1
    apply List.map_congr_left
    intro a _
    simp [Function.comp, Nat.add_assoc, Nat.add_comm 1]

/-- `List.zipIdx xs n`: each element with its index plus `n`. -/
theorem listZipIdx_correct {n : N} (hn : n.Ok) (xs : List α) (hlen : xs.length < 2 ^ 63) :
    (listZipIdx xs n).map (fun (x, k) => (x, k.val)) = xs.zipIdx n.val := by
  unfold listZipIdx
  rw [zipIdx_shift xs n.val, List.map_map]
  apply List.map_congr_left
  intro p hp
  have hi : p.2 < xs.length := by
    have := List.snd_lt_of_mem_zipIdx hp; omega
  have hs := natAdd_spec hn (show (N.small p.2).Ok from by show p.2 < 2 ^ 64; omega)
  simp only [Function.comp]
  rw [hs.2]
  rfl

theorem listZipIdx_ok {n : N} (hn : n.Ok) (xs : List α) (hlen : xs.length < 2 ^ 63) :
    ∀ p ∈ listZipIdx xs n, p.2.Ok := by
  intro p hp
  unfold listZipIdx at hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  have hi : q.2 < xs.length := by
    have := List.snd_lt_of_mem_zipIdx hq; omega
  exact (natAdd_spec hn (show (N.small q.2).Ok from by show q.2 < 2 ^ 64; omega)).1


/-! ### `merge_sort` against `List.mergeSort` -/

/-- The `while i < l.len() && j < r.len()` loop of `sort`, then the two `extend_from_slice`
calls. `fuel` bounds the iterations (each takes one element); it is never exhausted. -/
def mergeLoop (le : α → α → Bool) [Inhabited α] (l r : List α) : Nat → Nat → List α → Nat → List α
  | i, j, out, 0 => out ++ l.drop i ++ r.drop j
  | i, j, out, f + 1 =>
    if i < l.length ∧ j < r.length then
      if le (l.getD i default) (r.getD j default) then
        mergeLoop le l r (i + 1) j (out ++ [l.getD i default]) f
      else mergeLoop le l r i (j + 1) (out ++ [r.getD j default]) f
    else out ++ l.drop i ++ r.drop j

/- source: runtime/rs/rt.rs
        fn sort<T: Clone>(xs: Vec<T>, le: &mut impl FnMut(T, T) -> bool) -> Vec<T> {
            if xs.len() < 2 {
                return xs;
            }
            let mut l = xs;
            let r = l.split_off(l.len().div_ceil(2));
            let (l, r) = (sort(l, le), sort(r, le));
            let mut out = Vec::with_capacity(l.len() + r.len());
            let (mut i, mut j) = (0, 0);
            while i < l.len() && j < r.len() {
                if le(l[i].clone(), r[j].clone()) {
                    out.push(l[i].clone());
                    i += 1;
                } else {
                    out.push(r[j].clone());
                    j += 1;
                }
            }
            out.extend_from_slice(&l[i..]);
            out.extend_from_slice(&r[j..]);
            out
        }
-/
def rustSort (le : α → α → Bool) [Inhabited α] (xs : List α) : List α :=
  if h : xs.length < 2 then xs
  else
    let l := xs.take ((xs.length + 1) / 2)   -- `split_off(div_ceil(len, 2))` keeps this prefix in `l`
    let r := xs.drop ((xs.length + 1) / 2)   -- and returns the rest
    let l := rustSort le l
    let r := rustSort le r
    mergeLoop le l r 0 0 [] (l.length + r.length)
termination_by xs.length
decreasing_by
  all_goals (simp only [List.length_take, List.length_drop]; omega)

theorem mergeLoop_eq (le : α → α → Bool) [Inhabited α] (l r : List α) :
    ∀ f i j out, (l.length - i) + (r.length - j) ≤ f →
      mergeLoop le l r i j out f = out ++ List.merge (l.drop i) (r.drop j) le := by
  intro f
  induction f with
  | zero =>
    intro i j out hf
    have h1 : l.length ≤ i := by omega
    have h2 : r.length ≤ j := by omega
    simp [mergeLoop, List.drop_of_length_le h1, List.drop_of_length_le h2, List.nil_merge]
  | succ f ih =>
    intro i j out hf
    unfold mergeLoop
    by_cases hc : i < l.length ∧ j < r.length
    · rw [if_pos hc]
      have hli : l.drop i = l[i] :: l.drop (i + 1) := List.drop_eq_getElem_cons hc.1
      have hrj : r.drop j = r[j] :: r.drop (j + 1) := List.drop_eq_getElem_cons hc.2
      have gl : l.getD i default = l[i] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc.1]; rfl
      have gr : r.getD j default = r[j] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc.2]; rfl
      rw [gl, gr]
      split
      · rename_i hle
        rw [ih _ _ _ (by omega), hli, hrj, List.cons_merge_cons, if_pos hle]
        simp [List.append_assoc]
      · rename_i hle
        rw [ih _ _ _ (by omega), hli, hrj, List.cons_merge_cons, if_neg hle]
        simp [List.append_assoc]
    · rw [if_neg hc]
      rcases Nat.lt_or_ge i l.length with h1 | h1
      · have h2 : r.length ≤ j := by omega
        simp [List.drop_of_length_le h2, List.merge]
      · simp [List.drop_of_length_le h1, List.nil_merge]


/-- `merge_sort` is `List.mergeSort` (Lean's, stable, the same split and merge), for every `le`,
total preorder or not. -/
theorem rustSort_eq (le : α → α → Bool) [Inhabited α] :
    ∀ n (xs : List α), xs.length = n → rustSort le xs = xs.mergeSort le := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro xs hn
    rcases xs with _ | ⟨a, _ | ⟨b, ys⟩⟩
    · rw [rustSort, List.mergeSort.eq_def]; simp
    · rw [rustSort, List.mergeSort.eq_def]; simp
    · rw [rustSort, List.mergeSort.eq_def]
      have hlen : (a :: b :: ys).length = n := hn
      rw [dif_neg (by simp)]
      simp only [List.MergeSort.Internal.splitInTwo_fst, List.MergeSort.Internal.splitInTwo_snd]
      have e1 := ih (((a :: b :: ys).take (((a :: b :: ys).length + 1) / 2)).length)
        (by simp only [List.length_take, List.length_cons] at *; omega) _ rfl
      have e2 := ih (((a :: b :: ys).drop (((a :: b :: ys).length + 1) / 2)).length)
        (by simp only [List.length_drop, List.length_cons] at *; omega) _ rfl
      rw [e1, e2]
      have key : ∀ L R : List α, mergeLoop le L R 0 0 [] (L.length + R.length) = L.merge R le := by
        intro L R
        have := mergeLoop_eq le L R (L.length + R.length) 0 0 [] (by omega)
        simpa using this
      exact key _ _

/- source: runtime/rs/rt.rs
    pub fn merge_sort(self, mut le: impl FnMut(T, T) -> bool) -> List<T> {
        fn sort<T: Clone>(xs: Vec<T>, le: &mut impl FnMut(T, T) -> bool) -> Vec<T> {
            if xs.len() < 2 {
                return xs;
            }
            let mut l = xs;
            let r = l.split_off(l.len().div_ceil(2));
            let (l, r) = (sort(l, le), sort(r, le));
            let mut out = Vec::with_capacity(l.len() + r.len());
            let (mut i, mut j) = (0, 0);
            while i < l.len() && j < r.len() {
                if le(l[i].clone(), r[j].clone()) {
                    out.push(l[i].clone());
                    i += 1;
                } else {
                    out.push(r[j].clone());
                    j += 1;
                }
            }
            out.extend_from_slice(&l[i..]);
            out.extend_from_slice(&r[j..]);
            out
        }
        List::from(sort(Vec::from(self.into_deque()), &mut le))
    }
-/
def listMergeSort [Inhabited α] (self : List α) (le : α → α → Bool) : List α := rustSort le self

theorem listMergeSort_correct [Inhabited α] (xs : List α) (le : α → α → Bool) :
    listMergeSort xs le = xs.mergeSort le := rustSort_eq le _ xs rfl


/-! ## Map (`BTreeMap` behind an `Arc`) against `Std.HashMap`

Lean's `Std.HashMap` has no specified iteration order and leanto exports none, so
the observable content of a map is `m[k]?`. `Map<K, V>` is a `BTreeMap`; the model
is the association list of its entries with distinct keys (H-btree: `insert`,
`remove`, `get`, `contains_key`, `remove_entry` are the documented operations; the
sorted order is not modelled, since no theorem here depends on it). `Rel m h` says
the two have the same content. The key type has a lawful `BEq` and `Hashable`
(`k == k' ↔ k = k'`: true of the builtin keys and of derived instances).
Not covered: `Map` iteration (`key_list`, `to_list`, `value_list`, `all`, `any`,
`union`, `inter`, `diff`, `size`, and the `set_*` forms) and `TreeMap`. -/

section Map
variable {K V W : Type} [BEq K] [Hashable K] [LawfulBEq K] [LawfulHashable K]

-- model: std `BTreeMap::get`, `insert`, `remove`, `remove_entry`, `contains_key` on the entries as an association list with distinct keys; `insert` of an existing key replaces its value.
def btGet (m : List (K × V)) (k : K) : Option V := m.lookup k
def btInsert (m : List (K × V)) (k : K) (v : V) : List (K × V) := (k, v) :: m.filter (fun p => !(p.1 == k))
def btRemove (m : List (K × V)) (k : K) : List (K × V) := m.filter (fun p => !(p.1 == k))

/-- Same content as the Lean map. -/
def Rel (m : List (K × V)) (h : Std.HashMap K V) : Prop := ∀ k, btGet m k = h[k]?

theorem lookup_filter (m : List (K × V)) (k a : K) :
    (m.filter (fun p => !(p.1 == k))).lookup a = if (k == a) = true then none else m.lookup a := by
  induction m with
  | nil => simp [List.lookup]
  | cons p ps ih =>
    obtain ⟨x, y⟩ := p
    by_cases hx : x = k
    · subst hx
      by_cases hk : x = a
      · subst hk; simp [List.filter, ih]
      · have h1 : (x == a) = false := by simpa using hk
        have h2 : (a == x) = false := by simpa using Ne.symm hk
        simp [List.filter, List.lookup, ih, h1, h2]
    · have h3 : (x == k) = false := by simpa using hx
      by_cases hxa : x = a
      · subst hxa
        have hkx : (k == x) = false := by simpa using Ne.symm hx
        simp [List.filter, List.lookup, h3, hkx]
      · have h1 : (a == x) = false := by simpa using Ne.symm hxa
        simp [List.filter, List.lookup, h3, h1, ih]

theorem btGet_insert (m : List (K × V)) (k a : K) (v : V) :
    btGet (btInsert m k v) a = if (k == a) = true then some v else btGet m a := by
  unfold btGet btInsert
  rw [List.lookup, lookup_filter]
  by_cases h : k = a
  · subst h; simp
  · have h1 : (k == a) = false := by simpa using h
    have h2 : (a == k) = false := by simpa using Ne.symm h
    simp [h1, h2]

theorem btGet_remove (m : List (K × V)) (k a : K) :
    btGet (btRemove m k) a = if (k == a) = true then none else btGet m a := by
  unfold btGet btRemove; rw [lookup_filter]

theorem Rel_empty : Rel ([] : List (K × V)) (∅ : Std.HashMap K V) := by
  intro k; simp [btGet, List.lookup]

theorem Rel_insert {m : List (K × V)} {h : Std.HashMap K V} (r : Rel m h) (k : K) (v : V) :
    Rel (btInsert m k v) (h.insert k v) := by
  intro a
  rw [Std.HashMap.getElem?_insert, btGet_insert, r a]

theorem Rel_erase {m : List (K × V)} {h : Std.HashMap K V} (r : Rel m h) (k : K) :
    Rel (btRemove m k) (h.erase k) := by
  intro a
  rw [Std.HashMap.getElem?_erase, btGet_remove, r a]

/- source: runtime/rs/rt.rs
    pub fn insert(mut self, k: K, v: V) -> Map<K, V> {
        Arc::make_mut(&mut self.0).insert(k, v);
        self
    }
-/
def mapInsert (self : List (K × V)) (k : K) (v : V) : List (K × V) := btInsert self k v

/- source: runtime/rs/rt.rs
    pub fn get_opt(&self, k: &K) -> Option<V> {
        self.0.get(k).cloned()
    }
-/
def mapGetOpt (self : List (K × V)) (k : K) : Option V := btGet self k

theorem Rel_mapInsert {m : List (K × V)} {h : Std.HashMap K V} (r : Rel m h) (k : K) (v : V) :
    Rel (mapInsert m k v) (h.insert k v) := Rel_insert r k v

theorem mapGetOpt_correct {m : List (K × V)} {h : Std.HashMap K V} (r : Rel m h) (k : K) :
    mapGetOpt m k = h[k]? := r k

/- source: runtime/rs/rt.rs
    pub fn insert_if_new(self, k: K, v: V) -> Map<K, V> {
        if self.contains_key(&k) {
            self
        } else {
            self.insert(k, v)
        }
    }
-/
def mapInsertIfNew (self : List (K × V)) (k : K) (v : V) : List (K × V) :=
  if (btGet self k).isSome then self else btInsert self k v

/- source: runtime/rs/rt.rs
    pub fn erase(mut self, k: &K) -> Map<K, V> {
        if self.contains_key(k) {
            Arc::make_mut(&mut self.0).remove(k);
        }
        self
    }
-/
def mapErase (self : List (K × V)) (k : K) : List (K × V) :=
  if (btGet self k).isSome then btRemove self k else self

/- source: runtime/rs/rt.rs
    pub fn get_d(&self, k: &K, d: V) -> V {
        self.get_opt(k).unwrap_or(d)
    }
-/
def mapGetD (self : List (K × V)) (k : K) (d : V) : V := (btGet self k).getD d

/- source: runtime/rs/rt.rs
    pub fn at(&self, k: &K) -> V {
        self.get_opt(k).expect("leanto: key present")
    }
-/
/-- `none` is the `expect` panic. -/
def mapAt (self : List (K × V)) (k : K) : Option V := btGet self k

theorem Rel_insertIfNew {m : List (K × V)} {h : Std.HashMap K V} (r : Rel m h) (k : K) (v : V) :
    Rel (mapInsertIfNew m k v) (h.insertIfNew k v) := by
  intro a
  rw [Std.HashMap.getElem?_insertIfNew]
  unfold mapInsertIfNew
  by_cases hm : (btGet m k).isSome = true
  · rw [if_pos hm, r a]
    have hk : k ∈ h := by
      rw [Std.HashMap.mem_iff_isSome_getElem?, ← r k]; exact hm
    by_cases hka : (k == a) = true <;> simp [hka, hk]
  · rw [if_neg hm, btGet_insert, r a]
    have hk : ¬ k ∈ h := by
      rw [Std.HashMap.mem_iff_isSome_getElem?, ← r k]; exact hm
    by_cases hka : (k == a) = true <;> simp [hka, hk]

theorem Rel_mapErase {m : List (K × V)} {h : Std.HashMap K V} (r : Rel m h) (k : K) :
    Rel (mapErase m k) (h.erase k) := by
  intro a
  unfold mapErase
  by_cases hm : (btGet m k).isSome = true
  · rw [if_pos hm]; exact Rel_erase r k a
  · rw [if_neg hm, Std.HashMap.getElem?_erase, r a]
    have hn : h[k]? = none := by rw [← r k]; simpa using hm
    by_cases hka : k = a
    · subst hka; simp [hn]
    · have h1 : (k == a) = false := by simpa using hka
      simp [h1]

theorem mapGetD_correct {m : List (K × V)} {h : Std.HashMap K V} (r : Rel m h) (k : K) (d : V) :
    mapGetD m k d = h.getD k d := by
  unfold mapGetD; rw [r k, Std.HashMap.getD_eq_getD_getElem?]

theorem mapAt_correct {m : List (K × V)} {h : Std.HashMap K V} (r : Rel m h) (k : K) :
    mapAt m k = h[k]? := r k

/- source: runtime/rs/rt.rs
    pub fn alter(mut self, k: K, f: impl FnOnce(Option<V>) -> Option<V>) -> Map<K, V> {
        if let Some(m) = Arc::get_mut(&mut self.0) {
            let (k, old) = match m.remove_entry(&k) {
                Some((k0, v)) => (k0, Some(v)),
                None => (k, None),
            };
            if let Some(v) = f(old) {
                m.insert(k, v);
            }
            return self;
        }
        match f(self.get_opt(&k)) {
            Some(v) => self.insert(k, v),
            None => self.erase(&k),
        }
    }
-/
/-- Both paths of `alter`: `unique` is the `Arc::get_mut` branch (the map is not shared),
which takes the entry out, calls `f`, and puts the result back; otherwise `f` reads the value. -/
def mapAlter (unique : Bool) (self : List (K × V)) (k : K) (f : Option V → Option V) : List (K × V) :=
  if unique then
    let old := btGet self k
    let m := btRemove self k
    match f old with
    | some v => btInsert m k v
    | none => m
  else
    match f (btGet self k) with
    | some v => btInsert self k v
    | none => mapErase self k

theorem Rel_alter (unique : Bool) {m : List (K × V)} {h : Std.HashMap K V} (r : Rel m h) (k : K)
    (f : Option V → Option V) : Rel (mapAlter unique m k f) (h.alter k f) := by
  intro a
  rw [Std.HashMap.getElem?_alter]
  unfold mapAlter
  cases unique
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hf : f (btGet m k) with
    | none =>
      dsimp only
      rw [Rel_mapErase r k a]
      rw [Std.HashMap.getElem?_erase, ← r a, ← r k, hf]
      try simp
    | some v =>
      dsimp only
      rw [Rel_insert r k v a, Std.HashMap.getElem?_insert, ← r a, ← r k, hf]
      try simp
  · simp only [↓reduceIte]
    cases hf : f (btGet m k) with
    | none =>
      dsimp only
      rw [btGet_remove, ← r a, ← r k, hf]
      try simp
    | some v =>
      dsimp only
      rw [btGet_insert, btGet_remove, ← r a, ← r k, hf]
      by_cases hka : k = a
      · subst hka; simp
      · have h1 : (k == a) = false := by simpa using hka
        simp [h1]


/- source: runtime/rs/rt.rs
    pub fn modify(mut self, k: K, f: impl FnOnce(V) -> V) -> Map<K, V> {
        if let Some(m) = Arc::get_mut(&mut self.0) {
            if let Some((k0, v)) = m.remove_entry(&k) {
                m.insert(k0, f(v));
            }
            return self;
        }
        match self.get_opt(&k) {
            Some(v) => self.insert(k, f(v)),
            None => self,
        }
    }
-/
/-- Both paths of `modify` (see `mapAlter`). -/
def mapModify (unique : Bool) (self : List (K × V)) (k : K) (f : V → V) : List (K × V) :=
  if unique then
    match btGet self k with
    | some v => btInsert (btRemove self k) k (f v)
    | none => self
  else
    match btGet self k with
    | some v => btInsert self k (f v)
    | none => self

theorem Rel_modify (unique : Bool) {m : List (K × V)} {h : Std.HashMap K V} (r : Rel m h) (k : K)
    (f : V → V) : Rel (mapModify unique m k f) (h.modify k f) := by
  intro a
  rw [Std.HashMap.getElem?_modify]
  unfold mapModify
  cases unique <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
  · cases hg : btGet m k with
    | none =>
      have hn : h[k]? = none := by rw [← r k]; exact hg
      dsimp only
      rw [r a]
      by_cases hka : k = a
      · subst hka; simp [hn]
      · have h1 : (k == a) = false := by simpa using hka
        simp [h1]
    | some v =>
      have hv : h[k]? = some v := by rw [← r k]; exact hg
      dsimp only
      first
        | (rw [btGet_insert, btGet_remove, r a]
           by_cases hka : k = a
           · subst hka; simp [hv]
           · have h1 : (k == a) = false := by simpa using hka
             simp [h1])
        | (rw [btGet_insert, r a]
           by_cases hka : k = a
           · subst hka; simp [hv]
           · have h1 : (k == a) = false := by simpa using hka
             simp [h1])

/- source: runtime/rs/rt.rs
    pub fn insert_many(mut self, kvs: List<(K, V)>) -> Map<K, V> {
        if !kvs.is_empty() {
            let m = Arc::make_mut(&mut self.0);
            for (k, v) in kvs.into_iter() {
                m.insert(k, v);
            }
        }
        self
    }
-/
def mapInsertMany (self : List (K × V)) (kvs : List (K × V)) : List (K × V) :=
  if !kvs.isEmpty then kvs.foldl (fun m p => btInsert m p.1 p.2) self else self

theorem Rel_insertMany {m : List (K × V)} {h : Std.HashMap K V} (r : Rel m h) (kvs : List (K × V)) :
    Rel (mapInsertMany m kvs) (h.insertMany kvs) := by
  unfold mapInsertMany
  have gen : ∀ (kvs : List (K × V)) (m : List (K × V)) (h : Std.HashMap K V), Rel m h →
      Rel (kvs.foldl (fun m p => btInsert m p.1 p.2) m) (h.insertMany kvs) := by
    intro kvs
    induction kvs with
    | nil => intro m h r; rw [Std.HashMap.insertMany_nil]; exact r
    | cons p ps ih =>
      intro m h r
      obtain ⟨k, v⟩ := p
      rw [Std.HashMap.insertMany_cons]
      exact ih _ _ (Rel_insert r k v)
  cases kvs with
  | nil => simpa using (by rw [Std.HashMap.insertMany_nil]; exact r : Rel m (h.insertMany []))
  | cons p ps => simpa using gen (p :: ps) m h r

end Map

/-! ## `char_of_nat` -/

-- model: Rust `char::from_u32`: `Some(c)` exactly when the value is a Unicode scalar value (not a surrogate, at most U+10FFFF), and `c` is that code point.
def charFromU32 (x : Nat) : Option Char := if x.isValidChar then some (Char.ofNat x) else none

/- source: runtime/rs/rt.rs
pub fn char_of_nat(n: &Nat) -> char {
    n.to_u64()
        .and_then(|v| u32::try_from(v).ok())
        .and_then(char::from_u32)
        .unwrap_or('\0')
}
-/
def charOfNat (n : N) : Char :=
  (n.toU64.bind (fun v => (u32TryFrom v).bind charFromU32)).getD '\x00'

theorem charOfNat_correct {n : N} (hn : n.Ok) : charOfNat n = Char.ofNat n.val := by
  have h := N.toU64_spec hn
  have key : ∀ x : Nat, ¬ x.isValidChar → Char.ofNat x = '\x00' := by
    intro x hx
    show Char.ofNat x = Char.ofNat 0
    unfold Char.ofNat; rw [dif_neg hx]; rfl
  unfold charOfNat
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1]
    simp only [Option.bind_some]
    unfold u32TryFrom
    by_cases h32 : n.val < 2 ^ 32
    · simp only [h32, ↓reduceIte, Option.bind_some]
      unfold charFromU32
      by_cases hv : n.val.isValidChar
      · simp [hv]
      · simp [hv, key _ hv]
    · have : ¬ n.val.isValidChar := by
        unfold Nat.isValidChar; omega
      simp [h32, key _ this]
  · rw [h1]
    have : ¬ n.val.isValidChar := by
      unfold Nat.isValidChar; omega
    simp [key _ this]

/- source: runtime/rs/rt.rs
    pub fn sum(&self) -> Int {
        self.iter().fold(Int::ZERO, |a, b| a + b)
    }
-/
def listSumInt (self : List Z) : Z := self.foldl intAdd (.small 0)

theorem listSumInt_correct (xs : List Z) (hxs : ∀ x ∈ xs, x.Ok) :
    (listSumInt xs).Ok ∧ (listSumInt xs).val = (xs.map Z.val).foldl (· + ·) 0 := by
  unfold listSumInt
  suffices ∀ (acc : Z), acc.Ok → ∀ ys : List Z, (∀ y ∈ ys, y.Ok) →
      (ys.foldl intAdd acc).Ok ∧ (ys.foldl intAdd acc).val = (ys.map Z.val).foldl (· + ·) acc.val by
    exact this (.small 0) (by show I64 0; simp [I64]) xs hxs
  intro acc hacc ys
  induction ys generalizing acc with
  | nil => intro _; exact ⟨hacc, rfl⟩
  | cons y ys ih =>
    intro hy
    have hs := intAdd_spec hacc (hy y (List.mem_cons_self ..))
    have := ih (intAdd acc y) hs.1 (fun z hz => hy z (List.mem_cons_of_mem _ hz))
    simp only [List.foldl_cons, List.map_cons]
    rw [← hs.2]
    exact this

end Correctness.Runtime.RustStd
