import Leanto.Backend.Go.GoStd
/-!
# The Go runtime's slices, lists and order of strings are Lean's

rt.go's functions, statement by statement. A slice and a list are their elements; one that a function is still filling in has
`none` where nothing was written. `none` as an answer is a panic. `top` is `math.MaxInt`, and no slice is longer.

Taken for granted: `make`, `copy`, `append` and slicing do what Go says; what `append` is given with no room left, and what no
one holds but the function that made it, is the function's own; a string is its characters, and `DecodeRuneInString` gives the first.
-/
namespace RuntimeGo.Slice
variable {α β : Type}

/-! ## Filling in -/

/-- What was filled in, then `rest`; if all was. -/
def filled : List (Option α) → List α → Option (List α)
  | [], rest => some rest
  | some x :: c, rest => (filled c rest).map (x :: ·)
  | none :: _, _ => none
theorem filled_some : ∀ (xs rest : List α), filled (xs.map some) rest = some (xs ++ rest)
  | [], _ => rfl
  | x :: xs, rest => by simp [filled, filled_some xs rest]
theorem set_at : ∀ (p : List (Option α)) (x : Option α) (q), (p ++ none :: q).set p.length x = p ++ x :: q := by simp

/- source: Leanto/Backend/Go/rt/rt.go
func cells[T any](n int) []List[T] {
	c := make([]List[T], n)
	for i := 1; i < n; i++ {
		c[i-1].Tail = &c[i]
	}
	return c
}
-/
/-- The heads: each cell's tail is the next one, so a pointer to the first is a list of them all. -/
def cells (n : Nat) : List (Option α) := .replicate n none
/- source: Leanto/Backend/Go/rt/rt.go
func ToList[T any](xs []T) *List[T] {
	if len(xs) == 0 {
		return nil
	}
	c := cells[T](len(xs))
	for i := range xs {
		c[i].Head = xs[i]
	}
	return &c[0]
}
-/
/-- `for i := range xs { c[i] = f(xs[i]) }`, from `i` on. -/
def fill (f : α → β) : List α → Nat → List (Option β) → List (Option β)
  | [], _, c => c
  | x :: xs, i, c => fill f xs (i + 1) (c.set i (some (f x)))
def toList (xs : List α) : Option (List α) := if xs.length = 0 then some [] else filled (fill id xs 0 (cells xs.length)) []
theorem fill_ok (f : α → β) : ∀ (xs : List α) (p : List (Option β)), fill f xs p.length (p ++ .replicate xs.length none) = p ++ xs.map (some ∘ f)
  | [], p => by simp [fill]
  | x :: xs, p => by
    have := fill_ok f xs (p ++ [some (f x)])
    simp only [List.length_append, List.length_singleton, List.append_assoc, List.singleton_append] at this
    simp only [fill, List.length_cons, List.replicate_succ, set_at, List.map_cons, Function.comp_apply, this]
theorem toList_ok (xs : List α) : toList xs = some xs := by
  unfold toList; split
  · rename_i h; rw [List.length_eq_zero_iff.1 h]
  · have := fill_ok id xs []
    simp only [List.length_nil, List.nil_append, Function.comp_id] at this
    rw [cells, this, filled_some, List.append_nil]
/- source: Leanto/Backend/Go/rt/rt.go
func MapSlice[A, B any](xs []A, f func(A) B) []B {
	r := make([]B, len(xs))
	for i, x := range xs {
		r[i] = f(x)
	}
	return r
}
-/
def mapSlice (xs : List α) (f : α → β) : Option (List β) := filled (fill f xs 0 (.replicate xs.length none)) []
theorem mapSlice_ok (xs : List α) (f : α → β) : mapSlice xs f = some (xs.map f) := by
  have := fill_ok f xs []
  simp only [List.length_nil, List.nil_append, ← List.map_map] at this
  rw [mapSlice, this, filled_some, List.append_nil]

/- source: Leanto/Backend/Go/rt/rt.go
func ReverseOnto[T any](l, rest *List[T]) *List[T] {
	n := 0
	for k := l; k != nil; k = k.Tail {
		n++
	}
	if n == 0 {
		return rest
	}
	c := cells[T](n)
	c[n-1].Tail = rest
	for i := n - 1; i >= 0; i-- {
		c[i].Head = l.Head
		l = l.Tail
	}
	return &c[0]
}
-/
/-- `for k := l; k != nil; k = k.Tail { n++ }` -/
def count : List α → Nat → Nat | [], n => n | _ :: l, n => count l (n + 1)
theorem count_ok : ∀ (l : List α) (n : Nat), count l n = l.length + n
  | [], n => by simp [count]
  | _ :: l, n => by rw [count, count_ok l]; simp; omega
/-- The loop, where `i` more are to be filled in. -/
def fillBack : Nat → List α → List (Option α) → Option (List (Option α))
  | 0, _, c => some c
  | _ + 1, [], _ => none
  | i + 1, x :: l, c => fillBack i l (c.set i (some x))
theorem fillBack_ok : ∀ (l : List α) (q : List (Option α)), fillBack l.length l (.replicate l.length none ++ q) = some (l.reverse.map some ++ q)
  | [], q => by simp [fillBack]
  | x :: l, q => by
    have e : List.replicate (l.length + 1) (none : Option α) ++ q = .replicate l.length none ++ none :: q := by
      rw [List.replicate_succ']; simp
    have := set_at (.replicate l.length none) (some x) q
    rw [List.length_replicate] at this
    rw [List.length_cons, fillBack, e, this, fillBack_ok l]; simp
def reverseOnto (l rest : List α) : Option (List α) :=
  let n := count l 0
  if n = 0 then some rest else (fillBack n l (cells n)).bind (filled · rest)
theorem reverseOnto_ok (l rest : List α) : reverseOnto l rest = some (l.reverse ++ rest) := by
  simp only [reverseOnto, count_ok, Nat.add_zero]; split
  · rename_i h; rw [List.length_eq_zero_iff.1 h]; rfl
  · have := fillBack_ok l []
    simp only [List.append_nil] at this
    rw [cells, this, Option.bind_some, filled_some]
/- source: Leanto/Backend/Go/rt/rt.go
func Reverse[T any](l *List[T]) *List[T] { return ReverseOnto(l, nil) }
-/
def reverse (l : List α) : Option (List α) := reverseOnto l []
theorem reverse_ok (l : List α) : reverse l = some l.reverse := by rw [reverse, reverseOnto_ok, List.append_nil]

/- source: Leanto/Backend/Go/rt/rt.go
	r := make([]T, 0, n)
	for ; l != nil; l = l.Tail {
		r = append(r, l.Head)
	}
	return r
}
-/
def ofList (l : List α) : List α := go l []
where go : List α → List α → List α | [], r => r | x :: l, r => go l (r ++ [x])
theorem ofList_ok (l : List α) : ofList l = l := by
  suffices ∀ (l r : List α), ofList.go l r = r ++ l from this l []
  intro l; induction l with
  | nil => intro r; simp [ofList.go]
  | cons x l ih => intro r; rw [ofList.go, ih]; simp

/-! ## Slices -/

/- source: Leanto/Backend/Go/rt/rt.go
func Push[T any](xs []T, x T) []T {
	r := make([]T, len(xs)+1)
	copy(r, xs)
	r[len(xs)] = x
	return r
}
-/
def push (xs : List α) (x : α) : Option (List α) :=
  let r : List (Option α) := .replicate (xs.length + 1) none
  let r := xs.map some ++ r.drop xs.length
  filled (r.set xs.length (some x)) []
theorem push_ok (xs : List α) (x : α) : push xs x = some (xs ++ [x]) := by
  have := set_at (xs.map some) (some x) []
  rw [List.length_map] at this
  simp only [push, List.drop_replicate, show xs.length + 1 - xs.length = 1 by omega, List.replicate_one, this]
  rw [show xs.map some ++ [some x] = (xs ++ [x]).map some by simp, filled_some, List.append_nil]
/- source: Leanto/Backend/Go/rt/rt.go
func Append[T any](xs, ys []T) []T {
	if len(ys) == 0 {
		return xs
	}
	return append(xs[:len(xs):len(xs)], ys...)
}
-/
def append (xs ys : List α) : List α := if ys.length = 0 then xs else xs.take xs.length ++ ys
theorem append_ok (xs ys : List α) : append xs ys = xs ++ ys := by
  unfold append; split
  · rename_i h; rw [List.length_eq_zero_iff.1 h, List.append_nil]
  · rw [List.take_length]
/- source: Leanto/Backend/Go/rt/rt.go
func Len[T any](xs []T) Nat { return NatOf(uint64(len(xs))) }
-/
def len (xs : List α) : GoNat := ⟨xs.length, none⟩
theorem len_ok {top : Nat} (ht : top < 2 ^ 63) {xs : List α} (hx : xs.length ≤ top) : (len xs).Ok ∧ (len xs).val = xs.length :=
  ⟨ok_mk_none (by omega), rfl⟩
/- source: Leanto/Backend/Go/rt/num.go
func (n Nat) Int() int {
	if n.big != "" || n.small > math.MaxInt {
		panic("rt: index out of range")
	}
	return int(n.small)
}
-/
def int (top : Nat) (n : GoNat) : Option Nat := if n.big ≠ none ∨ top < n.small then none else some n.small
/-- So an element that it finds is the one, and beyond the end there is none. -/
theorem int_ok {top : Nat} (ht : top < 2 ^ 63) {n : GoNat} (hn : n.Ok) : int top n = if n.val ≤ top then some n.val else none := by
  unfold int
  cases hb : n.big with
  | none => rw [val_none_nat hb]; by_cases h : n.small ≤ top <;> simp [h, Nat.not_lt] <;> omega
  | some k => have := big_val_ge hn hb; simp only [GoNat.val, hb, Option.getD_some]; simp; omega
theorem index_ok {top : Nat} (ht : top < 2 ^ 63) {n : GoNat} (hn : n.Ok) {xs : List α} (hx : xs.length ≤ top) :
    ((int top n).bind fun i => xs[i]?) = xs[n.val]? := by
  rw [int_ok ht hn]; split
  · rfl
  · rw [List.getElem?_eq_none (by omega)]; rfl
/- source: Leanto/Backend/Go/rt/rt.go
func SetAt[T any](xs []T, i Nat, x T) []T {
	r := append([]T(nil), xs...)
	r[i.Int()] = x
	return r
}
-/
def setAt (top : Nat) (xs : List α) (i : GoNat) (x : α) : Option (List α) :=
  let r := [] ++ xs
  (int top i).bind fun i => if i < r.length then some (r.set i x) else none
theorem setAt_ok {top : Nat} (ht : top < 2 ^ 63) {i : GoNat} (hi : i.Ok) (x : α) {xs : List α} (hx : xs.length ≤ top) :
    setAt top xs i x = if i.val < xs.length then some (xs.set i.val x) else none := by
  simp only [setAt, List.nil_append, int_ok ht hi]
  by_cases h : i.val ≤ top
  · rw [ite_eq_left h]; rfl
  · rw [ite_eq_right h, ite_eq_right (by omega)]; rfl
/- source: Leanto/Backend/Go/rt/rt.go
func clampIndex(n Nat, length int) int {
	if v, ok := n.Uint64(); ok && v < uint64(length) {
		return int(v)
	}
	return length
}
-/
def clamp (n : GoNat) (length : Nat) : Nat := let (v, ok) := natUint64 n; if ok ∧ v < length then v else length
theorem clamp_ok {n : GoNat} (hn : n.Ok) {l : Nat} (hl : l < 2 ^ 63) : clamp n l = min n.val l := by
  unfold clamp natUint64
  cases hb : n.big with
  | none => rw [val_none_nat hb]; simp; split <;> omega
  | some k => have := big_val_ge hn hb; simp [GoNat.val, hb]; omega
/- source: Leanto/Backend/Go/rt/rt.go
func Slice[T any](xs []T, start, stop Nat) []T {
	a, b := clampIndex(start, len(xs)), clampIndex(stop, len(xs))
	if a >= b {
		return nil
	}
	return xs[a:b:b]
}
-/
def slice (xs : List α) (start stop : GoNat) : List α :=
  let a := clamp start xs.length; let b := clamp stop xs.length
  if a ≥ b then [] else (xs.take b).drop a
theorem slice_ok {top : Nat} (ht : top < 2 ^ 63) {xs : List α} {i j : GoNat} (hi : i.Ok) (hj : j.Ok) (hx : xs.length ≤ top) :
    slice xs i j = (xs.drop i.val).take (j.val - i.val) := by
  simp only [slice, clamp_ok hi (show xs.length < 2 ^ 63 by omega), clamp_ok hj (show xs.length < 2 ^ 63 by omega)]
  apply List.ext_getElem?
  intro k
  split
  · rw [List.getElem?_nil, List.getElem?_take, List.getElem?_drop]
    split
    · rw [List.getElem?_eq_none (by omega)]
    · rfl
  · rw [List.getElem?_drop, List.getElem?_take, List.getElem?_take, List.getElem?_drop]
    split <;> split <;> first | (congr 1; omega) | rfl | (rw [List.getElem?_eq_none (by omega)]) | (symm; rw [List.getElem?_eq_none (by omega)])

/-! ## Strings and characters -/

/- source: Leanto/Backend/Go/rt/rt.go
func StrLt(a, b string) bool {
	for {
		if b == "" {
			return false
		}
		if a == "" {
			return true
		}
		x, n := utf8.DecodeRuneInString(a)
		y, m := utf8.DecodeRuneInString(b)
		if x != y {
			return x < y
		}
		a, b = a[n:], b[m:]
	}
}
-/
def strLt : List Char → List Char → Bool
  | _, [] => false
  | [], _ :: _ => true
  | x :: a, y :: b => if x.toNat ≠ y.toNat then decide (x.toNat < y.toNat) else strLt a b
theorem strLt_list : ∀ a b : List Char, strLt a b = true ↔ a < b
  | a, [] => by cases a <;> simp [strLt]
  | [], _ :: _ => by simp [strLt]
  | x :: a, y :: b => by
    rw [strLt, List.cons_lt_cons_iff]
    have h1 : x < y ↔ x.toNat < y.toNat := Iff.rfl
    have h2 : x = y ↔ x.toNat = y.toNat := ⟨fun h => h ▸ rfl, fun h => Char.ext (UInt32.toNat_inj.1 h)⟩
    rw [h1, h2]; split
    · rename_i h; simp [h]
    · rename_i h; have h := Decidable.not_not.1 h; simp [h, strLt_list a b]
theorem strLt_ok (a b : String) : strLt a.toList b.toList = decide (a < b) := by
  rw [Bool.eq_iff_iff, strLt_list, decide_eq_true_iff]; exact String.toList_lt_toList_iff
/- source: Leanto/Backend/Go/rt/chars.go
func HostChar(c rune) rune {
	if c < 0 || c > 0x10FFFF || (c >= 0xD800 && c <= 0xDFFF) {
		panic("a callback's result: expected a character")
	}
	return c
}
-/
def hostChar (c : Int) : Option Nat := if c < 0 ∨ c > 0x10FFFF ∨ (c ≥ 0xD800 ∧ c ≤ 0xDFFF) then none else some c.toNat
theorem hostChar_ok (c : Nat) : hostChar c = if c.isValidChar then some c else none := by
  unfold hostChar Nat.isValidChar; split <;> split <;> first | rfl | (exfalso; omega)

end RuntimeGo.Slice
