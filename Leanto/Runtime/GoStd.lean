import Leanto.Runtime.Go
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-!
# Go runtime: the slice, option, string and number-to-text functions equal Lean's

Model-based proofs about `runtime/go/rt/rt.go` (continued from `Go.lean`): the
generic slice functions the generated Go calls for the list and array
primitives (`Map`, `Foldl`, `Filter`, `Any`, `All`, `Head`, `Last`, `HeadD`,
`Reverse`, `Take`, `Drop`, `Range`, `EraseIdx`, `GetD`, `Extract`, `Push`,
`SumNat`, `SumInt`), `OptionMap`, `Ok` and `Err`, `StrLength`, `CharOfNat`, and
`Nat.String`, `Int.String`.

Method (as `Go.lean`): each function is quoted verbatim in a source block
(tests/correctness/run.sh checks the quote against rt.go) and transcribed
statement by statement. A Go slice is Lean's `List` (its elements in order), a
`for i, x := range xs` loop is `goRange` below (a left fold over the elements
with their indices), a loop that returns early is `goRangeRet`, and the
statements `make`, `out[i] = v`, `append` and slicing are the `-- model:`
definitions below. What is proved is that the transcribed loop returns what
Lean's own function returns (`List.map`, `List.foldl`, ...).

## Trusted: host clauses (the `-- model:` definitions of this file)

* H-range: the `for ... range` statement (`goRange`, `goRangeRet`).
* H-slice: `make([]T, n)`, `out[i] = v`, `append(s, x)`, `xs[i]` in range,
  `xs[a:b:b]` and `xs[k:]` (`goMake`, `goSet`, `goAppend`, `goIndex`, `goSlice`),
  and the standard library's `slices.Clone/Clip/Reverse/Concat/ContainsFunc`.
* H-text: `strconv.FormatUint/FormatInt`, `(*big.Int).String`,
  `utf8.RuneCountInString`, and a `rune` as the code point of a Lean `Char`.

A function Go panics in (`Range` with a count above `MaxInt`, `Nat.Int`) is
transcribed as returning `none`: the theorems are about the values it returns.
-/

namespace RuntimeGo
open HostGo

/-! ## The host: statements and standard-library functions -/

-- model: the range clause `for i, x := range xs { body }` (the Go Programming Language
-- Specification, "For statements with range clause"): the range expression is evaluated once
-- and the body runs once for each element in index order, with the index `i` and the element
-- `x`; the state `s` is whatever the body assigns.
def goRange {α σ : Type} (xs : List α) (s : σ) (body : Nat → α → σ → σ) : σ :=
  xs.zipIdx.foldl (fun s p => body p.2 p.1 s) s

-- model: the same loop when its body can `return` a value (the Go specification, "Return
-- statements"): the first iteration that returns ends the function with that value; if none
-- returns, the loop ends and the code after it runs (`none`).
def goRangeRet {α β : Type} (xs : List α) (body : Nat → α → Option β) : Option β :=
  xs.zipIdx.findSome? fun p => body p.2 p.1

-- model: `make([]T, n)` (the Go specification, "Making slices, maps and channels"): a slice of
-- `n` elements, each T's zero value `z`.
def goMake {α : Type} (n : Nat) (z : α) : List α := List.replicate n z

-- model: `out[i] = v` for an `i` in range (the Go specification, "Assignment statements",
-- "Index expressions"): the slice with its `i`th element replaced.
def goSet {α : Type} (out : List α) (i : Nat) (v : α) : List α := out.set i v

-- model: `append(s, x)` (the Go specification, "Appending to and copying slices"): the slice of
-- `s`'s elements then `x`.
def goAppend {α : Type} (s : List α) (x : α) : List α := s ++ [x]

-- model: `xs[i]` for an index in range (the Go specification, "Index expressions"): the `i`th
-- element. (An index out of range panics: no value; the proof of range is the argument.)
def goIndex {α : Type} (xs : List α) (i : Nat) (h : i < xs.length) : α := xs[i]

-- model: the slice expression `xs[a:b:b]` or `xs[a:b]` for `a ≤ b ≤ len(xs)` (the Go
-- specification, "Slice expressions"): the elements from index `a` up to, not including, `b`.
def goSlice {α : Type} (xs : List α) (a b : Nat) : List α := (xs.drop a).take (b - a)

-- model: `slices.Clone(xs)` and `slices.Clip(xs)` (Go standard library, package slices): a slice
-- of the same elements (Clone copies them, Clip limits the capacity).
def goClone {α : Type} (xs : List α) : List α := xs

-- model: `slices.Reverse(s)` (package slices): reverses the elements of `s` in place.
def goSlicesReverse {α : Type} (xs : List α) : List α := xs.reverse

-- model: `slices.Concat(xs, ys)` (package slices): a new slice of `xs`'s elements then `ys`'s.
def goSlicesConcat {α : Type} (xs ys : List α) : List α := xs ++ ys

-- model: `slices.ContainsFunc(xs, p)` (package slices): reports whether at least one element
-- `e` of `xs` satisfies `p(e)`.
def goContainsFunc {α : Type} (xs : List α) (p : α → Bool) : Bool := xs.any p

/-! ## Options and results (rt.go:1058, 1101) -/

/-- rt.go:1058 `Option[T]`: a value and whether it is a `some`. -/
structure GoOption (α : Type) where
  value : α
  some : Bool

/-- The `Option` a Go `Option[T]` denotes: its value when `some`, else none. -/
def GoOption.denote {α : Type} (o : GoOption α) : Option α := if o.some then Option.some o.value else none

/- source: runtime/go/rt/rt.go
func Some[T any](v T) Option[T] { return Option[T]{value: v, some: true} }
func None[T any]() Option[T]    { return Option[T]{} }
-/
def goSome {α : Type} (v : α) : GoOption α := ⟨v, true⟩
-- model: `Option[T]{}` is the struct whose fields are their types' zero values (the Go
-- specification, "Composite literals" and "The zero value"): `z` is T's zero value, `some` false.
def goNone {α : Type} (z : α) : GoOption α := ⟨z, false⟩

/-- rt.go:1131 `Pair[A, B]`. -/
structure GoPair (α β : Type) where
  fst : α
  snd : β

/- source: runtime/go/rt/rt.go
func PairOf[A, B any](a A, b B) Pair[A, B] { return Pair[A, B]{Fst: a, Snd: b} }
-/
def goPairOf {α β : Type} (a : α) (b : β) : GoPair α β := ⟨a, b⟩

/-- rt.go:1101 `Except[E, A]`: an error, a value and whether it is the value. -/
structure GoExcept (ε α : Type) where
  err : ε
  value : α
  ok : Bool

/-- The `Except` a Go `Except[E, A]` denotes: the value when `ok`, else the error. -/
def GoExcept.denote {ε α : Type} (x : GoExcept ε α) : Except ε α :=
  if x.ok then Except.ok x.value else Except.error x.err

/- source: runtime/go/rt/rt.go
func Ok[E, A any](v A) Except[E, A]  { return Except[E, A]{value: v, ok: true} }
func Err[A, E any](e E) Except[E, A] { return Except[E, A]{err: e} }
-/
-- model: a composite literal leaves the fields it does not name at their types' zero values
-- (the Go specification, "Composite literals"); `zε`, `zα` are those zero values.
def goOk {ε α : Type} (zε : ε) (v : α) : GoExcept ε α := ⟨zε, v, true⟩
def goErr {ε α : Type} (zα : α) (e : ε) : GoExcept ε α := ⟨e, zα, false⟩

theorem goOk_denote {ε α : Type} (zε : ε) (v : α) : (goOk zε v).denote = Except.ok v := rfl
theorem goErr_denote {ε α : Type} (zα : α) (e : ε) : (goErr zα e).denote = Except.error e := rfl

/- source: runtime/go/rt/rt.go
func OptionMap[A, B any](o Option[A], f func(A) B) Option[B] {
	if o.some {
		return Some(f(o.value))
	}
	return None[B]()
}

-/
def optionMap {α β : Type} (o : GoOption α) (f : α → β) (z : β) : GoOption β :=
  if o.some then goSome (f o.value) else goNone z

theorem optionMap_denote {α β : Type} (o : GoOption α) (f : α → β) (z : β) :
    (optionMap o f z).denote = o.denote.map f := by
  unfold optionMap GoOption.denote goSome goNone
  cases o.some <;> rfl

/-! ## The loops -/

/- source: runtime/go/rt/rt.go
func Map[A, B any](xs []A, f func(A) B) []B {
	out := make([]B, len(xs))
	for i, x := range xs {
		out[i] = f(x)
	}
	return out
}
-/
def goMapFn {α β : Type} (xs : List α) (f : α → β) (z : β) : List β :=
  goRange xs (goMake xs.length z) fun i x out => goSet out i (f x)

/- source: runtime/go/rt/rt.go
func Foldl[A, B any](xs []A, init B, f func(B, A) B) B {
	acc := init
	for _, x := range xs {
		acc = f(acc, x)
	}
	return acc
}
-/
def goFoldl {α β : Type} (xs : List α) (init : β) (f : β → α → β) : β :=
  goRange xs init fun _ x acc => f acc x

/- source: runtime/go/rt/rt.go
func Filter[A any](xs []A, p func(A) bool) []A {
	var out []A
	for _, x := range xs {
		if p(x) {
			out = append(out, x)
		}
	}
	return out
}
-/
def goFilter {α : Type} (xs : List α) (p : α → Bool) : List α :=
  goRange xs [] fun _ x out => if p x then goAppend out x else out

/- source: runtime/go/rt/rt.go
func Any[A any](xs []A, p func(A) bool) bool { return slices.ContainsFunc(xs, p) }
-/
def goAny {α : Type} (xs : List α) (p : α → Bool) : Bool := goContainsFunc xs p

/- source: runtime/go/rt/rt.go
func All[A any](xs []A, p func(A) bool) bool {
	for _, x := range xs {
		if !p(x) {
			return false
		}
	}
	return true
}
-/
def goAll {α : Type} (xs : List α) (p : α → Bool) : Bool :=
  (goRangeRet xs fun _ x => if !p x then some false else none).getD true

theorem take_set_succ {β : Type} (out : List β) (k : Nat) (v : β) (hk : k < out.length) :
    (out.set k v).take (k+1) = out.take k ++ [v] := by
  rw [List.take_succ, List.take_set_of_le (Nat.le_refl k)]
  simp [hk]

/-- A loop that sets the slice's `i`th element at each index sets the elements `g` gives, after the
ones before the first index. -/
theorem goRange_set {α β : Type} (g : Nat → α → β) :
    ∀ (xs : List α) (k : Nat) (out : List β), out.length = k + xs.length →
      (xs.zipIdx k).foldl (fun out p => goSet out p.2 (g p.2 p.1)) out =
        out.take k ++ (xs.zipIdx k).map (fun p => g p.2 p.1) := by
  intro xs
  induction xs with
  | nil =>
    intro k out h
    simp only [List.zipIdx_nil, List.foldl_nil, List.map_nil, List.append_nil]
    rw [List.take_of_length_le (by simp at h; omega)]
  | cons x xs ih =>
    intro k out h
    rw [List.zipIdx_cons, List.foldl_cons]
    have hlen : (goSet out k (g k x)).length = (k + 1) + xs.length := by
      unfold goSet; rw [List.length_set]; simp at h; omega
    rw [ih (k + 1) _ hlen]
    unfold goSet
    simp only [List.map_cons]
    have hk : k < out.length := by simp at h; omega
    rw [take_set_succ out k _ hk]
    simp

theorem goMapFn_eq {α β : Type} (xs : List α) (f : α → β) (z : β) : goMapFn xs f z = xs.map f := by
  unfold goMapFn goRange goMake
  rw [goRange_set (fun _ x => f x) xs 0 _ (by simp)]
  simp only [List.take_zero, List.nil_append]
  calc (xs.zipIdx 0).map (fun p => f p.1) = ((xs.zipIdx 0).map Prod.fst).map f := by rw [List.map_map]; rfl
    _ = xs.map f := by rw [List.zipIdx_map_fst]

/-- A loop whose body ignores the index is a fold. -/
theorem goRange_fold {α σ : Type} (f : σ → α → σ) :
    ∀ (xs : List α) (k : Nat) (s : σ), (xs.zipIdx k).foldl (fun s p => f s p.1) s = xs.foldl f s := by
  intro xs
  induction xs with
  | nil => intro k s; rfl
  | cons x xs ih => intro k s; rw [List.zipIdx_cons, List.foldl_cons, List.foldl_cons, ih]

theorem goFoldl_eq {α β : Type} (xs : List α) (init : β) (f : β → α → β) :
    goFoldl xs init f = xs.foldl f init := by
  unfold goFoldl goRange
  exact goRange_fold f xs 0 init

theorem goFilter_eq {α : Type} (xs : List α) (p : α → Bool) : goFilter xs p = xs.filter p := by
  unfold goFilter goRange goAppend
  have key : ∀ (ys : List α) (out : List α),
      ys.foldl (fun out x => if p x then out ++ [x] else out) out = out ++ ys.filter p := by
    intro ys
    induction ys with
    | nil => intro out; simp
    | cons y ys ih =>
      intro out
      rw [List.foldl_cons, List.filter_cons]
      by_cases hy : p y = true
      · simp only [hy, ite_true]; rw [ih]; try simp
      · simp only [hy, Bool.false_eq_true, ite_false]; rw [ih]; try simp [hy]
  have := goRange_fold (fun out x => if p x then out ++ [x] else out) xs 0 []
  rw [this, key]
  simp

theorem goAny_eq {α : Type} (xs : List α) (p : α → Bool) : goAny xs p = xs.any p := rfl

theorem goAll_eq {α : Type} (xs : List α) (p : α → Bool) : goAll xs p = xs.all p := by
  unfold goAll goRangeRet
  have key : ∀ (ys : List α) (k : Nat),
      (ys.zipIdx k).findSome? (fun q => if !p q.1 then some false else none) =
        if ys.all p then none else some false := by
    intro ys
    induction ys with
    | nil => intro k; simp
    | cons y ys ih =>
      intro k
      rw [List.zipIdx_cons, List.findSome?_cons, List.all_cons]
      by_cases hy : p y = true
      · simp only [hy, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
        exact ih (k + 1)
      · simp [hy]
  rw [key]
  by_cases h : xs.all p = true <;> simp [h]

/-! ## Reverse, head, last, take, drop, push -/

/- source: runtime/go/rt/rt.go
func Reverse[T any](xs []T) []T {
	out := slices.Clone(xs)
	slices.Reverse(out)
	return out
}
-/
def goReverse {α : Type} (xs : List α) : List α :=
  let out := goClone xs
  goSlicesReverse out

theorem goReverse_eq {α : Type} (xs : List α) : goReverse xs = xs.reverse := rfl

/- source: runtime/go/rt/rt.go
func Push[T any](xs []T, x T) []T { return append(slices.Clip(xs), x) }
-/
def goPush {α : Type} (xs : List α) (x : α) : List α := goAppend (goClone xs) x

theorem goPush_eq {α : Type} (xs : List α) (x : α) : goPush xs x = xs ++ [x] := rfl

/- source: runtime/go/rt/rt.go
func Head[A any](xs []A) Option[A] {
	if len(xs) == 0 {
		return None[A]()
	}
	return Some(xs[0])
}
-/
def goHead {α : Type} (xs : List α) (z : α) : GoOption α :=
  if h : xs.length = 0 then goNone z else goSome (goIndex xs 0 (by omega))

/- source: runtime/go/rt/rt.go
func Last[A any](xs []A) Option[A] {
	if len(xs) == 0 {
		return None[A]()
	}
	return Some(xs[len(xs)-1])
}
-/
def goLast {α : Type} (xs : List α) (z : α) : GoOption α :=
  if h : xs.length = 0 then goNone z else goSome (goIndex xs (xs.length - 1) (by omega))

/- source: runtime/go/rt/rt.go
func HeadD[A any](xs []A, d A) A {
	if len(xs) == 0 {
		return d
	}
	return xs[0]
}
-/
def goHeadD {α : Type} (xs : List α) (d : α) : α :=
  if h : xs.length = 0 then d else goIndex xs 0 (by omega)

theorem goHead_denote {α : Type} (xs : List α) (z : α) : (goHead xs z).denote = xs.head? := by
  cases xs with
  | nil => simp [goHead, goNone, GoOption.denote]
  | cons x xs => simp [goHead, goSome, GoOption.denote, goIndex]

theorem goLast_denote {α : Type} (xs : List α) (z : α) : (goLast xs z).denote = xs.getLast? := by
  by_cases h : xs.length = 0
  · have : xs = [] := List.eq_nil_of_length_eq_zero h
    subst this; simp [goLast, goNone, GoOption.denote]
  · simp only [goLast, h, dite_false, goSome, GoOption.denote, if_true, goIndex]
    rw [List.getLast?_eq_getElem?]
    rw [List.getElem?_eq_getElem (by omega)]

theorem goHeadD_eq {α : Type} (xs : List α) (d : α) : goHeadD xs d = xs.headD d := by
  cases xs <;> simp [goHeadD, goIndex]

/-! ## Indices: `clampIndex` -/

/- source: runtime/go/rt/rt.go
func (n Nat) Uint64() (uint64, bool) { return n.small, n.big == "" }
-/
def natUint64 (n : GoNat) : Nat × Bool := (n.small, n.big.isNone)

-- model: a Go slice or string has at most `MaxInt = 2^63 - 1` elements, because `len` is an
-- `int` (the Go specification, "Length and capacity", "Numeric types": `int` is 64 bits on the
-- 64-bit platforms Go runs generated code on).
def GoLen (n : Nat) : Prop := n < 2 ^ 63

/- source: runtime/go/rt/rt.go
func clampIndex(n Nat, length int) int {
	if v, ok := n.Uint64(); ok && v < uint64(length) {
		return int(v)
	}
	return length
}
-/
def clampIndex (n : GoNat) (length : Nat) : Nat :=
  let r := natUint64 n
  if r.2 && decide (r.1 < length) then r.1 else length

theorem clampIndex_spec {n : GoNat} (hn : n.Ok) {len : Nat} (hl : GoLen len) :
    clampIndex n len = min n.val len := by
  unfold clampIndex natUint64
  cases hb : n.big with
  | none =>
    have hv := val_none_nat hb
    simp only [hb, Option.isNone_none, Bool.true_and, decide_eq_true_eq]
    rw [hv]
    by_cases h : n.small < len
    · simp [h]; omega
    · simp [h]; omega
  | some k =>
    have hk := big_val_ge hn hb
    have hv : n.val = k := by unfold GoNat.val; rw [hb]; rfl
    unfold GoLen at hl
    simp only [hb, Option.isNone_some, Bool.false_and]
    simp [hv]
    omega

theorem goSlice_take {α : Type} (xs : List α) (k : Nat) : goSlice xs 0 k = xs.take k := by
  simp [goSlice]

theorem goSlice_drop {α : Type} (xs : List α) (k : Nat) : goSlice xs k xs.length = xs.drop k := by
  unfold goSlice
  rw [List.take_of_length_le (by simp)]

/- source: runtime/go/rt/rt.go
func Take[A any](xs []A, n Nat) []A { return xs[:clampIndex(n, len(xs)):clampIndex(n, len(xs))] }
-/
def sliceTake {α : Type} (xs : List α) (n : GoNat) : List α :=
  goSlice xs 0 (clampIndex n xs.length)

/- source: runtime/go/rt/rt.go
func Drop[A any](xs []A, n Nat) []A { return xs[clampIndex(n, len(xs)):] }
-/
def sliceDrop {α : Type} (xs : List α) (n : GoNat) : List α :=
  goSlice xs (clampIndex n xs.length) xs.length

theorem sliceTake_eq {α : Type} (xs : List α) {n : GoNat} (hn : n.Ok) (hl : GoLen xs.length) :
    sliceTake xs n = xs.take n.val := by
  unfold sliceTake
  rw [goSlice_take, clampIndex_spec hn hl]
  by_cases h : n.val ≤ xs.length
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right (by omega)]
    rw [List.take_length, List.take_of_length_le (show xs.length ≤ n.val by omega)]

theorem sliceDrop_eq {α : Type} (xs : List α) {n : GoNat} (hn : n.Ok) (hl : GoLen xs.length) :
    sliceDrop xs n = xs.drop n.val := by
  unfold sliceDrop
  rw [goSlice_drop, clampIndex_spec hn hl]
  by_cases h : n.val ≤ xs.length
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right (by omega)]
    rw [List.drop_length, List.drop_of_length_le (show xs.length ≤ n.val by omega)]

/- source: runtime/go/rt/rt.go
func FilterMap[A, B any](xs []A, f func(A) Option[B]) []B {
	var out []B
	for _, x := range xs {
		if y := f(x); y.some {
			out = append(out, y.value)
		}
	}
	return out
}
-/
def goFilterMap {α β : Type} (xs : List α) (f : α → GoOption β) : List β :=
  goRange xs [] fun _ x out => if (f x).some then goAppend out (f x).value else out

theorem goFilterMap_eq {α β : Type} (xs : List α) (f : α → GoOption β) :
    goFilterMap xs f = xs.filterMap fun x => (f x).denote := by
  unfold goFilterMap goRange goAppend
  have key : ∀ (ys : List α) (out : List β),
      ys.foldl (fun out x => if (f x).some then out ++ [(f x).value] else out) out =
        out ++ ys.filterMap fun x => (f x).denote := by
    intro ys
    induction ys with
    | nil => intro out; simp
    | cons y ys ih =>
      intro out
      rw [List.foldl_cons, List.filterMap_cons]
      by_cases hy : (f y).some = true
      · have hd : (f y).denote = some (f y).value := by simp [GoOption.denote, hy]
        simp only [hy, ite_true, hd]; rw [ih]; simp
      · have hd : (f y).denote = none := by simp [GoOption.denote, hy]
        simp only [hy, Bool.false_eq_true, ite_false, hd]; rw [ih]
  have := goRange_fold (fun out x => if (f x).some then out ++ [(f x).value] else out) xs 0 []
  rw [this, key]
  simp

/- source: runtime/go/rt/rt.go
func Set[A any](xs []A, i Nat, v A) []A {
	k := clampIndex(i, len(xs))
	if k == len(xs) {
		return xs
	}
	out := slices.Clone(xs)
	out[k] = v
	return out
}
-/
def goSetA {α : Type} (xs : List α) (i : GoNat) (v : α) : List α :=
  let k := clampIndex i xs.length
  if k < xs.length then goSet (goClone xs) k v else xs

theorem goSetA_eq {α : Type} (xs : List α) {i : GoNat} (hi : i.Ok) (hl : GoLen xs.length) (v : α) :
    goSetA xs i v = if i.val < xs.length then xs.set i.val v else xs := by
  unfold goSetA
  simp only [clampIndex_spec hi hl]
  by_cases h : i.val < xs.length
  · have : min i.val xs.length = i.val := Nat.min_eq_left (by omega)
    simp [this, h, goSet, goClone]
  · have : min i.val xs.length = xs.length := Nat.min_eq_right (by omega)
    simp [this, h]

/- source: runtime/go/rt/rt.go
func Modify[A any](xs []A, i Nat, f func(A) A) []A {
	k := clampIndex(i, len(xs))
	if k == len(xs) {
		return xs
	}
	out := slices.Clone(xs)
	out[k] = f(xs[k])
	return out
}
-/
def goModify {α : Type} (xs : List α) (i : GoNat) (f : α → α) : List α :=
  let k := clampIndex i xs.length
  if h : k < xs.length then goSet (goClone xs) k (f (goIndex xs k h)) else xs

theorem goModify_eq {α : Type} (xs : List α) {i : GoNat} (hi : i.Ok) (hl : GoLen xs.length) (f : α → α) :
    goModify xs i f = match xs[i.val]? with | some x => xs.set i.val (f x) | none => xs := by
  unfold goModify
  simp only [clampIndex_spec hi hl]
  by_cases h : i.val < xs.length
  · have : min i.val xs.length = i.val := Nat.min_eq_left (by omega)
    simp [this, h, goSet, goClone, goIndex]
  · have : min i.val xs.length = xs.length := Nat.min_eq_right (by omega)
    simp [this, h]

/- source: runtime/go/rt/rt.go
func GetD[A any](xs []A, i Nat, d A) A {
	if k := clampIndex(i, len(xs)); k < len(xs) {
		return xs[k]
	}
	return d
}
-/
def sliceGetD {α : Type} (xs : List α) (i : GoNat) (d : α) : α :=
  let k := clampIndex i xs.length
  if h : k < xs.length then goIndex xs k h else d

theorem sliceGetD_eq {α : Type} (xs : List α) {i : GoNat} (hi : i.Ok) (hl : GoLen xs.length) (d : α) :
    sliceGetD xs i d = xs.getD i.val d := by
  unfold sliceGetD
  simp only [clampIndex_spec hi hl]
  by_cases h : i.val < xs.length
  · have : min i.val xs.length = i.val := Nat.min_eq_left (by omega)
    simp [this, h, goIndex, List.getD_eq_getElem?_getD]
  · have : min i.val xs.length = xs.length := Nat.min_eq_right (by omega)
    simp [this, h, List.getD_eq_getElem?_getD]

/- source: runtime/go/rt/rt.go
func EraseIdx[A any](xs []A, i Nat) []A {
	k := clampIndex(i, len(xs))
	if k == len(xs) {
		return xs
	}
	return slices.Concat(xs[:k], xs[k+1:])
}
-/
def sliceEraseIdx {α : Type} (xs : List α) (i : GoNat) : List α :=
  let k := clampIndex i xs.length
  if k = xs.length then xs
  else goSlicesConcat (goSlice xs 0 k) (goSlice xs (k + 1) xs.length)

theorem sliceEraseIdx_eq {α : Type} (xs : List α) {i : GoNat} (hi : i.Ok) (hl : GoLen xs.length) :
    sliceEraseIdx xs i = xs.eraseIdx i.val := by
  unfold sliceEraseIdx
  simp only [clampIndex_spec hi hl]
  by_cases h : i.val < xs.length
  · have : min i.val xs.length = i.val := Nat.min_eq_left (by omega)
    rw [this, if_neg (by omega), goSlicesConcat, goSlice_take, goSlice_drop,
      List.eraseIdx_eq_take_drop_succ]
  · have : min i.val xs.length = xs.length := Nat.min_eq_right (by omega)
    rw [this, if_pos rfl, List.eraseIdx_of_length_le (by omega)]

/- source: runtime/go/rt/rt.go
func Extract[A any](xs []A, start, stop Nat) []A {
	a, b := clampIndex(start, len(xs)), clampIndex(stop, len(xs))
	if a >= b {
		return nil
	}
	return xs[a:b:b]
}

-/
def sliceExtract {α : Type} (xs : List α) (start stop : GoNat) : List α :=
  let a := clampIndex start xs.length
  let b := clampIndex stop xs.length
  if a ≥ b then [] else goSlice xs a b

theorem sliceExtract_eq {α : Type} (xs : List α) {start stop : GoNat} (h1 : start.Ok) (h2 : stop.Ok)
    (hl : GoLen xs.length) :
    sliceExtract xs start stop = (xs.drop start.val).take (stop.val - start.val) := by
  unfold sliceExtract
  simp only [clampIndex_spec h1 hl, clampIndex_spec h2 hl]
  by_cases hge : min start.val xs.length ≥ min stop.val xs.length
  · rw [if_pos hge]
    by_cases hs : stop.val ≤ start.val
    · rw [show stop.val - start.val = 0 by omega]; simp
    · rw [List.drop_of_length_le (by omega)]; simp
  · rw [if_neg hge]
    unfold goSlice
    have h3 : start.val < xs.length := by omega
    have h4 : start.val < stop.val := by omega
    have : min start.val xs.length = start.val := Nat.min_eq_left (by omega)
    rw [this]
    by_cases h5 : stop.val ≤ xs.length
    · rw [Nat.min_eq_left h5]
    · rw [Nat.min_eq_right (by omega), List.take_of_length_le (by simp),
        List.take_of_length_le (by simp; omega)]

/-! ## Sums and ranges -/

-- model: `var s Nat` and `var s Int` (the Go specification, "Variable declarations", "The zero
-- value"): a struct whose fields are their types' zero values, the number 0 in both
-- representations (`small = 0`, no `big`).
def zeroNat : GoNat := ⟨0, none⟩
def zeroInt : GoInt := ⟨0, none⟩

/- source: runtime/go/rt/rt.go
func SumNat(xs []Nat) Nat {
	var s Nat
	for _, x := range xs {
		s = s.Add(x)
	}
	return s
}
-/
def goSumNat (xs : List GoNat) : GoNat :=
  goRange xs zeroNat fun _ x s => natAdd s x

/- source: runtime/go/rt/rt.go
func SumInt(xs []Int) Int {
	var s Int
	for _, x := range xs {
		s = s.Add(x)
	}
	return s
}
-/
def goSumInt (xs : List GoInt) : GoInt :=
  goRange xs zeroInt fun _ x s => intAdd s x

theorem goSumNat_spec (xs : List GoNat) (hx : ∀ x ∈ xs, x.Ok) :
    (goSumNat xs).Ok ∧ (goSumNat xs).val = (xs.map GoNat.val).foldl (· + ·) 0 := by
  unfold goSumNat goRange
  rw [goRange_fold (fun s x => natAdd s x) xs 0 zeroNat]
  have key : ∀ (ys : List GoNat) (s : GoNat), s.Ok → (∀ x ∈ ys, x.Ok) →
      (ys.foldl (fun s x => natAdd s x) s).Ok ∧
        (ys.foldl (fun s x => natAdd s x) s).val = (ys.map GoNat.val).foldl (· + ·) s.val := by
    intro ys
    induction ys with
    | nil => intro s hs _; simpa using hs
    | cons y ys ih =>
      intro s hs hy
      rw [List.foldl_cons]
      have hy' := hy y List.mem_cons_self
      obtain ⟨h1, h2⟩ := natAdd_correct s y hs hy'
      obtain ⟨h3, h4⟩ := ih (natAdd s y) h1 (fun z hz => hy z (List.mem_cons_of_mem _ hz))
      refine ⟨h3, ?_⟩
      rw [h4, h2]; simp
  obtain ⟨h1, h2⟩ := key xs zeroNat (show (0 : Nat) < 2 ^ 64 by omega) hx
  refine ⟨h1, ?_⟩
  rw [h2]; rfl

theorem goSumInt_spec (xs : List GoInt) (hx : ∀ x ∈ xs, x.Ok) :
    (goSumInt xs).Ok ∧ (goSumInt xs).val = (xs.map GoInt.val).foldl (· + ·) 0 := by
  unfold goSumInt goRange
  rw [goRange_fold (fun s x => intAdd s x) xs 0 zeroInt]
  have key : ∀ (ys : List GoInt) (s : GoInt), s.Ok → (∀ x ∈ ys, x.Ok) →
      (ys.foldl (fun s x => intAdd s x) s).Ok ∧
        (ys.foldl (fun s x => intAdd s x) s).val = (ys.map GoInt.val).foldl (· + ·) s.val := by
    intro ys
    induction ys with
    | nil => intro s hs _; simpa using hs
    | cons y ys ih =>
      intro s hs hy
      rw [List.foldl_cons]
      have hy' := hy y List.mem_cons_self
      obtain ⟨h1, h2⟩ := intAdd_correct s y hs hy'
      obtain ⟨h3, h4⟩ := ih (intAdd s y) h1 (fun z hz => hy z (List.mem_cons_of_mem _ hz))
      refine ⟨h3, ?_⟩
      rw [h4, h2]; simp
  obtain ⟨h1, h2⟩ := key xs zeroInt (show -2 ^ 63 ≤ (0 : Int) ∧ (0 : Int) < 2 ^ 63 by omega) hx
  refine ⟨h1, ?_⟩
  rw [h2]; rfl

/- source: runtime/go/rt/rt.go
func (n Nat) Int() int {
	if n.big != "" || n.small > math.MaxInt {
		panic("rt: index out of range")
	}
	return int(n.small)
}
-/
def natInt (n : GoNat) : Option Nat :=
  if n.big.isSome || decide (n.small > 2 ^ 63 - 1) then none else some n.small

/- source: runtime/go/rt/rt.go
func Range(n Nat) []Nat {
	out := make([]Nat, n.Int())
	for i := range out {
		out[i] = NatOf(uint64(i))
	}
	return out
}
-/
def goRangeNat (n : GoNat) : Option (List GoNat) :=
  (natInt n).map fun k =>
    let out := goMake k zeroNat
    goRange out out fun i _ out => goSet out i (natOf i)

theorem goRangeNat_spec (n : GoNat) (hn : n.Ok) (r : List GoNat) (h : goRangeNat n = some r) :
    n.val < 2 ^ 63 ∧ r = (List.range n.val).map natOf := by
  unfold goRangeNat natInt at h
  split at h
  · simp at h
  · rename_i hn'
    simp only [Option.map_some] at h
    have hb : n.big = none := by
      cases hb : n.big with
      | none => rfl
      | some _ => rw [hb] at hn'; simp at hn'
    have hv := val_none_nat hb
    have hs : n.small ≤ 2 ^ 63 - 1 := by
      rw [hb] at hn'; simp at hn'; omega
    have h2 := Option.some.inj h
    rw [hv]
    refine ⟨by omega, ?_⟩
    rw [← h2]
    unfold goRange goMake
    rw [goRange_set (fun i _ => natOf i) (List.replicate n.small zeroNat) 0 _ (by simp)]
    simp only [List.take_zero, List.nil_append]
    calc (List.replicate n.small zeroNat).zipIdx.map (fun p => natOf p.2)
        = ((List.replicate n.small zeroNat).zipIdx.map Prod.snd).map natOf := by rw [List.map_map]; rfl
      _ = (List.range n.small).map natOf := by
        rw [List.zipIdx_map_snd, List.length_replicate, List.range_eq_range']

/-! ## Strings, characters and numbers as text -/

-- model: `utf8.RuneCountInString(s)` (unicode/utf8): the number of runes in `s`; the Go string
-- holds the UTF-8 encoding of the Lean string, whose runes are its characters
-- (Leanto: `rt.CheckString` on entry), so the count is Lean's `String.length`.
def goRuneCount (s : String) : Nat := s.length

/- source: runtime/go/rt/rt.go
func StrLength(s string) Nat { return NatOf(uint64(utf8.RuneCountInString(s))) }
-/
def goStrLength (s : String) : GoNat := natOf (goRuneCount s)

theorem goStrLength_spec (s : String) : (goStrLength s).Ok ∧ (goStrLength s).val = s.length :=
  natOf_spec s.length

/- source: runtime/go/rt/rt.go
func CharOfNat(n Nat) rune {
	v, ok := n.Uint64()
	if !ok {
		return 0
	}
	if v < 0xD800 || (v > 0xDFFF && v <= 0x10FFFF) {
		return rune(v)
	}
	return 0
}
-/
def goCharOfNat (n : GoNat) : Nat :=
  let r := natUint64 n
  if !r.2 then 0
  else if r.1 < 0xD800 ∨ (r.1 > 0xDFFF ∧ r.1 ≤ 0x10FFFF) then r.1
  else 0

theorem char_ofNat_invalid {x : Nat} (hx : ¬ x.isValidChar) : Char.ofNat x = Char.ofNat 0 := by
  unfold Char.ofNat; rw [dif_neg hx]; rfl

theorem goCharOfNat_spec {n : GoNat} (hn : n.Ok) : Char.ofNat (goCharOfNat n) = Char.ofNat n.val := by
  unfold goCharOfNat natUint64
  cases hb : n.big with
  | none =>
    have hv := val_none_nat hb
    simp only [hb, Option.isNone_none, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hv]
    by_cases h : n.small < 0xD800 ∨ (n.small > 0xDFFF ∧ n.small ≤ 0x10FFFF)
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte]
      exact (char_ofNat_invalid (by unfold Nat.isValidChar; omega)).symm
  | some k =>
    have hk := big_val_ge hn hb
    have hv : n.val = k := by unfold GoNat.val; rw [hb]; rfl
    simp only [hb, Option.isNone_some, Bool.not_false, ↓reduceIte]
    rw [hv]
    exact (char_ofNat_invalid (by unfold Nat.isValidChar; omega)).symm

-- model: `strconv.FormatUint(x, 10)` and `strconv.FormatInt(x, 10)` (strconv): the decimal
-- digits of `x`, with a leading `-` for a negative `x`; `(*big.Int).String()` (math/big): the
-- decimal representation of the number, `x.Text(10)`. Lean's `Nat.repr` and `Int.repr` are those
-- digits.
def goFormatUint (x : Nat) : String := Nat.repr x
def goFormatInt (x : Int) : String := Int.repr x
def goBigString (x : Int) : String := Int.repr x

/- source: runtime/go/rt/rt.go
func (n Nat) String() string {
	if n.big == "" {
		return strconv.FormatUint(n.small, 10)
	}
	var x big.Int
	return n.view(&x).String()
}
-/
def goNatString (n : GoNat) : String :=
  if n.big.isNone then goFormatUint n.small else goBigString n.view

/- source: runtime/go/rt/rt.go
func (a Int) String() string {
	if a.big == "" {
		return strconv.FormatInt(a.small, 10)
	}
	var x big.Int
	return a.view(&x).String()
}
-/
def goIntString (a : GoInt) : String :=
  if a.big.isNone then goFormatInt a.small else goBigString a.view

theorem goNatString_spec {n : GoNat} (hn : n.Ok) : goNatString n = Nat.repr n.val := by
  unfold goNatString
  cases hb : n.big with
  | none => simp [goFormatUint, val_none_nat hb]
  | some k => simp [goBigString, GoNat.view, GoNat.val, hb, Int.repr]

theorem goIntString_spec {a : GoInt} (ha : a.Ok) : goIntString a = Int.repr a.val := by
  unfold goIntString
  cases hb : a.big with
  | none => simp [goFormatInt, val_none_int hb]
  | some k => simp [goBigString, GoInt.view, GoInt.val, hb]

/-! ## Find, partition, zip, fold from the right, replicate, set, modify, join -/

-- model: `for i := range n` over an integer (the Go specification, "For statements with range
-- clause", Go 1.22): the body runs for `i = 0, 1, …, n-1`.
def goRangeInt {σ : Type} (n : Nat) (s : σ) (body : Nat → σ → σ) : σ :=
  (List.range n).foldl (fun s i => body i s) s

-- model: `xs[i]` for an index in range (the Go specification, "Index expressions"); an index out
-- of range panics, so what `d` stands for is never read by a run that returns: the theorems
-- below do not depend on it.
def goAt {α : Type} (xs : List α) (i : Nat) (d : α) : α := xs.getD i d

/- source: runtime/go/rt/rt.go
func Find[A any](xs []A, p func(A) bool) Option[A] {
	for _, x := range xs {
		if p(x) {
			return Some(x)
		}
	}
	return None[A]()
}
-/
def goFind {α : Type} (xs : List α) (p : α → Bool) (z : α) : GoOption α :=
  (goRangeRet xs fun _ x => if p x then some (goSome x) else none).getD (goNone z)

theorem goFind_denote {α : Type} (xs : List α) (p : α → Bool) (z : α) :
    (goFind xs p z).denote = xs.find? p := by
  unfold goFind goRangeRet
  have key : ∀ (ys : List α) (k : Nat),
      (ys.zipIdx k).findSome? (fun q => if p q.1 then some (goSome q.1) else none) =
        (ys.find? p).map goSome := by
    intro ys
    induction ys with
    | nil => intro k; simp
    | cons y ys ih =>
      intro k
      rw [List.zipIdx_cons, List.findSome?_cons, List.find?_cons]
      by_cases hy : p y = true
      · simp [hy]
      · simp only [hy]; simpa using ih (k + 1)
  rw [key]
  cases h : xs.find? p with
  | none => simp [goNone, GoOption.denote]
  | some a => simp [goSome, GoOption.denote]

/- source: runtime/go/rt/rt.go
func Partition[A any](xs []A, p func(A) bool) Pair[[]A, []A] {
	var yes, no []A
	for _, x := range xs {
		if p(x) {
			yes = append(yes, x)
		} else {
			no = append(no, x)
		}
	}
	return Pair[[]A, []A]{Fst: yes, Snd: no}
}
-/
def goPartition {α : Type} (xs : List α) (p : α → Bool) : List α × List α :=
  goRange xs ([], []) fun _ x s => if p x then (goAppend s.1 x, s.2) else (s.1, goAppend s.2 x)

theorem goPartition_eq {α : Type} (xs : List α) (p : α → Bool) :
    goPartition xs p = (xs.filter p, xs.filter (fun x => !p x)) := by
  unfold goPartition goRange goAppend
  have key : ∀ (ys : List α) (a b : List α),
      ys.foldl (fun (s : List α × List α) x => if p x then (s.1 ++ [x], s.2) else (s.1, s.2 ++ [x])) (a, b) =
        (a ++ ys.filter p, b ++ ys.filter (fun x => !p x)) := by
    intro ys
    induction ys with
    | nil => intro a b; simp
    | cons y ys ih =>
      intro a b
      rw [List.foldl_cons]
      by_cases hy : p y = true
      · simp only [hy, ite_true]; rw [ih]; simp [List.filter_cons, hy]
      · simp only [hy, Bool.false_eq_true, ite_false]; rw [ih]; simp [List.filter_cons, hy]
  have := goRange_fold (fun (s : List α × List α) x =>
    if p x then (s.1 ++ [x], s.2) else (s.1, s.2 ++ [x])) xs 0 ([], [])
  rw [this, key]
  simp

/- source: runtime/go/rt/rt.go
func Foldr[A, B any](xs []A, init B, f func(A, B) B) B {
	acc := init
	for i := len(xs) - 1; i >= 0; i-- {
		acc = f(xs[i], acc)
	}
	return acc
}

-/
def goFoldrLoop {α β : Type} (xs : List α) (f : α → β → β) (d : α) : Nat → β → β
  | 0, acc => acc
  | i + 1, acc => goFoldrLoop xs f d i (f (goAt xs i d) acc)

-- model: `for i := len(xs) - 1; i >= 0; i-- { acc = f(xs[i], acc) }` (the Go specification,
-- "For statements with for clause"): the body runs for `i = len-1, …, 0` in that order
-- (`goFoldrLoop`, the loop from `i` down).
def goFoldr {α β : Type} (xs : List α) (init : β) (f : α → β → β) (d : α) : β :=
  goFoldrLoop xs f d xs.length init

theorem goFoldrLoop_eq {α β : Type} (xs : List α) (f : α → β → β) (d : α) :
    ∀ (i : Nat), i ≤ xs.length → ∀ acc, goFoldrLoop xs f d i acc = (xs.take i).foldr f acc := by
  intro i
  induction i with
  | zero => intro _ acc; simp [goFoldrLoop]
  | succ i ih =>
    intro hi acc
    rw [goFoldrLoop, ih (by omega)]
    have hget : goAt xs i d = xs[i] := by
      unfold goAt; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    rw [hget, List.take_succ_eq_append_getElem (by omega), List.foldr_append]
    rfl

theorem goFoldr_eq {α β : Type} (xs : List α) (init : β) (f : α → β → β) (d : α) :
    goFoldr xs init f d = xs.foldr f init := by
  unfold goFoldr
  rw [goFoldrLoop_eq xs f d xs.length (Nat.le_refl _), List.take_length]

/- source: runtime/go/rt/rt.go
func Zip[A, B any](xs []A, ys []B) []Pair[A, B] {
	n := min(len(xs), len(ys))
	out := make([]Pair[A, B], n)
	for i := range n {
		out[i] = Pair[A, B]{Fst: xs[i], Snd: ys[i]}
	}
	return out
}

-/
def goZip {α β : Type} (xs : List α) (ys : List β) (z : GoPair α β) (da : α) (db : β) :
    List (GoPair α β) :=
  let n := min xs.length ys.length
  goRangeInt n (goMake n z) fun i out => goSet out i (goPairOf (goAt xs i da) (goAt ys i db))

/- source: runtime/go/rt/rt.go
func ZipWith[A, B, C any](xs []A, ys []B, f func(A, B) C) []C {
	n := min(len(xs), len(ys))
	out := make([]C, n)
	for i := range n {
		out[i] = f(xs[i], ys[i])
	}
	return out
}

-/
def goZipWith {α β γ : Type} (xs : List α) (ys : List β) (f : α → β → γ) (z : γ) (da : α) (db : β) :
    List γ :=
  let n := min xs.length ys.length
  goRangeInt n (goMake n z) fun i out => goSet out i (f (goAt xs i da) (goAt ys i db))

/-- A loop over `range n` that sets index `i` to `g i` builds `(range n).map g`. -/
theorem goRangeInt_set {γ : Type} (g : Nat → γ) (n : Nat) (z : γ) :
    goRangeInt n (goMake n z) (fun i out => goSet out i (g i)) = (List.range n).map g := by
  unfold goRangeInt goMake
  have key : ∀ (m k : Nat) (out : List γ), out.length = k + m →
      (List.range' k m).foldl (fun out i => goSet out i (g i)) out =
        out.take k ++ (List.range' k m).map g := by
    intro m
    induction m with
    | zero =>
      intro k out h
      simp only [List.range'_zero, List.foldl_nil, List.map_nil, List.append_nil]
      exact (List.take_of_length_le (by omega)).symm
    | succ m ih =>
      intro k out h
      rw [List.range'_succ, List.foldl_cons]
      have hlen : (goSet out k (g k)).length = (k + 1) + m := by
        unfold goSet; rw [List.length_set]; omega
      rw [ih (k + 1) _ hlen]
      have hk : k < out.length := by omega
      unfold goSet
      rw [take_set_succ out k _ hk]
      simp
  rw [List.range_eq_range', key n 0 _ (by simp)]
  simp

theorem goZip_eq {α β : Type} (xs : List α) (ys : List β) (z : GoPair α β) (da : α) (db : β) :
    (goZip xs ys z da db).map (fun q => (q.fst, q.snd)) = xs.zip ys := by
  unfold goZip
  rw [goRangeInt_set (fun i => goPairOf (goAt xs i da) (goAt ys i db))]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hi : i < min xs.length ys.length := by simpa using h1
    have hx : i < xs.length := by omega
    have hy : i < ys.length := by omega
    simp [goAt, goPairOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx,
      List.getElem?_eq_getElem hy]

theorem goZipWith_eq {α β γ : Type} (xs : List α) (ys : List β) (f : α → β → γ) (z : γ) (da : α)
    (db : β) : goZipWith xs ys f z da db = (xs.zip ys).map (fun q => f q.1 q.2) := by
  unfold goZipWith
  rw [goRangeInt_set (fun i => f (goAt xs i da) (goAt ys i db))]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hi : i < min xs.length ys.length := by simpa using h1
    have hx : i < xs.length := by omega
    have hy : i < ys.length := by omega
    simp [goAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx,
      List.getElem?_eq_getElem hy]

/-! ## Bitwise Nat operations (rt.go:530-555) -/

-- model: math/big Int.And, Int.Or, Int.Xor on non-negative operands (package math/big:
-- "And sets z = x & y", with the two's-complement semantics of the bitwise operators; for
-- non-negative x and y these are the bitwise operations on the numbers).
def bigAnd (x y : Int) : Int := ((x.toNat &&& y.toNat : Nat) : Int)
def bigOr (x y : Int) : Int := ((x.toNat ||| y.toNat : Nat) : Int)
def bigXor (x y : Int) : Int := ((x.toNat ^^^ y.toNat : Nat) : Int)

/- source: runtime/go/rt/rt.go
func (n Nat) And(m Nat) Nat {
	if n.big == "" && m.big == "" {
		return Nat{small: n.small & m.small}
	}
	var x, y, z big.Int
	return natOwned(z.And(n.view(&x), m.view(&y)))
}

-/
def natAnd (n m : GoNat) : GoNat :=
  if n.big = none ∧ m.big = none then ⟨n.small &&& m.small, none⟩
  else natOwned (bigAnd n.view m.view)

/- source: runtime/go/rt/rt.go
func (n Nat) Or(m Nat) Nat {
	if n.big == "" && m.big == "" {
		return Nat{small: n.small | m.small}
	}
	var x, y, z big.Int
	return natOwned(z.Or(n.view(&x), m.view(&y)))
}

-/
def natOr (n m : GoNat) : GoNat :=
  if n.big = none ∧ m.big = none then ⟨n.small ||| m.small, none⟩
  else natOwned (bigOr n.view m.view)

/- source: runtime/go/rt/rt.go
func (n Nat) Xor(m Nat) Nat {
	if n.big == "" && m.big == "" {
		return Nat{small: n.small ^ m.small}
	}
	var x, y, z big.Int
	return natOwned(z.Xor(n.view(&x), m.view(&y)))
}

-/
def natXor (n m : GoNat) : GoNat :=
  if n.big = none ∧ m.big = none then ⟨n.small ^^^ m.small, none⟩
  else natOwned (bigXor n.view m.view)

theorem natAnd_correct (n m : GoNat) (hn : n.Ok) (hm : m.Ok) :
    (natAnd n m).Ok ∧ (natAnd n m).val = n.val &&& m.val := by
  unfold natAnd
  by_cases h : n.big = none ∧ m.big = none
  · obtain ⟨h1, h2⟩ := h
    have hn' := (ok_none_nat h1).mp hn
    have hm' := (ok_none_nat h2).mp hm
    rw [if_pos ⟨h1, h2⟩, val_none_nat h1, val_none_nat h2]
    exact ⟨ok_mk_none (Nat.and_lt_two_pow _ hm'), rfl⟩
  · rw [if_neg h]
    have e : bigAnd n.view m.view = ((n.val &&& m.val : Nat) : Int) := by
      unfold bigAnd GoNat.view; simp
    rw [e, natOwned_nat]; exact natOf_spec _

theorem natOr_correct (n m : GoNat) (hn : n.Ok) (hm : m.Ok) :
    (natOr n m).Ok ∧ (natOr n m).val = n.val ||| m.val := by
  unfold natOr
  by_cases h : n.big = none ∧ m.big = none
  · obtain ⟨h1, h2⟩ := h
    have hn' := (ok_none_nat h1).mp hn
    have hm' := (ok_none_nat h2).mp hm
    rw [if_pos ⟨h1, h2⟩, val_none_nat h1, val_none_nat h2]
    exact ⟨ok_mk_none (Nat.or_lt_two_pow hn' hm'), rfl⟩
  · rw [if_neg h]
    have e : bigOr n.view m.view = ((n.val ||| m.val : Nat) : Int) := by
      unfold bigOr GoNat.view; simp
    rw [e, natOwned_nat]; exact natOf_spec _

theorem natXor_correct (n m : GoNat) (hn : n.Ok) (hm : m.Ok) :
    (natXor n m).Ok ∧ (natXor n m).val = n.val ^^^ m.val := by
  unfold natXor
  by_cases h : n.big = none ∧ m.big = none
  · obtain ⟨h1, h2⟩ := h
    have hn' := (ok_none_nat h1).mp hn
    have hm' := (ok_none_nat h2).mp hm
    rw [if_pos ⟨h1, h2⟩, val_none_nat h1, val_none_nat h2]
    exact ⟨ok_mk_none (Nat.xor_lt_two_pow hn' hm'), rfl⟩
  · rw [if_neg h]
    have e : bigXor n.view m.view = ((n.val ^^^ m.val : Nat) : Int) := by
      unfold bigXor GoNat.view; simp
    rw [e, natOwned_nat]; exact natOf_spec _

/-! ## `MergeSort` (rt.go:1493) -/

/-- Lean's `List.merge` as a function: the left head goes first when `le` holds of it and the right
head. -/
def pmerge {α : Type} (le : α → α → Bool) : List α → List α → List α
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => if le x y then x :: pmerge le xs (y :: ys) else y :: pmerge le (x :: xs) ys
termination_by xs ys => xs.length + ys.length
decreasing_by
  all_goals (try simp_wf)
  all_goals omega

/-- Lean's `List.mergeSort`: split after `(n + 1) / 2`, sort the halves, merge. -/
def msort {α : Type} (le : α → α → Bool) (xs : List α) : List α :=
  if h : xs.length < 2 then xs
  else pmerge le (msort le (xs.take ((xs.length + 1) / 2))) (msort le (xs.drop ((xs.length + 1) / 2)))
termination_by xs.length
decreasing_by
  all_goals (try simp_wf)
  all_goals (try simp only [List.length_take, List.length_drop] at *)
  all_goals omega

-- model: the loop `for i < len(l) && j < len(r) { body }` (the Go specification, "For statements
-- with for clause"): while the condition holds the body runs; `goMergeLoop` is that loop's state
-- (`i`, `j`, `out`) after each run, ending with the two `append`s after the loop.
def goMergeLoop {α : Type} (le : α → α → Bool) (l r : List α) (i j : Nat) (out : List α) : List α :=
  if h : i < l.length ∧ j < r.length then
    if le l[i] r[j] then goMergeLoop le l r (i + 1) j (out ++ [l[i]])
    else goMergeLoop le l r i (j + 1) (out ++ [r[j]])
  else (out ++ goSlice l i l.length) ++ goSlice r j r.length
termination_by (l.length - i) + (r.length - j)
decreasing_by
  all_goals (try simp_wf)
  all_goals omega

/- source: runtime/go/rt/rt.go
func MergeSort[A any](xs []A, le func(A, A) bool) []A {
	if len(xs) < 2 {
		return xs
	}
	mid := (len(xs) + 1) / 2
	l, r := MergeSort(xs[:mid:mid], le), MergeSort(xs[mid:], le)
	out := make([]A, 0, len(xs))
	i, j := 0, 0
	for i < len(l) && j < len(r) {
		if le(l[i], r[j]) {
			out = append(out, l[i])
			i++
		} else {
			out = append(out, r[j])
			j++
		}
	}
	out = append(out, l[i:]...)
	return append(out, r[j:]...)
}
-/
def goMergeSort {α : Type} (le : α → α → Bool) (xs : List α) : List α :=
  if h : xs.length < 2 then xs
  else
    let mid := (xs.length + 1) / 2
    let l := goMergeSort le (goSlice xs 0 mid)
    let r := goMergeSort le (goSlice xs mid xs.length)
    goMergeLoop le l r 0 0 []
termination_by xs.length
decreasing_by
  all_goals (try simp_wf)
  all_goals (try simp only [goSlice, List.length_take, List.length_drop] at *)
  all_goals omega

theorem goMergeLoop_eq {α : Type} (le : α → α → Bool) (l r : List α) :
    ∀ (i j : Nat) (out : List α), i ≤ l.length → j ≤ r.length →
      goMergeLoop le l r i j out = out ++ pmerge le (l.drop i) (r.drop j) := by
  intro i j
  induction h : (l.length - i) + (r.length - j) using Nat.strongRecOn generalizing i j with
  | _ n ih =>
    intro out hi hj
    rw [goMergeLoop]
    by_cases hc : i < l.length ∧ j < r.length
    · rw [dif_pos hc]
      have e1 : l.drop i = l[i] :: l.drop (i + 1) := List.drop_eq_getElem_cons hc.1
      have e2 : r.drop j = r[j] :: r.drop (j + 1) := List.drop_eq_getElem_cons hc.2
      by_cases hle : le l[i] r[j] = true
      · rw [if_pos hle, ih ((l.length - (i + 1)) + (r.length - j)) (by omega) (i + 1) j rfl (out ++ [l[i]]) (by omega) hj]
        rw [e1, e2, pmerge, if_pos hle, ← e2]; simp
      · rw [if_neg hle, ih ((l.length - i) + (r.length - (j + 1))) (by omega) i (j + 1) rfl (out ++ [r[j]]) hi (by omega)]
        rw [e1, e2, pmerge, if_neg hle, ← e1]; simp
    · rw [dif_neg hc]
      rw [goSlice_drop, goSlice_drop]
      by_cases h1 : i < l.length
      · have h2 : r.length ≤ j := by omega
        have : r.drop j = [] := List.drop_of_length_le h2
        rw [this]
        cases hl : l.drop i with
        | nil => simp [pmerge]
        | cons a t => simp [pmerge]
      · have h1' : l.length ≤ i := by omega
        have : l.drop i = [] := List.drop_of_length_le h1'
        rw [this]; simp [pmerge]

theorem goMergeSort_eq {α : Type} (le : α → α → Bool) : ∀ (xs : List α), goMergeSort le xs = msort le xs := by
  intro xs
  induction h : xs.length using Nat.strongRecOn generalizing xs with
  | _ n ih =>
    rw [goMergeSort, msort]
    by_cases hc : xs.length < 2
    · rw [dif_pos hc, dif_pos hc]
    · rw [dif_neg hc, dif_neg hc]
      have e1 : (xs.take ((xs.length + 1) / 2)).length < n := by simp only [List.length_take]; omega
      have e2 : (xs.drop ((xs.length + 1) / 2)).length < n := by simp only [List.length_drop]; omega
      simp only [goSlice_take, goSlice_drop]
      rw [ih _ e1 _ rfl, ih _ e2 _ rfl]
      rw [goMergeLoop_eq le _ _ 0 0 [] (Nat.zero_le _) (Nat.zero_le _)]
      simp

end RuntimeGo
