/-!
# `runtime/ts/runtime.ts`: the IR's lists and options, and the conversions at the boundary

Inside generated code a Lean `List` is a chain of cons cells and an `Option` is a tagged
object (runtime.ts, "Lists and options"); host code passes and receives arrays and
`T | null`. This file transcribes the runtime functions that build those values and convert
between the two forms, and proves that the conversions are inverse to each other (an
exported function converts its arguments in and its result out: `TS.fnDecl`, `convE`).

Host models (the `-- model:` definitions, ECMA-262):
* a chain of cons cells `{ tag: "cons", head, tail }` ending in `{ tag: "nil" }` is the Lean
  list of its heads, in order (`cellsOf`); a JavaScript array is the list of its elements;
* a host value of type `T | null` where no value of `T` is `null` is an `Option`: `null` is
  `none` (the backend boxes a `T` that can be `null`, `{ some: v }`: `boxedOfOption`);
* `out.push(v)` appends `v` (`Array.prototype.push`); `for (let i = n - 1; i >= 0; i--)`
  visits `n - 1, …, 0`; `for (let c = xs; c.tag === "cons"; c = c.tail)` visits the cells of
  the chain in order.
-/

namespace Correctness.Runtime.TSCons

/-! ## Host model (ECMA-262) -/

/-- -- model: `for (let i = n - 1; i >= 0; i--)`: the indices `n - 1, …, 0`, in that order
(ECMA-262, the `for` statement with `i--`). -/
def forDown (n : Nat) : List Nat := (List.range n).reverse

/-- -- model: `for (let c = xs; c.tag === "cons"; c = c.tail) out.push(c.head)`: each cell's
`head` pushed in chain order (ECMA-262, the `for` statement and `Array.prototype.push`,
over the chain modelled as its list of heads). -/
def walkPush : List α → List α → List α
  | out, [] => out
  | out, h :: t => walkPush (out ++ [h]) t

/-! ## The values -/

/- source: runtime/ts/runtime.ts
const NIL: Nil = Object.freeze({ tag: "nil" as const });
-/
/- source: runtime/ts/runtime.ts
export function nil<A = never>(): List<A> {
  return NIL;
}
-/
/-- `nil()`: the empty chain. -/
def nil : List α := []

/-- -- model: a sequence inside generated code: a JavaScript array or a chain of cons cells,
each the Lean list of its elements (`Array.isArray` tells them apart, ECMA-262). -/
inductive Seq (α : Type) where
  | arr (xs : List α)
  | chain (xs : List α)

/-- The elements of a sequence, in order. -/
def Seq.elems : Seq α → List α
  | .arr xs => xs
  | .chain xs => xs

/- source: runtime/ts/runtime.ts
export function cons<A>(head: A, tail: List<A> | readonly A[]): List<A> | readonly A[] {
  if (Array.isArray(tail)) return [head, ...(tail as readonly A[])];
  return { tag: "cons", head, tail: tail as List<A> };
}
-/
/-- `cons(h, t)`: a cell before the chain `t` (O(1)); onto an array, the array with `h`
first, as the IR's `list_cons` keeps the kind of its tail (`seqVal`). -/
def cons (h : α) : Seq α → Seq α
  | .arr xs => .arr (h :: xs)
  | .chain xs => .chain (h :: xs)

theorem cons_elems (h : α) (t : Seq α) : (cons h t).elems = h :: t.elems := by
  cases t <;> rfl

/- source: runtime/ts/runtime.ts
const NONE: OptNone = Object.freeze({ tag: "none" as const });
-/
/- source: runtime/ts/runtime.ts
export function none<A = never>(): Option<A> {
  return NONE;
}
-/
/-- `none()`. -/
def none : Option α := .none

/- source: runtime/ts/runtime.ts
export function some<A>(val: A): Option<A> {
  return { tag: "some", val };
}
-/
/-- `some(v)`. -/
def some (v : α) : Option α := .some v

/-! ## Lists and arrays -/

/- source: runtime/ts/runtime.ts
export function listOfArray<A>(xs: readonly A[]): List<A> {
  let out: List<A> = NIL;
  for (let i = xs.length - 1; i >= 0; i--) out = { tag: "cons", head: xs[i] as A, tail: out };
  return out;
}
-/
/-- `listOfArray(xs)`: from the last element down, each consed onto the chain. -/
def listOfArray [Inhabited α] (xs : List α) : List α :=
  (forDown xs.length).foldl (fun out i => xs[i]! :: out) nil

/- source: runtime/ts/runtime.ts
export function arrayOfList<A>(xs: List<A>): A[] {
  const out: A[] = [];
  for (let c = xs; c.tag === "cons"; c = c.tail) out.push(c.head);
  return out;
}
-/
/-- `arrayOfList(xs)`: each head pushed, in chain order. -/
def arrayOfList (xs : List α) : List α := walkPush [] xs

/- source: runtime/ts/runtime.ts
export function listOfArrayMap<A, B>(xs: readonly A[], f: (a: A) => B): List<B> {
  let out: List<B> = NIL;
  for (let i = xs.length - 1; i >= 0; i--) out = { tag: "cons", head: f(xs[i] as A), tail: out };
  return out;
}
-/
/-- `listOfArrayMap(xs, f)`: `listOfArray` of each element converted by `f`. -/
def listOfArrayMap [Inhabited α] (xs : List α) (f : α → β) : List β :=
  (forDown xs.length).foldl (fun out i => f xs[i]! :: out) nil

/- source: runtime/ts/runtime.ts
export function arrayOfListMap<A, B>(xs: List<A>, f: (a: A) => B): B[] {
  const out: B[] = [];
  for (let c = xs; c.tag === "cons"; c = c.tail) out.push(f(c.head));
  return out;
}
-/
/-- `arrayOfListMap(xs, f)`: each head converted by `f`, pushed in chain order. -/
def arrayOfListMap (xs : List α) (f : α → β) : List β := walkPush [] (xs.map f)

theorem walkPush_eq : ∀ (out xs : List α), walkPush out xs = out ++ xs
  | out, [] => by simp [walkPush]
  | out, h :: t => by rw [walkPush, walkPush_eq]; simp

/-- The loop of `listOfArray` over the first `k` indices: the first `k` elements before `acc`. -/
theorem foldl_forDown [Inhabited α] (xs : List α) (f : α → β) :
    ∀ (k : Nat) (acc : List β), k ≤ xs.length →
      (forDown k).foldl (fun out i => f xs[i]! :: out) acc = (xs.take k).map f ++ acc := by
  intro k
  induction k with
  | zero => intro acc _; simp [forDown]
  | succ k ih =>
    intro acc hk
    have hlt : k < xs.length := by omega
    rw [forDown, List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.foldl_cons]
    have := ih (f xs[k]! :: acc) (by omega)
    rw [forDown] at this
    rw [this, List.take_add_one, List.map_append]
    simp [getElem!_pos, hlt]

theorem listOfArray_eq [Inhabited α] (xs : List α) : listOfArray xs = xs := by
  have := foldl_forDown xs id xs.length [] (Nat.le_refl _)
  simpa [listOfArray, nil] using this

theorem arrayOfList_eq (xs : List α) : arrayOfList xs = xs := by
  simp [arrayOfList, walkPush_eq]

theorem listOfArrayMap_eq [Inhabited α] (xs : List α) (f : α → β) : listOfArrayMap xs f = xs.map f := by
  have := foldl_forDown xs f xs.length [] (Nat.le_refl _)
  simpa [listOfArrayMap, nil] using this

theorem arrayOfListMap_eq (xs : List α) (f : α → β) : arrayOfListMap xs f = xs.map f := by
  simp [arrayOfListMap, walkPush_eq]

/-- **Round trip, lists.** An array converted to the IR's list and back is the array. -/
theorem arrayOfList_listOfArray [Inhabited α] (xs : List α) : arrayOfList (listOfArray xs) = xs := by
  rw [listOfArray_eq, arrayOfList_eq]

/-- **Round trip, lists.** A list converted to an array and back is the list. -/
theorem listOfArray_arrayOfList [Inhabited α] (xs : List α) : listOfArray (arrayOfList xs) = xs := by
  rw [arrayOfList_eq, listOfArray_eq]

/-- **Round trip, lists of converted elements.** With element conversions inverse to each
other, a host array converted in and back out is the array. -/
theorem arrayOfListMap_listOfArrayMap [Inhabited α] (xs : List α) (f : α → β) (g : β → α)
    (hgf : ∀ a, g (f a) = a) : arrayOfListMap (listOfArrayMap xs f) g = xs := by
  rw [listOfArrayMap_eq, arrayOfListMap_eq, List.map_map]
  conv => rhs; rw [← List.map_id xs]
  exact List.map_congr_left (fun a _ => hgf a)

/-- **Round trip, lists of converted elements**, the other way. -/
theorem listOfArrayMap_arrayOfListMap [Inhabited β] (xs : List α) (f : α → β) (g : β → α)
    (hgf : ∀ a, g (f a) = a) : listOfArrayMap (arrayOfListMap xs f) g = xs := by
  rw [arrayOfListMap_eq, listOfArrayMap_eq, List.map_map]
  conv => rhs; rw [← List.map_id xs]
  exact List.map_congr_left (fun a _ => hgf a)

/-! ## Options and `T | null` -/

/- source: runtime/ts/runtime.ts
export function nullableOfOption<A, B = A>(o: Option<A>, f?: (a: A) => B): B | null {
  if (o.tag === "none") return null;
  return f === undefined ? (o.val as unknown as B) : f(o.val);
}
-/
/-- `nullableOfOption(o, f)`: `null` for `none`, the value converted by `f` (the identity when
`f` is omitted) for `some`. -/
def nullableOfOption (f : α → β) : Option α → Option β
  | .none => .none
  | .some v => .some (f v)

/- source: runtime/ts/runtime.ts
export function optionOfNullable<A, B = A>(x: A | null, f?: (a: A) => B): Option<B> {
  if (x === null) return NONE;
  return { tag: "some", val: f === undefined ? (x as unknown as B) : f(x) };
}
-/
/-- `optionOfNullable(x, f)`: `none` for `null`, else `some` of the value converted by `f`. -/
def optionOfNullable (f : α → β) : Option α → Option β
  | .none => none
  | .some v => some (f v)

/- source: runtime/ts/runtime.ts
export function boxedOfOption<A, B = A>(o: Option<A>, f?: (a: A) => B): Some<B> | null {
  if (o.tag === "none") return null;
  return { some: f === undefined ? (o.val as unknown as B) : f(o.val) };
}
-/
/-- `boxedOfOption(o, f)`: `null` for `none`, `{ some: v }` for `some v` (modelled as `some v`:
the box is how host code tells a `some` of a value that can be `null` from `none`). -/
def boxedOfOption (f : α → β) : Option α → Option β
  | .none => .none
  | .some v => .some (f v)

/- source: runtime/ts/runtime.ts
export function optionOfBoxed<A, B = A>(x: Some<A> | null, f?: (a: A) => B): Option<B> {
  if (x === null) return NONE;
  return { tag: "some", val: f === undefined ? (x.some as unknown as B) : f(x.some) };
}
-/
/-- `optionOfBoxed(x, f)`: `none` for `null`, `some` of the boxed value converted by `f`. -/
def optionOfBoxed (f : α → β) : Option α → Option β
  | .none => none
  | .some v => some (f v)

/- source: runtime/ts/runtime.ts
export function optionGetD<A>(o: Option<A>, d: A): A {
  return o.tag === "none" ? d : o.val;
}
-/
/-- `optionGetD(o, d)`: `d` for `none`, the value for `some`. -/
def optionGetD : Option α → α → α
  | .none, d => d
  | .some v, _ => v

theorem optionGetD_correct (o : Option α) (d : α) : optionGetD o d = o.getD d := by
  cases o <;> rfl

/-- **Round trip, options.** A host `T | null` converted to the IR's option and back is
itself, when the element conversions are inverse. -/
theorem nullableOfOption_optionOfNullable (f : α → β) (g : β → α) (hgf : ∀ a, g (f a) = a)
    (x : Option α) : nullableOfOption g (optionOfNullable f x) = x := by
  cases x <;> simp [optionOfNullable, nullableOfOption, none, some, hgf]

/-- **Round trip, options**, the other way. -/
theorem optionOfNullable_nullableOfOption (f : α → β) (g : β → α) (hgf : ∀ a, g (f a) = a)
    (o : Option α) : optionOfNullable g (nullableOfOption f o) = o := by
  cases o <;> simp [optionOfNullable, nullableOfOption, none, some, hgf]

/-- **Round trip, boxed options.** -/
theorem boxedOfOption_optionOfBoxed (f : α → β) (g : β → α) (hgf : ∀ a, g (f a) = a)
    (x : Option α) : boxedOfOption g (optionOfBoxed f x) = x := by
  cases x <;> simp [optionOfBoxed, boxedOfOption, none, some, hgf]

/-- **Round trip, boxed options**, the other way. -/
theorem optionOfBoxed_boxedOfOption (f : α → β) (g : β → α) (hgf : ∀ a, g (f a) = a)
    (o : Option α) : optionOfBoxed g (boxedOfOption f o) = o := by
  cases o <;> simp [optionOfBoxed, boxedOfOption, none, some, hgf]

end Correctness.Runtime.TSCons
