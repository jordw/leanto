/-!
# `runtime/ts/runtime.ts`: the list, array, option and stack helpers equal Lean's (M4, beyond arithmetic)

A JavaScript array (`readonly A[]`) is modelled by a Lean `List A`: its elements in index
order. Lean's `Array` is the same sequence (`Array.toList`), so the statements are about
`List`, which core proves most about. Indices are `bigint` in the runtime and `Nat` in Lean;
the runtime's `Number(i)` is `i.toNat` for an index the printer only builds from a Lean `Nat`.

Each runtime function is transcribed line by line over the host model below and quoted
verbatim in a source block (checked by `tests/correctness/run.sh`). A `for` loop is
transcribed as an index fold: `forRange lo n` is the indices `lo, …, lo + n - 1`
(`List.range'`), which is what `for (let i = lo; i < lo + n; i++)` visits. The proof that an
index fold over `xs[i]!` is the same fold over `xs.drop lo |>.take n` is `map_getElem_range'`.

The host clauses are the `-- model:` definitions (ECMAScript, ECMA-262 Array and Math):
`Array.from({length}, f)`, `Array.prototype.map` (the index is the position), `slice()`,
`splice(i, 1)`, `push`, and `Math.min`. Nothing else is trusted here.

Not in this file: `mergeSort` (see `TSListSort` if present), HashMap (refused by design:
`PMap`), strings (`TSString.lean`), TreeMap (`TSTreeMap.lean`).

Ownership: `pushOwned`, `appendOwned`, `setOwned`, `stackPush`, `stackPop` mutate their
argument. Their *value* is the functional one proved here; that no other reference observes
the mutation is the ownership pass's claim (Leanto/InPlace.lean, Leanto/Own.lean), not proved
here, and stated as the hypothesis `Unshared` in the stack lemmas' docstrings.
-/

namespace Correctness.Runtime.TSList

/-! ## Host model (ECMA-262) -/

/-- -- model: `for (let i = lo; i < lo + n; i++)`: the indices `lo, …, lo + n - 1`, in order
(ECMA-262, the `for` statement with `i++`). -/
def forRange (lo n : Nat) : List Nat := List.range' lo n

/-- -- model: `Array.from({ length: n }, f)`: `f 0, …, f (n - 1)`, in order (ECMA-262,
`Array.from` on an array-like with a `length`). -/
def jsFrom (n : Nat) (f : Nat → α) : List α := (List.range n).map f

/-- -- model: `Array.prototype.map` calls its callback with each element and its index,
in index order, and returns the results in that order (ECMA-262, `Array.prototype.map`). -/
def jsMapIdx [Inhabited A] (xs : List A) (f : Nat → A → B) : List B :=
  (List.range xs.length).map fun i => f i (xs[i]!)

/-- -- model: `xs.slice()` with no bounds: a copy of the elements (ECMA-262,
`Array.prototype.slice`). Its value is `xs`. -/
def jsSlice (xs : List A) : List A := xs

/-- -- model: `xs.splice(i, 1)` on a copy: removes the element at `i` and keeps the rest in
order (ECMA-262, `Array.prototype.splice` with `deleteCount` 1). -/
def jsSpliceOne (xs : List A) (i : Nat) : List A := xs.take i ++ xs.drop (i + 1)

/-- -- model: `Math.min` on two lengths (ECMA-262, `Math.min` on numbers). -/
def jsMin (a b : Nat) : Nat := if a < b then a else b

/-- The value of the `for` loop that pushes `f i` for each `i < n`: `[f 0, …, f (n - 1)]`. -/
def loopPush (n : Nat) (f : Nat → β) : List β := (List.range n).map f

/-! ## Index folds -/

/-- Element reads of `xs` at `lo, …, lo + n - 1` are the slice `xs.drop lo |>.take n`,
when they are in range. -/
theorem map_getElem_range' [Inhabited A] (xs : List A) :
    ∀ (lo n : Nat), lo + n ≤ xs.length →
      (List.range' lo n).map (fun i => xs[i]!) = (xs.drop lo).take n := by
  intro lo n
  induction n generalizing lo with
  | zero => intro _; simp
  | succ n ih =>
    intro h
    have hlt : lo < xs.length := by omega
    have hd : xs.drop lo = xs[lo]! :: xs.drop (lo + 1) := by
      rw [List.drop_eq_getElem_cons (by omega)]
      simp [getElem!_pos, hlt]
    rw [List.range'_succ, List.map_cons, hd, List.take_succ_cons]
    simp only [getElem!_pos, hlt]
    congr 1
    have := ih (lo + 1) (by omega)
    rw [show lo + 1 = lo + 1 from rfl] at this
    simpa [Nat.add_assoc, Nat.add_comm 1 n] using this

/-! ## Reads -/

/- source: runtime/ts/runtime.ts
export function arrayGetD<A>(xs: readonly A[], i: bigint, d: A): A {
  return i < BigInt(xs.length) ? xs[Number(i)]! : d;
}
-/
/-- `arrayGetD`: the element, or `d` out of range. -/
def arrayGetD [Inhabited A] (xs : List A) (i : Nat) (d : A) : A :=
  if (i : Int) < (xs.length : Int) then xs[i]! else d

theorem arrayGetD_correct [Inhabited A] (xs : List A) (i : Nat) (d : A) :
    arrayGetD xs i d = xs.getD i d := by
  unfold arrayGetD
  by_cases h : i < xs.length
  · have h' : (i : Int) < (xs.length : Int) := by omega
    rw [if_pos h', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, getElem!_pos xs i h]
    rfl
  · have h' : ¬ (i : Int) < (xs.length : Int) := by omega
    rw [if_neg h', List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl

/- source: runtime/ts/runtime.ts
export function getBang<A>(inst: { readonly default: A }, xs: readonly A[], i: bigint): A {
  return i < BigInt(xs.length) ? xs[Number(i)]! : inst.default;
}
-/
/-- `getBang`: `xs[i]!`, with the type's `default` out of range. -/
def getBang [Inhabited A] (dflt : A) (xs : List A) (i : Nat) : A :=
  if (i : Int) < (xs.length : Int) then xs[i]! else dflt

theorem getBang_correct [Inhabited A] (dflt : A) (xs : List A) (i : Nat) :
    getBang dflt xs i = xs.getD i dflt := by
  unfold getBang
  by_cases h : i < xs.length
  · have h' : (i : Int) < (xs.length : Int) := by omega
    rw [if_pos h', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, getElem!_pos xs i h]
    rfl
  · have h' : ¬ (i : Int) < (xs.length : Int) := by omega
    rw [if_neg h', List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl

/- source: runtime/ts/runtime.ts
export function headD<A>(xs: readonly A[], d: A): A {
  return xs.length > 0 ? xs[0]! : d;
}
-/
/-- `headD`: the first element, or `d` for the empty list. -/
def headD [Inhabited A] (xs : List A) (d : A) : A :=
  if xs.length > 0 then xs[0]! else d

theorem headD_correct [Inhabited A] (xs : List A) (d : A) : headD xs d = xs.headD d := by
  unfold headD
  cases xs with
  | nil => simp
  | cons x rest => simp [getElem!_pos]

/- source: runtime/ts/runtime.ts
export function listHeadBoxed<A>(xs: readonly A[]): Some<A> | null {
  return xs.length === 0 ? null : { some: xs[0] as A };
}
-/
/-- `List.head?` (the boxed `Option`, `null` for none, is the Lean value itself: H-box). -/
def listHeadBoxed [Inhabited A] (xs : List A) : Option A :=
  if xs.length = 0 then none else some (xs[0]!)

theorem listHeadBoxed_correct [Inhabited A] (xs : List A) : listHeadBoxed xs = xs.head? := by
  unfold listHeadBoxed
  cases xs with
  | nil => simp
  | cons x rest => simp [getElem!_pos]

/- source: runtime/ts/runtime.ts
export function listLastBoxed<A>(xs: readonly A[]): Some<A> | null {
  return xs.length === 0 ? null : { some: xs[xs.length - 1] as A };
}
-/
/-- `List.getLast?`. -/
def listLastBoxed [Inhabited A] (xs : List A) : Option A :=
  if xs.length = 0 then none else some (xs[xs.length - 1]!)

theorem listLastBoxed_correct [Inhabited A] (xs : List A) : listLastBoxed xs = xs.getLast? := by
  unfold listLastBoxed
  cases h : xs with
  | nil => simp
  | cons x rest =>
    subst h
    rw [List.getLast?_eq_getElem?]
    simp [getElem!_pos]

/- source: runtime/ts/runtime.ts
export function listFindBoxed<A>(p: (a: A) => boolean, xs: readonly A[]): Some<A> | null {
  for (const x of xs) if (p(x)) return { some: x };
  return null;
}
-/
/-- `for … of` with an early return: the first element satisfying `p`. -/
def loopFind (p : A → Bool) : List A → Option A
  | [] => none
  | x :: xs => if p x then some x else loopFind p xs

/-- `listFindBoxed`. -/
def listFindBoxed (p : A → Bool) (xs : List A) : Option A := loopFind p xs

theorem listFindBoxed_correct (p : A → Bool) (xs : List A) :
    listFindBoxed p xs = xs.find? p := by
  unfold listFindBoxed
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [loopFind, List.find?_cons]
    cases p x <;> simp [ih]

/-! ## Options -/

/- source: runtime/ts/runtime.ts
export function optionMap<A, B>(f: (a: A) => B, o: A | null): B | null {
  return o === null ? null : f(o);
}
-/
/-- `Option.map`, for `A` and `B` that are not nullable (`none` is `null`). -/
def optionMap (f : A → B) (o : Option A) : Option B :=
  match o with
  | none => none
  | some a => some (f a)

theorem optionMap_correct (f : A → B) (o : Option A) : optionMap f o = o.map f := by
  cases o <;> rfl

/- source: runtime/ts/runtime.ts
export function optionGetDBoxed<A>(o: Some<A> | null, d: A): A {
  return o === null ? d : o.some;
}
-/
/-- `o.getD d` for a boxed `Option` (`{ some: x }` is `some x`: H-box). -/
def optionGetDBoxed (o : Option A) (d : A) : A :=
  match o with
  | none => d
  | some a => a

theorem optionGetDBoxed_correct (o : Option A) (d : A) : optionGetDBoxed o d = o.getD d := by
  cases o <;> rfl

/- source: runtime/ts/runtime.ts
export function optionMapBoxedIn<A, B>(f: (a: A) => B, o: Some<A> | null): B | null {
  return o === null ? null : f(o.some);
}
-/
/-- `Option.map` from a boxed `Option`. -/
def optionMapBoxedIn (f : A → B) (o : Option A) : Option B :=
  match o with
  | none => none
  | some a => some (f a)

theorem optionMapBoxedIn_correct (f : A → B) (o : Option A) :
    optionMapBoxedIn f o = o.map f := by
  cases o <;> rfl

/- source: runtime/ts/runtime.ts
export function optionMapBoxedOut<A, B>(f: (a: A) => B, o: A | null): Some<B> | null {
  return o === null ? null : { some: f(o) };
}
-/
/-- `Option.map` to a boxed `Option`: `some (f a)` is the box of `f a`. -/
def optionMapBoxedOut (f : A → B) (o : Option A) : Option B :=
  match o with
  | none => none
  | some a => some (f a)

theorem optionMapBoxedOut_correct (f : A → B) (o : Option A) :
    optionMapBoxedOut f o = o.map f := by
  cases o <;> rfl

/- source: runtime/ts/runtime.ts
export function optionMapBoxedBoth<A, B>(f: (a: A) => B, o: Some<A> | null): Some<B> | null {
  return o === null ? null : { some: f(o.some) };
}
-/
/-- `Option.map` from a boxed `Option` to a boxed `Option`. -/
def optionMapBoxedBoth (f : A → B) (o : Option A) : Option B :=
  match o with
  | none => none
  | some a => some (f a)

theorem optionMapBoxedBoth_correct (f : A → B) (o : Option A) :
    optionMapBoxedBoth f o = o.map f := by
  cases o <;> rfl

/-! ## Arithmetic on indices (`max`, `min`) -/

/- source: runtime/ts/runtime.ts
export function max(a: bigint, b: bigint): bigint {
  return a < b ? b : a;
}
-/
/-- `max` on `bigint`s: the `Nat`/`Int` maximum (equal values agree). -/
def max' (a b : Int) : Int := if a < b then b else a

theorem max'_correct (a b : Int) : max' a b = max a b := by
  unfold max'
  simp only [Int.max_def]
  split <;> split <;> omega

/- source: runtime/ts/runtime.ts
export function min(a: bigint, b: bigint): bigint {
  return a < b ? a : b;
}
-/
/-- `min` on `bigint`s. -/
def min' (a b : Int) : Int := if a < b then a else b

theorem min'_correct (a b : Int) : min' a b = min a b := by
  unfold min'
  simp only [Int.min_def]
  split <;> split <;> omega

/-! ## Writes, copies and in-place updates -/

/- source: runtime/ts/runtime.ts
export function arraySet<A>(xs: readonly A[], i: bigint, v: A): readonly A[] {
  if (i >= BigInt(xs.length)) return xs;
  const out = xs.slice();
  out[Number(i)] = v;
  return out;
}
-/
/-- `Array.set!`: out of range leaves the array unchanged. -/
def arraySet (xs : List A) (i : Nat) (v : A) : List A :=
  if (xs.length : Int) ≤ (i : Int) then xs
  else
    let out := jsSlice xs
    out.set i v

theorem arraySet_correct (xs : List A) (i : Nat) (v : A) : arraySet xs i v = xs.set i v := by
  unfold arraySet
  by_cases h : i < xs.length
  · rw [if_neg (by omega)]
    rfl
  · rw [if_pos (by omega), List.set_eq_of_length_le (by omega)]

/- source: runtime/ts/runtime.ts
export function pushOwned<A>(xs: readonly A[], x: A): readonly A[] {
  (xs as A[]).push(x);
  return xs;
}
-/
/-- `Array.push`, in place: the value is `xs ++ [x]`. (`Unshared`, see the module doc.) -/
def pushOwned (xs : List A) (x : A) : List A := xs ++ [x]

theorem pushOwned_correct (xs : List A) (x : A) : pushOwned xs x = xs ++ [x] := rfl

/- source: runtime/ts/runtime.ts
export function appendOwned<A>(xs: readonly A[], ys: readonly A[]): readonly A[] {
  // `ys` may be `xs` itself (`a ++ a`): stop at its length on entry
  const n = ys.length;
  for (let i = 0; i < n; i++) (xs as A[]).push(ys[i] as A);
  return xs;
}
-/
/-- `Array.append`, in place: the pushes of `ys[0…n)` where `n` is `ys`'s length on entry. -/
def appendOwned [Inhabited A] (xs ys : List A) : List A :=
  xs ++ loopPush ys.length (fun i => ys[i]!)

theorem appendOwned_correct [Inhabited A] (xs ys : List A) : appendOwned xs ys = xs ++ ys := by
  unfold appendOwned loopPush
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [getElem!_pos, h2]

/- source: runtime/ts/runtime.ts
export function setOwned<A>(xs: readonly A[], i: bigint, v: A): readonly A[] {
  if (i < BigInt(xs.length)) (xs as A[])[Number(i)] = v;
  return xs;
}
-/
/-- `Array.set!`, in place: the value is `xs.set i v`. -/
def setOwned (xs : List A) (i : Nat) (v : A) : List A :=
  if (i : Int) < (xs.length : Int) then xs.set i v else xs

theorem setOwned_correct (xs : List A) (i : Nat) (v : A) : setOwned xs i v = xs.set i v := by
  unfold setOwned
  by_cases h : i < xs.length
  · rw [if_pos (by omega)]
  · rw [if_neg (by omega), List.set_eq_of_length_le (by omega)]

/- source: runtime/ts/runtime.ts
export function arrayModify<A>(xs: readonly A[], i: bigint, f: (a: A) => A): readonly A[] {
  if (i >= BigInt(xs.length)) return xs;
  const out = xs.slice();
  out[Number(i)] = f(xs[Number(i)]!);
  return out;
}
-/
/-- `Array.modify`: out of range leaves the array unchanged. -/
def arrayModify [Inhabited A] (xs : List A) (i : Nat) (f : A → A) : List A :=
  if (xs.length : Int) ≤ (i : Int) then xs
  else
    let out := jsSlice xs
    out.set i (f (xs[i]!))

theorem arrayModify_correct [Inhabited A] (xs : List A) (i : Nat) (f : A → A) :
    arrayModify xs i f = xs.modify i f := by
  unfold arrayModify
  by_cases h : i < xs.length
  · rw [if_neg (by omega), List.modify_eq_set]
    simp [h, jsSlice]
  · rw [if_pos (by omega), List.modify_eq_self (by omega)]

/-! ## Index-range loops: `arrayFoldl`, `arrayAny`, `arrayAll`, `arrayFilter`

The runtime visits `i = start, …` while `i < min stop len` (`end` in the source). Lean's
`Array.foldl f init xs start stop` (and `any`, `all`, `filter`) is taken over the slice
`(xs.drop start).take (stop - start)`, as the evaluator reads it. Two facts connect them:
the slice has the same elements either way (`slice_clamp`), and the reads at the visited
indices are that slice (`visit`). -/

/-- Visited count: `end - start`, `Nat` subtraction, so `0` when the range is empty. -/
theorem slice_clamp (xs : List A) (start stop : Nat) :
    (xs.drop start).take (stop - start) = (xs.drop start).take (jsMin stop xs.length - start) := by
  unfold jsMin
  split
  · rfl
  · rename_i hle
    by_cases hs : xs.length ≤ stop
    · have h1 : (xs.drop start).length ≤ stop - start := by simp only [List.length_drop]; omega
      have h2 : (xs.drop start).length ≤ xs.length - start := by simp only [List.length_drop]; omega
      rw [List.take_of_length_le h1, List.take_of_length_le h2]
    · omega

theorem visit [Inhabited A] (xs : List A) (lo n : Nat) (h : n = 0 ∨ lo + n ≤ xs.length) :
    (forRange lo n).map (fun i => xs[i]!) = (xs.drop lo).take n := by
  rcases h with rfl | h
  · simp [forRange]
  · exact map_getElem_range' xs lo n h

/-- The visited count is in range, or zero (the loop's `end - start` clamp). -/
theorem visit_bound (xs : List A) (start stop : Nat) :
    jsMin stop xs.length - start = 0 ∨ start + (jsMin stop xs.length - start) ≤ xs.length := by
  unfold jsMin
  split <;> omega

/- source: runtime/ts/runtime.ts
export function arrayFoldl<A, B>(f: (b: B, a: A) => B, init: B, xs: readonly A[], start: bigint, stop: bigint): B {
  const end = Math.min(Number(stop), xs.length);
  let acc = init;
  for (let i = Number(start); i < end; i++) acc = f(acc, xs[i]!);
  return acc;
}
-/
/-- `Array.foldl f init xs start stop`. -/
def arrayFoldl [Inhabited A] (f : B → A → B) (init : B) (xs : List A) (start stop : Nat) : B :=
  (forRange start (jsMin stop xs.length - start)).foldl (fun acc i => f acc (xs[i]!)) init

theorem arrayFoldl_correct [Inhabited A] (f : B → A → B) (init : B) (xs : List A)
    (start stop : Nat) :
    arrayFoldl f init xs start stop = ((xs.drop start).take (stop - start)).foldl f init := by
  unfold arrayFoldl
  rw [slice_clamp, ← visit xs start _ (visit_bound xs start stop), ← List.foldl_map]

/- source: runtime/ts/runtime.ts
export function arrayAny<A>(xs: readonly A[], p: (a: A) => boolean, start: bigint, stop: bigint): boolean {
  const end = Math.min(Number(stop), xs.length);
  for (let i = Number(start); i < end; i++) if (p(xs[i]!)) return true;
  return false;
}
-/
/-- `Array.any` over `[start, stop)`: the loop returns at the first hit (`List.any`). -/
def arrayAny [Inhabited A] (xs : List A) (p : A → Bool) (start stop : Nat) : Bool :=
  (forRange start (jsMin stop xs.length - start)).any (fun i => p (xs[i]!))

theorem arrayAny_correct [Inhabited A] (xs : List A) (p : A → Bool) (start stop : Nat) :
    arrayAny xs p start stop = ((xs.drop start).take (stop - start)).any p := by
  unfold arrayAny
  have e : ∀ l : List Nat, l.any (fun i => p (xs[i]!)) = (l.map (fun i => xs[i]!)).any p := by
    intro l; rw [List.any_map]; rfl
  rw [e, slice_clamp, ← visit xs start _ (visit_bound xs start stop)]

/- source: runtime/ts/runtime.ts
export function arrayAll<A>(xs: readonly A[], p: (a: A) => boolean, start: bigint, stop: bigint): boolean {
  return !arrayAny(xs, (a) => !p(a), start, stop);
}
-/
/-- `Array.all`, as the negation of `any` of the negation. -/
def arrayAll [Inhabited A] (xs : List A) (p : A → Bool) (start stop : Nat) : Bool :=
  !arrayAny xs (fun a => !p a) start stop

theorem arrayAll_correct [Inhabited A] (xs : List A) (p : A → Bool) (start stop : Nat) :
    arrayAll xs p start stop = ((xs.drop start).take (stop - start)).all p := by
  unfold arrayAll
  rw [arrayAny_correct, List.all_eq_not_any_not]

/- source: runtime/ts/runtime.ts
export function arrayFilter<A>(p: (a: A) => boolean, xs: readonly A[], start: bigint, stop: bigint): readonly A[] {
  const end = Math.min(Number(stop), xs.length);
  const out: A[] = [];
  for (let i = Number(start); i < end; i++) if (p(xs[i]!)) out.push(xs[i]!);
  return out;
}
-/
/-- `Array.filter` over `[start, stop)`: the elements that satisfy `p`, in order. -/
def arrayFilter [Inhabited A] (p : A → Bool) (xs : List A) (start stop : Nat) : List A :=
  ((forRange start (jsMin stop xs.length - start)).filter (fun i => p (xs[i]!))).map (fun i => xs[i]!)

theorem arrayFilter_correct [Inhabited A] (p : A → Bool) (xs : List A) (start stop : Nat) :
    arrayFilter p xs start stop = ((xs.drop start).take (stop - start)).filter p := by
  unfold arrayFilter
  rw [slice_clamp, ← visit xs start _ (visit_bound xs start stop), List.filter_map]
  rfl


/-! ## Removal, generation, zipping, folds from the right, filtering -/

/- source: runtime/ts/runtime.ts
export function eraseIdx<A>(xs: readonly A[], i: bigint): readonly A[] {
  if (i >= BigInt(xs.length)) return xs;
  const out = xs.slice();
  out.splice(Number(i), 1);
  return out;
}
-/
/-- `List.eraseIdx`: out of range leaves the list unchanged. -/
def eraseIdx (xs : List A) (i : Nat) : List A :=
  if (xs.length : Int) ≤ (i : Int) then xs
  else
    let out := jsSlice xs
    jsSpliceOne out i

theorem eraseIdx_correct (xs : List A) (i : Nat) : eraseIdx xs i = xs.eraseIdx i := by
  unfold eraseIdx jsSpliceOne jsSlice
  by_cases h : i < xs.length
  · rw [if_neg (by omega), List.eraseIdx_eq_take_drop_succ]
  · rw [if_pos (by omega), List.eraseIdx_of_length_le (by omega)]

/- source: runtime/ts/runtime.ts
export function eraseIdxBang<A>(xs: readonly A[], i: bigint): readonly A[] {
  return i < BigInt(xs.length) ? eraseIdx(xs, i) : [];
}
-/
/-- `Array.eraseIdx!`: out of range, the empty array (Lean's `default`, see the source). -/
def eraseIdxBang (xs : List A) (i : Nat) : List A :=
  if (i : Int) < (xs.length : Int) then eraseIdx xs i else []

theorem eraseIdxBang_correct (xs : List A) (i : Nat) :
    eraseIdxBang xs i = if i < xs.length then xs.eraseIdx i else [] := by
  unfold eraseIdxBang
  by_cases h : i < xs.length
  · rw [if_pos (by omega), if_pos h, eraseIdx_correct]
  · rw [if_neg (by omega), if_neg h]

/- source: runtime/ts/runtime.ts
export function range(n: bigint): readonly bigint[] {
  return Array.from({ length: Number(n) }, (_, i) => BigInt(i));
}
-/
/-- `List.range n` as `bigint`s. -/
def range (n : Nat) : List Int := jsFrom n (fun i => (i : Int))

theorem range_correct (n : Nat) : range n = (List.range n).map (fun (i : Nat) => (i : Int)) := rfl

/- source: runtime/ts/runtime.ts
export function replicate<A>(n: bigint, a: A): readonly A[] {
  return Array.from({ length: Number(n) }, () => a);
}
-/
/-- `List.replicate n a`. -/
def replicate (n : Nat) (a : A) : List A := jsFrom n (fun _ => a)

theorem replicate_correct (n : Nat) (a : A) : replicate n a = List.replicate n a := by
  unfold replicate jsFrom
  apply List.ext_getElem <;> simp

/- source: runtime/ts/runtime.ts
export function zip<A, B>(xs: readonly A[], ys: readonly B[]): readonly (readonly [A, B])[] {
  const n = Math.min(xs.length, ys.length);
  const out: (readonly [A, B])[] = [];
  for (let i = 0; i < n; i++) out.push([xs[i]!, ys[i]!] as const);
  return out;
}
-/
/-- `List.zip`: pairs up to the shorter length. -/
def zip [Inhabited A] [Inhabited B] (xs : List A) (ys : List B) : List (A × B) :=
  loopPush (jsMin xs.length ys.length) (fun i => (xs[i]!, ys[i]!))

theorem zip_correct [Inhabited A] [Inhabited B] (xs : List A) (ys : List B) :
    zip xs ys = List.zip xs ys := by
  unfold zip loopPush
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range, List.length_zip, jsMin]; split <;> omega
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_zip]
    have hi : i < xs.length ∧ i < ys.length := by simp [jsMin] at h1; split at h1 <;> omega
    rw [getElem!_pos xs i hi.1, getElem!_pos ys i hi.2]

/- source: runtime/ts/runtime.ts
export function zipWith<A, B, C>(f: (a: A, b: B) => C, xs: readonly A[], ys: readonly B[]): readonly C[] {
  const n = Math.min(xs.length, ys.length);
  const out: C[] = [];
  for (let i = 0; i < n; i++) out.push(f(xs[i]!, ys[i]!));
  return out;
}
-/
/-- `List.zipWith f xs ys`: up to the shorter length. -/
def zipWith [Inhabited A] [Inhabited B] (f : A → B → C) (xs : List A) (ys : List B) : List C :=
  loopPush (jsMin xs.length ys.length) (fun i => f (xs[i]!) (ys[i]!))

theorem zipWith_correct [Inhabited A] [Inhabited B] (f : A → B → C) (xs : List A) (ys : List B) :
    zipWith f xs ys = List.zipWith f xs ys := by
  unfold zipWith loopPush
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range, List.length_zipWith, jsMin]; split <;> omega
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_zipWith]
    have hi : i < xs.length ∧ i < ys.length := by simp [jsMin] at h1; split at h1 <;> omega
    rw [getElem!_pos xs i hi.1, getElem!_pos ys i hi.2]

/- source: runtime/ts/runtime.ts
export function foldr<A, B>(f: (a: A, b: B) => B, init: B, xs: readonly A[]): B {
  let acc = init;
  for (let i = xs.length - 1; i >= 0; i--) acc = f(xs[i]!, acc);
  return acc;
}
-/
/-- `List.foldr f init xs`, the loop from the last index down. -/
def foldr [Inhabited A] (f : A → B → B) (init : B) (xs : List A) : B :=
  ((List.range xs.length).reverse).foldl (fun acc i => f (xs[i]!) acc) init

theorem foldr_correct [Inhabited A] (f : A → B → B) (init : B) (xs : List A) :
    foldr f init xs = List.foldr f init xs := by
  unfold foldr
  have hv : (List.range xs.length).map (fun i => xs[i]!) = xs := by
    have := visit xs 0 xs.length (Or.inr (by omega))
    simpa [forRange, List.range_eq_range'] using this
  have h2 : ((List.range xs.length).reverse).foldl (fun acc i => f (xs[i]!) acc) init
      = ((List.range xs.length).reverse.map (fun i => xs[i]!)).foldl (fun acc x => f x acc) init := by
    rw [List.foldl_map]
  rw [h2, List.map_reverse, hv, List.foldr_eq_foldl_reverse]

/- source: runtime/ts/runtime.ts
export function mapIdx<A, B>(f: (i: bigint, a: A) => B, xs: readonly A[]): readonly B[] {
  return xs.map((x, i) => f(BigInt(i), x));
}
-/
/-- `List.mapIdx` (the index as a `bigint`). -/
def mapIdx [Inhabited A] (f : Int → A → B) (xs : List A) : List B :=
  jsMapIdx xs (fun i a => f (i : Int) a)

theorem mapIdx_correct [Inhabited A] (f : Int → A → B) (xs : List A) :
    mapIdx f xs = List.mapIdx (fun i a => f (i : Int) a) xs := by
  unfold mapIdx jsMapIdx
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hi : i < xs.length := by simpa using h1
    simp only [List.getElem_map, List.getElem_range, List.getElem_mapIdx]
    rw [getElem!_pos xs i hi]

/- source: runtime/ts/runtime.ts
export function zipIdx<A>(xs: readonly A[], n: bigint): readonly (readonly [A, bigint])[] {
  return xs.map((x, i) => [x, BigInt(i) + n] as const);
}
-/
/-- `List.zipIdx xs n`: each element with its index plus `n`. -/
def zipIdx [Inhabited A] (xs : List A) (n : Int) : List (A × Int) :=
  jsMapIdx xs (fun i a => (a, (i : Int) + n))

theorem zipIdx_correct [Inhabited A] (xs : List A) (n : Nat) :
    zipIdx xs (n : Int) = (List.zipIdx xs n).map (fun p => (p.1, (p.2 : Int))) := by
  unfold zipIdx jsMapIdx
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hi : i < xs.length := by simpa using h1
    simp only [List.getElem_map, List.getElem_range, List.getElem_zipIdx]
    rw [getElem!_pos xs i hi]
    simp [Int.natCast_add, Int.add_comm]

/- source: runtime/ts/runtime.ts
export function partition<A>(p: (a: A) => boolean, xs: readonly A[]): readonly [readonly A[], readonly A[]] {
  const yes: A[] = [];
  const no: A[] = [];
  for (const x of xs) (p(x) ? yes : no).push(x);
  return [yes, no] as const;
}
-/
/-- The `for … of` loop of `partition`, pushing each element on one side. -/
def partitionLoop (p : A → Bool) : List A → List A × List A → List A × List A
  | [], acc => acc
  | x :: xs, (yes, no) => partitionLoop p xs (if p x then (yes ++ [x], no) else (yes, no ++ [x]))

theorem partitionLoop_eq (p : A → Bool) (xs : List A) :
    ∀ (yes no : List A), partitionLoop p xs (yes, no) = (yes ++ xs.filter p, no ++ xs.filter (fun x => !p x)) := by
  induction xs with
  | nil => intro yes no; simp [partitionLoop]
  | cons x rest ih =>
    intro yes no
    simp only [partitionLoop, List.filter_cons]
    cases hp : p x <;> simp [ih, hp, List.append_assoc]

/-- `List.partition p xs`: the pair (satisfying, the rest), order kept. -/
def partition (p : A → Bool) (xs : List A) : List A × List A := partitionLoop p xs ([], [])

theorem partition_correct (p : A → Bool) (xs : List A) : partition p xs = List.partition p xs := by
  unfold partition
  rw [partitionLoop_eq, List.partition_eq_filter_filter]
  rfl

/- source: runtime/ts/runtime.ts
export function filterMap<A, B>(f: (a: A) => B | null, xs: readonly A[]): readonly B[] {
  const out: B[] = [];
  for (const x of xs) {
    const y = f(x);
    if (y !== null) out.push(y);
  }
  return out;
}
-/
/-- The `for … of` loop of `filterMap`: `f` returns `null` (`none`) or a value to keep. -/
def filterMapLoop (f : A → Option B) : List A → List B → List B
  | [], out => out
  | x :: xs, out =>
    match f x with
    | none => filterMapLoop f xs out
    | some y => filterMapLoop f xs (out ++ [y])

theorem filterMapLoop_eq (f : A → Option B) (xs : List A) :
    ∀ (out : List B), filterMapLoop f xs out = out ++ xs.filterMap f := by
  induction xs with
  | nil => intro out; simp [filterMapLoop]
  | cons x rest ih =>
    intro out
    simp only [filterMapLoop, List.filterMap_cons]
    cases f x with
    | none => simp [ih]
    | some y => simp [ih, List.append_assoc]

/-- `filterMap`, for a `B` that is not nullable. -/
def filterMap (f : A → Option B) (xs : List A) : List B := filterMapLoop f xs []

theorem filterMap_correct (f : A → Option B) (xs : List A) :
    filterMap f xs = xs.filterMap f := by
  unfold filterMap
  rw [filterMapLoop_eq]
  simp

/- source: runtime/ts/runtime.ts
export function filterMapBoxed<A, B>(f: (a: A) => Some<B> | null, xs: readonly A[]): readonly B[] {
  const out: B[] = [];
  for (const x of xs) {
    const y = f(x);
    if (y !== null) out.push(y.some);
  }
  return out;
}
-/
/-- `filterMap` with a boxed result: the box is the Lean `Option` itself (H-box), so the same loop. -/
def filterMapBoxed (f : A → Option B) (xs : List A) : List B := filterMap f xs

theorem filterMapBoxed_correct (f : A → Option B) (xs : List A) :
    filterMapBoxed f xs = xs.filterMap f := filterMap_correct f xs

/-! ## Stacks

The Machine pass's stack (`stack_new`/`stack_push`/`stack_top`/`stack_pop`) is a Lean `List`
with the top at the head. The runtime's array keeps the top at the end, so its Lean value
is the reverse: `toLean s = s.reverse`. The mutating `push`/`pop` change the argument, so the
value statements hold under `Unshared` (the argument is not used again, which the Machine
pass guarantees: stated, not proved here). -/

/- source: runtime/ts/runtime.ts
export function stackNew<T>(): readonly T[] { return []; }
export function stackPush<T>(s: readonly T[], x: T): readonly T[] { (s as T[]).push(x); return s; }
export function stackTop<T>(s: readonly T[]): T { return s[s.length - 1] as T; }
export function stackPop<T>(s: readonly T[]): readonly T[] { (s as T[]).pop(); return s; }
-/
/-- `stackNew`: the empty stack. -/
def stackNew : List A := []

/-- `stackPush`: `Array.push`, the new element last. -/
def stackPush (s : List A) (x : A) : List A := s ++ [x]

/-- `stackTop`: the last element of the array (the top). -/
def stackTop [Inhabited A] (s : List A) : A := s[s.length - 1]!

/-- `stackPop`: `Array.pop`, which removes the last element. -/
def stackPop (s : List A) : List A := s.dropLast

theorem stackPush_reverse (s : List A) (x : A) :
    (stackPush s x).reverse = x :: s.reverse := by
  simp [stackPush]

theorem stackTop_reverse [Inhabited A] (s : List A) (h : s ≠ []) :
    stackTop s = s.reverse.head (by simpa using h) := by
  unfold stackTop
  rcases List.eq_nil_or_concat s with rfl | ⟨t, y, rfl⟩
  · exact absurd rfl h
  · simp [getElem!_pos]

theorem stackPop_reverse (s : List A) :
    (stackPop s).reverse = s.reverse.tail := by
  unfold stackPop
  rcases List.eq_nil_or_concat s with rfl | ⟨t, y, rfl⟩
  · rfl
  · simp

end Correctness.Runtime.TSList
