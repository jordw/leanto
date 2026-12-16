import Correctness.Target.TS.Host

/-!
# The list cursors' runtime functions (`listDone`, `listAt`, `listDrop`)

A loop over a list that the IR's cursor pass (Leanto/IR/ListCursors.lean) rewrote reads the
list through a cursor: `list_done xs i`, `list_at xs i`, `list_drop xs i`, with `i` a `Nat`
(`index_zero`, `index_add`). TypeScript writes them as `rt.listDone(xs, i)`, `rt.listAt(xs, i)`,
`rt.listDrop(xs, i)` with `i` a `bigint`. Each is transcribed here over the host's values
(`TVal`), its array branch included, and its behaviour on a chain of cons cells (`chainOf`) is
the IR's on the list (`listDoneT_chain`, `listAtT_chain`, `listDropT_chain`).

The shared loop `for (let k = i; k > 0n && c.tag === "cons"; k--) c = c.tail;` is
`dropCells`: a cell of a chain steps to its tail; a value whose tag is not `"cons"` stops it; a
cell with other properties is not modelled (a fault), nor is reading `tag` of `undefined` or
`null` (a `TypeError`).
-/

namespace Correctness.Target.TS

/- source: runtime/ts/runtime.ts
export function listDropn<A>(n: bigint, xs: Seq<A>): Seq<A> {
  if (Array.isArray(xs)) return xs.slice(Number(n < BigInt(xs.length) ? n : BigInt(xs.length)));
  let c = xs as List<A>;
  for (let k = n; k > 0n && c.tag === "cons"; k--) c = c.tail;
  return c;
}
-/

/- source: runtime/ts/runtime.ts
export function listDone<A>(xs: Seq<A>, i: bigint): boolean {
  if (Array.isArray(xs)) return BigInt(xs.length) <= i;
  let c = xs as List<A>;
  for (let k = i; k > 0n && c.tag === "cons"; k--) c = c.tail;
  return c.tag === "nil";
}
-/

/- source: runtime/ts/runtime.ts
export function listAt<A>(xs: Seq<A>, i: bigint): A {
  if (Array.isArray(xs)) {
    if (i < BigInt(xs.length)) return xs[Number(i)] as A;
    throw new RangeError("leanto: list_at past the end");
  }
  let c = xs as List<A>;
  for (let k = i; k > 0n && c.tag === "cons"; k--) c = c.tail;
  if (c.tag === "cons") return c.head;
  throw new RangeError("leanto: list_at past the end");
}
-/

/- source: runtime/ts/runtime.ts
export function listDrop<A>(xs: Seq<A>, i: bigint): List<A> {
  if (Array.isArray(xs)) return listOfArray(xs.slice(Number(i < BigInt(xs.length) ? i : BigInt(xs.length))));
  return listDropn(i, xs as List<A>);
}
-/

/-- The loop `for (let k = i; k > 0n && c.tag === "cons"; k--) c = c.tail;`, `k` steps from
`c` (a `bigint` `i ≤ 0` takes none: `i.toNat`). -/
def dropCells : Nat → TVal → Option TVal
  | 0, c => some c
  | k + 1, .obj (some "cons") [("head", _), ("tail", t)] => dropCells k t
  | _ + 1, .obj (some "cons") _ => none
  | _ + 1, .undef => none
  | _ + 1, .null => none
  | _ + 1, c => some c

/-- `listDropn(n, xs)`. On an array, `slice` at `min(n, length)` (below 2^32, so `Number` is
exact; a negative `n` slices from the end, which is not modelled). -/
def listDropnT : TVal → TVal → Option TVal
  | .big n, .arr xs => if 0 ≤ n then some (.arr (xs.drop n.toNat)) else none
  | .big n, c => dropCells n.toNat c
  | _, _ => none

/-- `listDone(xs, i)`. -/
def listDoneT : TVal → TVal → Option TVal
  | .arr xs, .big i => some (.bool (decide ((xs.length : Int) ≤ i)))
  | c, .big i => do
    match ← dropCells i.toNat c with
    | .obj (some t) _ => some (.bool (t == "nil"))
    | _ => none
  | _, _ => none

/-- `listAt(xs, i)`; a `throw` is no value. On an array, `xs[Number(i)]` below the length
(exact: the length is below 2^32), `undefined` at a negative `i`. -/
def listAtT : TVal → TVal → Option TVal
  | .arr xs, .big i =>
    if i < xs.length then some (if 0 ≤ i then xs[i.toNat]?.getD .undef else .undef) else none
  | c, .big i => do
    match ← dropCells i.toNat c with
    | .obj (some "cons") [("head", h), ("tail", _)] => some h
    | _ => none
  | _, _ => none

/-- `listDrop(xs, i)`; `listOfArray` builds a chain (`chainOf`). -/
def listDropT : TVal → TVal → Option TVal
  | .arr xs, .big i => if 0 ≤ i then some (chainOf (xs.drop i.toNat)) else none
  | c, .big i => listDropnT (.big i) c
  | _, _ => none

theorem dropCells_chainOf : ∀ (k : Nat) (xs : List TVal), dropCells k (chainOf xs) = some (chainOf (xs.drop k))
  | 0, xs => rfl
  | k + 1, [] => rfl
  | k + 1, x :: xs => by simp only [chainOf, dropCells, List.drop_succ_cons]; exact dropCells_chainOf k xs

theorem chainOf_obj (xs : List TVal) : ∃ tag fs, chainOf xs = .obj tag fs := by
  cases xs <;> exact ⟨_, _, rfl⟩

theorem listDoneT_obj (tag : Option String) (fs : List (String × TVal)) (i : Int) :
    listDoneT (.obj tag fs) (.big i) = (dropCells i.toNat (.obj tag fs)).bind fun c =>
      match c with
      | .obj (some t) _ => some (.bool (t == "nil"))
      | _ => none := rfl

theorem listAtT_obj (tag : Option String) (fs : List (String × TVal)) (i : Int) :
    listAtT (.obj tag fs) (.big i) = (dropCells i.toNat (.obj tag fs)).bind fun c =>
      match c with
      | .obj (some "cons") [("head", h), ("tail", _)] => some h
      | _ => none := rfl

theorem listDropT_obj (tag : Option String) (fs : List (String × TVal)) (i : Int) :
    listDropT (.obj tag fs) (.big i) = dropCells i.toNat (.obj tag fs) := rfl

theorem listDoneT_chain (xs : List TVal) (n : Nat) :
    listDoneT (chainOf xs) (.big n) = some (.bool (decide (xs.length ≤ n))) := by
  obtain ⟨tag, fs, h⟩ := chainOf_obj xs
  rw [h, listDoneT_obj, ← h, Int.toNat_natCast, dropCells_chainOf]
  cases hxs : xs.drop n with
  | nil =>
    have : xs.length ≤ n := List.drop_eq_nil_iff.mp hxs
    simp [chainOf, this]
  | cons y ys =>
    have : ¬ xs.length ≤ n := fun h => by simp [List.drop_eq_nil_of_le h] at hxs
    simp [chainOf, this]

theorem listAtT_chain {xs : List TVal} {n : Nat} {t : TVal} (h : xs[n]? = some t) :
    listAtT (chainOf xs) (.big n) = some t := by
  obtain ⟨tag, fs, hc⟩ := chainOf_obj xs
  rw [hc, listAtT_obj, ← hc, Int.toNat_natCast, dropCells_chainOf]
  cases hxs : xs.drop n with
  | nil =>
    have : xs.length ≤ n := List.drop_eq_nil_iff.mp hxs
    simp [List.getElem?_eq_none this] at h
  | cons y ys =>
    have hy : xs[n]? = some y := by
      rw [← List.head?_drop, hxs]; rfl
    rw [h] at hy
    cases hy
    rfl

theorem listDropT_chain (xs : List TVal) (n : Nat) :
    listDropT (chainOf xs) (.big n) = some (chainOf (xs.drop n)) := by
  obtain ⟨tag, fs, h⟩ := chainOf_obj xs
  rw [h, listDropT_obj, ← h, Int.toNat_natCast, dropCells_chainOf]

end Correctness.Target.TS
