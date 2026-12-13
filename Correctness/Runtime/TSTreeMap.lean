import Std.Data.TreeMap

/-!
# `runtime/ts/runtime.ts`: the ordered map equals `Std.TreeMap` on `bigint` keys (M4, TreeMap)

The runtime's `TreeMap` is a height-balanced tree (`treeBalance`'s rotations). Its keys are
`bigint`s here: the `Nat`, `Int`, `UIntN` and `SIntN` keys of Lean, whose order is `compare`
(`Key.cmp` in Leanto/IR/Value.lean, the order `Std.TreeMap` uses). The model:

* `TNode` is the runtime's `TreeNode`; `null` is `TNode.nil`. `height` and `size` are fields,
  computed as the source computes them (`tMk`), so `treeBalance`'s decisions are transcribed.
* `ino` is the in-order sequence of entries, which `treeWalk` visits. Rotations keep `ino`
  whatever their shape (`tBal_ino`), so the balance invariant is not needed for correctness,
  only for speed.
* On a search tree (`Sorted`: `ino` has strictly increasing keys) insert and erase act on `ino`
  as `insertKV` and `eraseKV` (`tIns_ino`, `tErase_ino`), and lookup is `lookupKV` (`tFind_eq`).
* `Std.TreeMap.ofList` of a sorted list answers `get?` as `lookupKV` does (`std_get_ofList`).
  So `treeFind`, `treeInsert` and `treeErase` agree with Std's `get?`, `insert` and `erase`
  (`tree_get_std`, `tree_insert_std`, `tree_erase_std`), through the Std lemmas
  `getElem?_ofList_of_mem`, `getElem?_ofList_of_contains_eq_false`, `getElem?_insert` and
  `getElem?_erase`. The entries of the result stay sorted.

Host model (trusted, each a `-- model:` definition or a stated clause):
* H1 `bigint` `<`, `>`, `===` are the order and equality of the mathematical values (ECMA-262,
  BigInt::lessThan and IsStrictlyEqual). `treeCompare`'s bigint branch returns the sign of the
  difference (its own source text).
* H2 `===` on two node references (`treeErase`'s `l === n.left`) is object identity. Modelled
  by Lean's `=`; when it holds the function returns its argument, otherwise a rebuilt node.
  Both branches have the same in-order sequence (`tErase_ino`), so the proof does not depend on
  whether the host's test fires.
* H3 `(lo + hi) >> 1` is `(lo + hi) / 2` on the non-negative integers the builder reaches
  (ECMA-262, the `>>` of an int32 value; sizes are below 2^30).

Not proved here: `treeBuild` (`tBuild`, its in-order sequence), `treeEraseMin`'s
`ino` as a separate statement beyond `tMin_spec`, the `TreeMap` class's `size` getter (`tSz`),
`contains` and `has` as separate functions, the `treeIterator`s, and the string branch of
`treeCompare` (its own file, with the string offsets). `tBal`'s height invariant is not stated.
-/

namespace Correctness.Runtime.TSTreeMap

open Classical

/-! ## `treeCompare` on bigints (H1) -/

/- source: runtime/ts/runtime.ts
export function treeCompare(a: unknown, b: unknown): number {
  if (typeof a === "string") {
    const s = b as string;
    let i = 0;
    let j = 0;
    while (i < a.length && j < s.length) {
      const x = a.codePointAt(i)!;
      const y = s.codePointAt(j)!;
      if (x !== y) return x < y ? -1 : 1;
      i += x > 0xffff ? 2 : 1;
      j += y > 0xffff ? 2 : 1;
    }
    if (i >= a.length) return j >= s.length ? 0 : -1;
    return 1;
  }
  if (typeof a === "boolean") return Number(a) - Number(b as boolean);
  const x = a as bigint;
  const y = b as bigint;
  return x < y ? -1 : x > y ? 1 : 0;
}
-/
/-- `treeCompare`'s bigint branch: `-1`, `0`, `1` by the order of the values. -/
def treeCompareBig (a b : Int) : Int := if a < b then -1 else if a > b then 1 else 0

theorem treeCompareBig_neg_iff (a b : Int) : treeCompareBig a b < 0 ↔ a < b := by
  unfold treeCompareBig; repeat' split <;> constructor <;> intro <;> omega

theorem treeCompareBig_eq_zero_iff (a b : Int) : treeCompareBig a b = 0 ↔ a = b := by
  unfold treeCompareBig; repeat' split <;> constructor <;> intro <;> omega

theorem treeCompareBig_pos_iff (a b : Int) : 0 < treeCompareBig a b ↔ b < a := by
  unfold treeCompareBig; repeat' split <;> constructor <;> intro <;> omega

/-! ## Nodes -/

/-- The runtime's `TreeNode`: `null` is `nil`. -/
inductive TNode (V : Type) : Type where
  | nil : TNode V
  | node (left : TNode V) (key : Int) (value : V) (right : TNode V) (height size : Nat) : TNode V

variable {V : Type}

/- source: runtime/ts/runtime.ts
const treeH = <K, V>(n: TreeNode<K, V> | null): number => (n === null ? 0 : n.height);
-/
/- source: runtime/ts/runtime.ts
const treeSz = <K, V>(n: TreeNode<K, V> | null): number => (n === null ? 0 : n.size);
-/
def tH : TNode V → Nat
  | .nil => 0
  | .node _ _ _ _ h _ => h

def tSz : TNode V → Nat
  | .nil => 0
  | .node _ _ _ _ _ s => s

/- source: runtime/ts/runtime.ts
function treeMk<K, V>(key: K, value: V, left: TreeNode<K, V> | null, right: TreeNode<K, V> | null): TreeNode<K, V> {
  return {
    key, value, left, right,
    height: 1 + Math.max(treeH(left), treeH(right)),
    size: 1 + treeSz(left) + treeSz(right),
  };
}
-/
def tMk (key : Int) (value : V) (left right : TNode V) : TNode V :=
  .node left key value right (1 + max (tH left) (tH right)) (1 + tSz left + tSz right)

/- source: runtime/ts/runtime.ts
function treeBalance<K, V>(key: K, value: V, left: TreeNode<K, V> | null, right: TreeNode<K, V> | null): TreeNode<K, V> {
  const hl = treeH(left);
  const hr = treeH(right);
  if (hl > hr + 1) {
    const l = left!;
    if (treeH(l.left) >= treeH(l.right)) return treeMk(l.key, l.value, l.left, treeMk(key, value, l.right, right));
    const lr = l.right!;
    return treeMk(lr.key, lr.value, treeMk(l.key, l.value, l.left, lr.left), treeMk(key, value, lr.right, right));
  }
  if (hr > hl + 1) {
    const r = right!;
    if (treeH(r.right) >= treeH(r.left)) return treeMk(r.key, r.value, treeMk(key, value, left, r.left), r.right);
    const rl = r.left!;
    return treeMk(rl.key, rl.value, treeMk(key, value, left, rl.left), treeMk(r.key, r.value, rl.right, r.right));
  }
  return treeMk(key, value, left, right);
}
-/
def tBal (key : Int) (value : V) (left right : TNode V) : TNode V :=
  if tH left > tH right + 1 then
    match left with
    | .nil => tMk key value left right
    | .node ll lk lv lr _ _ =>
      if tH ll ≥ tH lr then tMk lk lv ll (tMk key value lr right)
      else match lr with
        | .nil => tMk lk lv ll (tMk key value lr right)
        | .node lrl lrk lrv lrr _ _ => tMk lrk lrv (tMk lk lv ll lrl) (tMk key value lrr right)
  else if tH right > tH left + 1 then
    match right with
    | .nil => tMk key value left right
    | .node rl rk rv rr _ _ =>
      if tH rr ≥ tH rl then tMk rk rv (tMk key value left rl) rr
      else match rl with
        | .nil => tMk rk rv (tMk key value left rl) rr
        | .node rll rlk rlv rlr _ _ => tMk rlk rlv (tMk key value left rll) (tMk rk rv rlr rr)
  else tMk key value left right

/- source: runtime/ts/runtime.ts
function treeInsert<K, V>(n: TreeNode<K, V> | null, k: K, v: V, cmp: (a: K, b: K) => number): TreeNode<K, V> {
  if (n === null) return treeMk(k, v, null, null);
  const c = cmp(k, n.key);
  if (c < 0) return treeBalance(n.key, n.value, treeInsert(n.left, k, v, cmp), n.right);
  if (c > 0) return treeBalance(n.key, n.value, n.left, treeInsert(n.right, k, v, cmp));
  return treeMk(k, v, n.left, n.right);
}
-/
def tIns (n : TNode V) (k : Int) (v : V) : TNode V :=
  match n with
  | .nil => tMk k v .nil .nil
  | .node l key val r _ _ =>
    if treeCompareBig k key < 0 then tBal key val (tIns l k v) r
    else if treeCompareBig k key > 0 then tBal key val l (tIns r k v)
    else tMk k v l r

/-- The leftmost entry of a non-null tree (`while (m.left !== null) m = m.left`). -/
def tMinKV : TNode V → Option (Int × V)
  | .nil => none
  | .node .nil k v _ _ _ => some (k, v)
  | .node l _ _ _ _ _ => tMinKV l

/- source: runtime/ts/runtime.ts
function treeEraseMin<K, V>(n: TreeNode<K, V>): TreeNode<K, V> | null {
  if (n.left === null) return n.right;
  return treeBalance(n.key, n.value, treeEraseMin(n.left), n.right);
}
-/
def tEraseMin : TNode V → TNode V
  | .nil => .nil
  | .node l k v r _ _ =>
    match l with
    | .nil => r
    | _ => tBal k v (tEraseMin l) r

/- source: runtime/ts/runtime.ts
function treeErase<K, V>(n: TreeNode<K, V> | null, k: K, cmp: (a: K, b: K) => number): TreeNode<K, V> | null {
  if (n === null) return null;
  const c = cmp(k, n.key);
  if (c < 0) {
    const l = treeErase(n.left, k, cmp);
    return l === n.left ? n : treeBalance(n.key, n.value, l, n.right);
  }
  if (c > 0) {
    const r = treeErase(n.right, k, cmp);
    return r === n.right ? n : treeBalance(n.key, n.value, n.left, r);
  }
  if (n.left === null) return n.right;
  if (n.right === null) return n.left;
  let m = n.right;
  while (m.left !== null) m = m.left;
  return treeBalance(m.key, m.value, n.left, treeEraseMin(n.right));
}
-/
noncomputable def tErase : TNode V → Int → TNode V
  | .nil, _ => .nil
  | .node l key val r h s, k =>
    if treeCompareBig k key < 0 then
      let l' := tErase l k
      if l' = l then .node l key val r h s else tBal key val l' r
    else if treeCompareBig k key > 0 then
      let r' := tErase r k
      if r' = r then .node l key val r h s else tBal key val l r'
    else
      match l, r with
      | .nil, _ => r
      | _, .nil => l
      | _, _ =>
        match tMinKV r with
        | none => l
        | some (mk, mv) => tBal mk mv l (tEraseMin r)

/- source: runtime/ts/runtime.ts
function treeFind<K, V>(n: TreeNode<K, V> | null, k: K, cmp: (a: K, b: K) => number): TreeNode<K, V> | null {
  while (n !== null) {
    const c = cmp(k, n.key);
    if (c === 0) return n;
    n = c < 0 ? n.left : n.right;
  }
  return null;
}
-/
def tFind : TNode V → Int → Option V
  | .nil, _ => none
  | .node l key val r _ _, k =>
    if treeCompareBig k key = 0 then some val
    else if treeCompareBig k key < 0 then tFind l k
    else tFind r k

/- source: runtime/ts/runtime.ts
function treeBuild<K, V>(es: readonly (readonly [K, V])[], lo: number, hi: number): TreeNode<K, V> | null {
  if (lo >= hi) return null;
  const mid = (lo + hi) >> 1;
  const e = es[mid]!;
  return treeMk(e[0], e[1], treeBuild(es, lo, mid), treeBuild(es, mid + 1, hi));
}
-/
def tBuild [Inhabited V] (es : List (Int × V)) (lo hi : Nat) : TNode V :=
  if lo ≥ hi then .nil
  else
    let e := es[(lo + hi) / 2]!
    tMk e.1 e.2 (tBuild es lo ((lo + hi) / 2)) (tBuild es ((lo + hi) / 2 + 1) hi)
termination_by hi - lo
decreasing_by all_goals omega

/-! ## The in-order sequence -/

/-- The entries in key order: what `treeWalk` visits. -/
def ino : TNode V → List (Int × V)
  | .nil => []
  | .node l k v r _ _ => ino l ++ (k, v) :: ino r

/-- Keys strictly increasing: the search-tree invariant of a `TreeMap`. -/
def Sorted (L : List (Int × V)) : Prop := L.Pairwise (fun a b => a.1 < b.1)

theorem tMk_ino (k : Int) (v : V) (l r : TNode V) :
    ino (tMk k v l r) = ino l ++ (k, v) :: ino r := by
  simp [tMk, ino]

/-- Rotations keep the in-order sequence, whatever the shape. -/
theorem tBal_ino (k : Int) (v : V) (l r : TNode V) :
    ino (tBal k v l r) = ino l ++ (k, v) :: ino r := by
  unfold tBal
  split
  · rename_i h1
    cases l with
    | nil => simp [tH] at h1
    | node ll lk lv lr lh ls =>
      dsimp only
      split
      · simp [tMk_ino, ino, List.append_assoc]
      · cases lr with
        | nil => simp [tMk_ino, ino, List.append_assoc]
        | node lrl lrk lrv lrr _ _ => simp [tMk_ino, ino, List.append_assoc]
  · split
    · rename_i h2
      cases r with
      | nil => simp [tH] at h2
      | node rl rk rv rr rh rs =>
        dsimp only
        split
        · simp [tMk_ino, ino, List.append_assoc]
        · cases rl with
          | nil => simp [tMk_ino, ino, List.append_assoc]
          | node rll rlk rlv rlr _ _ => simp [tMk_ino, ino, List.append_assoc]
    · rw [tMk_ino]


/-! ## Sorted lists: the operations the tree performs on its in-order sequence -/

/-- Insert or replace, on a sorted list (the search of `treeInsert`). -/
def insertKV : List (Int × V) → Int → V → List (Int × V)
  | [], k, v => [(k, v)]
  | (a, b) :: L, k, v =>
    if a < k then (a, b) :: insertKV L k v
    else if k < a then (k, v) :: (a, b) :: L
    else (k, v) :: L

/-- Erase, on a sorted list. -/
def eraseKV : List (Int × V) → Int → List (Int × V)
  | [], _ => []
  | (a, b) :: L, k =>
    if a < k then (a, b) :: eraseKV L k
    else if k < a then (a, b) :: L
    else L

/-- Lookup, on a sorted list (the search of `treeFind`). -/
def lookupKV : List (Int × V) → Int → Option V
  | [], _ => none
  | (a, b) :: L, k =>
    if a < k then lookupKV L k
    else if k < a then none
    else some b

theorem sorted_cons {a : Int} {b : V} {L : List (Int × V)} :
    Sorted ((a, b) :: L) ↔ (∀ x ∈ L, a < x.1) ∧ Sorted L := by
  unfold Sorted; rw [List.pairwise_cons]

/-- A sorted list split at an entry: the parts are sorted and lie below and above it. -/
theorem sorted_split {A B : List (Int × V)} {k : Int} {v : V} (hs : Sorted (A ++ (k, v) :: B)) :
    Sorted A ∧ Sorted B ∧ (∀ x ∈ A, x.1 < k) ∧ (∀ x ∈ B, k < x.1) := by
  unfold Sorted at *
  rw [List.pairwise_append, List.pairwise_cons] at hs
  obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := hs
  exact ⟨h1, h3, fun x hx => h4 x hx (k, v) (List.mem_cons_self), h2⟩

theorem insertKV_gt (B : List (Int × V)) (k : Int) (v : V) (h : ∀ x ∈ B, k < x.1) :
    insertKV B k v = (k, v) :: B := by
  cases B with
  | nil => rfl
  | cons p rest =>
    obtain ⟨a, b⟩ := p
    have ha : k < a := h (a, b) (by simp)
    have hn : ¬ a < k := by omega
    simp [insertKV, hn, ha]

theorem insertKV_append_gt (A B : List (Int × V)) (k : Int) (v : V) (h : ∀ x ∈ B, k < x.1) :
    insertKV (A ++ B) k v = insertKV A k v ++ B := by
  induction A with
  | nil => simp [insertKV, insertKV_gt B k v h]
  | cons p A ih =>
    obtain ⟨a, b⟩ := p
    rcases (show a < k ∨ a = k ∨ k < a by omega) with h1 | h1 | h1
    · simp [insertKV, h1, ih]
    · subst h1; simp [insertKV]
    · have h2 : ¬ a < k := by omega
      simp [insertKV, h1, h2]

theorem insertKV_append_lt (A B : List (Int × V)) (k : Int) (v : V) (h : ∀ x ∈ A, x.1 < k) :
    insertKV (A ++ B) k v = A ++ insertKV B k v := by
  induction A with
  | nil => simp
  | cons p A ih =>
    obtain ⟨a, b⟩ := p
    have ha : a < k := h (a, b) (by simp)
    have hA : ∀ x ∈ A, x.1 < k := fun x hx => h x (by simp [hx])
    simp [insertKV, ha, ih hA]

theorem insertKV_mem (L : List (Int × V)) (k : Int) (v : V) (x : Int × V)
    (hx : x ∈ insertKV L k v) : x ∈ L ∨ x = (k, v) := by
  induction L with
  | nil => simp [insertKV] at hx; exact Or.inr hx
  | cons p L ih =>
    obtain ⟨a, b⟩ := p
    rcases (show a < k ∨ a = k ∨ k < a by omega) with h1 | h1 | h1
    · have hx' : x ∈ (a, b) :: insertKV L k v := by simpa [insertKV, h1] using hx
      rcases List.mem_cons.mp hx' with h | h
      · exact Or.inl (by simp [h])
      · rcases ih h with h' | h'
        · exact Or.inl (List.mem_cons_of_mem _ h')
        · exact Or.inr h'
    · subst h1
      have hx' : x = (a, v) ∨ x ∈ L := by simpa [insertKV] using hx
      rcases hx' with h | h
      · exact Or.inr h
      · exact Or.inl (List.mem_cons_of_mem _ h)
    · have h2 : ¬ a < k := by omega
      have hx' : x = (k, v) ∨ x = (a, b) ∨ x ∈ L := by simpa [insertKV, h2, h1] using hx
      rcases hx' with h | h | h
      · exact Or.inr h
      · exact Or.inl (by simp [h])
      · exact Or.inl (List.mem_cons_of_mem _ h)

theorem insertKV_sorted (L : List (Int × V)) (k : Int) (v : V) (hs : Sorted L) :
    Sorted (insertKV L k v) := by
  induction L with
  | nil => simp [insertKV, Sorted]
  | cons p L ih =>
    obtain ⟨a, b⟩ := p
    have hs' := sorted_cons.mp hs
    rcases (show a < k ∨ a = k ∨ k < a by omega) with h1 | h1 | h1
    · have e : insertKV ((a, b) :: L) k v = (a, b) :: insertKV L k v := by simp [insertKV, h1]
      rw [e]
      refine sorted_cons.mpr ⟨fun x hx => ?_, ih hs'.2⟩
      rcases insertKV_mem L k v x hx with h | h
      · exact hs'.1 x h
      · rw [h]; exact h1
    · subst h1
      have e : insertKV ((a, b) :: L) a v = (a, v) :: L := by simp [insertKV]
      rw [e]
      exact sorted_cons.mpr ⟨hs'.1, hs'.2⟩
    · have h2 : ¬ a < k := by omega
      have e : insertKV ((a, b) :: L) k v = (k, v) :: (a, b) :: L := by
        simp [insertKV, h2, h1]
      rw [e]
      refine sorted_cons.mpr ⟨fun x hx => ?_, hs⟩
      rcases List.mem_cons.mp hx with h | h
      · rw [h]; exact h1
      · have := hs'.1 x h; omega

theorem eraseKV_sublist (L : List (Int × V)) (k : Int) : List.Sublist (eraseKV L k) L := by
  induction L with
  | nil => simp [eraseKV]
  | cons p L ih =>
    obtain ⟨a, b⟩ := p
    rcases (show a < k ∨ a = k ∨ k < a by omega) with h1 | h1 | h1
    · simp only [eraseKV, if_pos h1]
      exact List.Sublist.cons₂ _ ih
    · have h2 : ¬ a < k := by omega
      have h3 : ¬ k < a := by omega
      simp only [eraseKV, if_neg h2, if_neg h3]
      exact List.sublist_cons_self _ _
    · have h2 : ¬ a < k := by omega
      simp only [eraseKV, if_neg h2, if_pos h1]
      exact List.Sublist.refl _

theorem eraseKV_sorted (L : List (Int × V)) (k : Int) (hs : Sorted L) :
    Sorted (eraseKV L k) := List.Pairwise.sublist (eraseKV_sublist L k) hs

theorem eraseKV_gt (B : List (Int × V)) (k : Int) (h : ∀ x ∈ B, k < x.1) : eraseKV B k = B := by
  cases B with
  | nil => rfl
  | cons p rest =>
    obtain ⟨a, b⟩ := p
    have ha : k < a := h (a, b) (by simp)
    have hn : ¬ a < k := by omega
    simp [eraseKV, hn, ha]

theorem eraseKV_append_gt (A B : List (Int × V)) (k : Int) (h : ∀ x ∈ B, k < x.1) :
    eraseKV (A ++ B) k = eraseKV A k ++ B := by
  induction A with
  | nil => simp [eraseKV, eraseKV_gt B k h]
  | cons p A ih =>
    obtain ⟨a, b⟩ := p
    rcases (show a < k ∨ a = k ∨ k < a by omega) with h1 | h1 | h1
    · simp [eraseKV, h1, ih]
    · subst h1; simp [eraseKV]
    · have h2 : ¬ a < k := by omega
      simp [eraseKV, h1, h2]

theorem eraseKV_append_lt (A : List (Int × V)) (x : Int × V) (B : List (Int × V)) (k : Int)
    (hA : ∀ y ∈ A, y.1 < k) (hx : x.1 < k) :
    eraseKV (A ++ x :: B) k = A ++ x :: eraseKV B k := by
  induction A with
  | nil =>
    obtain ⟨a, b⟩ := x
    have ha : a < k := hx
    simp [eraseKV, ha]
  | cons p A ih =>
    obtain ⟨a, b⟩ := p
    have ha : a < k := hA (a, b) (by simp)
    simp [eraseKV, ha, ih (fun y hy => hA y (by simp [hy]))]

/-- Erase with the key in the middle: everything before it is smaller, everything after larger. -/
theorem eraseKV_append_mid (A B : List (Int × V)) (k : Int) (v : V)
    (hA : ∀ x ∈ A, x.1 < k) (hB : ∀ x ∈ B, k < x.1) :
    eraseKV (A ++ (k, v) :: B) k = A ++ B := by
  induction A with
  | nil =>
    have hn : ¬ k < k := by omega
    simp only [List.nil_append, eraseKV, if_neg hn]
  | cons p A ih =>
    obtain ⟨a, b⟩ := p
    have ha : a < k := hA (a, b) (by simp)
    simp [eraseKV, ha, ih (fun x hx => hA x (by simp [hx]))]

/-! ## Lookup on sorted lists -/

theorem lookupKV_none_of_gt (B : List (Int × V)) (k : Int) (h : ∀ x ∈ B, k < x.1) :
    lookupKV B k = none := by
  cases B with
  | nil => rfl
  | cons p rest =>
    obtain ⟨a, b⟩ := p
    have ha : k < a := h (a, b) (by simp)
    have hn : ¬ a < k := by omega
    simp [lookupKV, hn, ha]

theorem lookupKV_append_lt (A B : List (Int × V)) (k : Int) (hA : ∀ x ∈ A, x.1 < k) :
    lookupKV (A ++ B) k = lookupKV B k := by
  induction A with
  | nil => rfl
  | cons p A ih =>
    obtain ⟨a, b⟩ := p
    have ha : a < k := hA (a, b) (by simp)
    simp [lookupKV, ha, ih (fun x hx => hA x (by simp [hx]))]

theorem lookupKV_append_eq (A B : List (Int × V)) (k : Int) (v : V) (hA : ∀ x ∈ A, x.1 < k) :
    lookupKV (A ++ (k, v) :: B) k = some v := by
  rw [lookupKV_append_lt A _ k hA]
  simp [lookupKV]

theorem lookupKV_append_gt (A B : List (Int × V)) (k : Int) (hB : ∀ x ∈ B, k < x.1) :
    lookupKV (A ++ B) k = lookupKV A k := by
  induction A with
  | nil => simp [lookupKV_none_of_gt B k hB, lookupKV]
  | cons p A ih =>
    obtain ⟨a, b⟩ := p
    rcases (show a < k ∨ a = k ∨ k < a by omega) with h1 | h1 | h1
    · simp [lookupKV, h1, ih]
    · subst h1; simp [lookupKV]
    · have h2 : ¬ a < k := by omega
      simp [lookupKV, h1, h2]

/-- Lookup after an insert: the new value at `k`, the old one elsewhere. -/
theorem lookupKV_insertKV (L : List (Int × V)) (k : Int) (v : V) (a : Int) (hs : Sorted L) :
    lookupKV (insertKV L k v) a = if a = k then some v else lookupKV L a := by
  induction L with
  | nil =>
    rcases (show a < k ∨ a = k ∨ k < a by omega) with h1 | h1 | h1
    · have h2 : a ≠ k := by omega
      have h3 : ¬ k < a := by omega
      simp [insertKV, lookupKV, h1, h2, h3]
    · subst h1; simp [insertKV, lookupKV]
    · have h2 : a ≠ k := by omega
      simp [insertKV, lookupKV, h1, h2]
  | cons p L ih =>
    obtain ⟨x, b⟩ := p
    have hs' := sorted_cons.mp hs
    rcases (show x < k ∨ x = k ∨ k < x by omega) with hx | hx | hx
    · have e : insertKV ((x, b) :: L) k v = (x, b) :: insertKV L k v := by simp [insertKV, hx]
      rw [e]
      rcases (show x < a ∨ a = x ∨ a < x by omega) with hxa | hxa | hxa
      · have e1 : lookupKV ((x, b) :: insertKV L k v) a = lookupKV (insertKV L k v) a := by
          simp [lookupKV, hxa]
        have e2 : lookupKV ((x, b) :: L) a = lookupKV L a := by simp [lookupKV, hxa]
        rw [e1, e2, ih hs'.2]
      · have hak : a ≠ k := by omega
        subst hxa
        simp [lookupKV, hak]
      · have hak : a ≠ k := by omega
        have hna : ¬ x < a := by omega
        simp [lookupKV, hak, hna, hxa]
    · subst hx
      rcases (show a = x ∨ x < a ∨ a < x by omega) with hxa | hxa | hxa
      · subst hxa; simp [insertKV, lookupKV]
      · have e : insertKV ((x, b) :: L) x v = (x, v) :: L := by simp [insertKV]
        have hak : a ≠ x := by omega
        rw [e]
        simp [lookupKV, hak, hxa]
      · have e : insertKV ((x, b) :: L) x v = (x, v) :: L := by simp [insertKV]
        have hak : a ≠ x := by omega
        rw [e]
        simp [lookupKV, hak, hxa]
    · have e : insertKV ((x, b) :: L) k v = (k, v) :: (x, b) :: L := by
        simp [insertKV, show ¬ x < k by omega, hx]
      rw [e]
      rcases (show a = k ∨ k < a ∨ a < k by omega) with hak | hak | hak
      · subst hak; simp [lookupKV]
      · have hn : ¬ a < k := by omega
        have hne : a ≠ k := by omega
        simp [lookupKV, hak, hne, hn]
      · have hne : a ≠ k := by omega
        simp [lookupKV, hne, show ¬ k < a by omega, show ¬ x < a by omega, show a < x by omega, hak]

/-! ## Tree operations against their in-order sequence -/

theorem insertKV_append_mid (A B : List (Int × V)) (k : Int) (v v0 : V)
    (hA : ∀ x ∈ A, x.1 < k) (hB : ∀ x ∈ B, k < x.1) :
    insertKV (A ++ (k, v0) :: B) k v = A ++ (k, v) :: B := by
  induction A with
  | nil => simp [insertKV]
  | cons p A ih =>
    obtain ⟨a, b⟩ := p
    have ha : a < k := hA (a, b) (by simp)
    simp [insertKV, ha, ih (fun x hx => hA x (by simp [hx]))]

theorem insertKV_cons_gt (a : Int) (b : V) (L : List (Int × V)) (k : Int) (v : V) (h : a < k) :
    insertKV ((a, b) :: L) k v = (a, b) :: insertKV L k v := by
  simp [insertKV, h]

/-- `treeInsert` keeps the in-order sequence equal to `insertKV` on it. -/
theorem tIns_ino (n : TNode V) (k : Int) (v : V) :
    Sorted (ino n) → ino (tIns n k v) = insertKV (ino n) k v := by
  induction n with
  | nil => intro _; simp [tIns, tMk_ino, ino, insertKV]
  | node l key val r h s ihl ihr =>
    intro hs
    simp only [ino] at hs ⊢
    obtain ⟨hl, hr, hlt, hgt⟩ := sorted_split hs
    rcases (show k < key ∨ k = key ∨ key < k by omega) with hk | hk | hk
    · have hc : treeCompareBig k key < 0 := (treeCompareBig_neg_iff k key).mpr hk
      simp only [tIns, if_pos hc]
      have hB : ∀ x ∈ (key, val) :: ino r, k < x.1 := by
        intro x hx
        rcases List.mem_cons.mp hx with h' | h'
        · rw [h']; exact hk
        · have := hgt x h'; omega
      rw [tBal_ino, ihl hl, insertKV_append_gt _ _ k v hB]
    · have hc0 : treeCompareBig k key = 0 := by
        rw [hk]; exact (treeCompareBig_eq_zero_iff key key).mpr rfl
      have hn1 : ¬ treeCompareBig k key < 0 := by omega
      have hn2 : ¬ 0 < treeCompareBig k key := by omega
      simp only [tIns, if_neg hn1, if_neg hn2]
      rw [tMk_ino, hk]
      exact (insertKV_append_mid (ino l) (ino r) key v val hlt hgt).symm
    · have hc : 0 < treeCompareBig k key := (treeCompareBig_pos_iff k key).mpr hk
      have hn1 : ¬ treeCompareBig k key < 0 := by
        rw [treeCompareBig_neg_iff]; omega
      simp only [tIns, if_neg hn1, if_pos hc]
      have hA : ∀ x ∈ ino l, x.1 < k := fun x hx => by have := hlt x hx; omega
      rw [tBal_ino, ihr hr, insertKV_append_lt _ _ k v hA, insertKV_cons_gt key val _ k v hk]

/-- `treeFind` is `lookupKV` on the in-order sequence. -/
theorem tFind_eq (n : TNode V) (k : Int) :
    Sorted (ino n) → tFind n k = lookupKV (ino n) k := by
  induction n with
  | nil => intro _; simp [tFind, ino, lookupKV]
  | node l key val r h s ihl ihr =>
    intro hs
    simp only [ino] at hs ⊢
    obtain ⟨hl, hr, hlt, hgt⟩ := sorted_split hs
    rcases (show k < key ∨ k = key ∨ key < k by omega) with hk | hk | hk
    · have hc : treeCompareBig k key ≠ 0 := by
        rw [Ne, treeCompareBig_eq_zero_iff]; omega
      have hc2 : treeCompareBig k key < 0 := (treeCompareBig_neg_iff k key).mpr hk
      simp only [tFind, if_neg hc, if_pos hc2]
      have hB : ∀ x ∈ (key, val) :: ino r, k < x.1 := by
        intro x hx
        rcases List.mem_cons.mp hx with h' | h'
        · rw [h']; exact hk
        · have := hgt x h'; omega
      rw [lookupKV_append_gt _ _ k hB]
      exact ihl hl
    · have hc : treeCompareBig k key = 0 := by
        rw [hk]; exact (treeCompareBig_eq_zero_iff key key).mpr rfl
      simp only [tFind, if_pos hc]
      rw [hk, lookupKV_append_eq (ino l) (ino r) key val hlt]
    · have hc : 0 < treeCompareBig k key := (treeCompareBig_pos_iff k key).mpr hk
      have hn1 : ¬ treeCompareBig k key < 0 := by
        rw [treeCompareBig_neg_iff]; omega
      have hn2 : treeCompareBig k key ≠ 0 := by
        rw [Ne, treeCompareBig_eq_zero_iff]; omega
      simp only [tFind, if_neg hn2, if_neg hn1]
      have hA : ∀ x ∈ ino l, x.1 < k := fun x hx => by have := hlt x hx; omega
      rw [lookupKV_append_lt _ _ k hA]
      simp only [lookupKV, if_pos hk]
      exact ihr hr

theorem ino_node (l : TNode V) (k : Int) (v : V) (r : TNode V) (h s : Nat) :
    ino (.node l k v r h s) = ino l ++ (k, v) :: ino r := by
  simp [ino]

/-- The leftmost entry of a non-null tree is the head of its in-order sequence, and `treeEraseMin` drops it. -/
theorem tMin_spec : ∀ (n : TNode V), n ≠ .nil →
    ∃ mk mv, tMinKV n = some (mk, mv) ∧ ino n = (mk, mv) :: ino (tEraseMin n)
  | .nil, h => absurd rfl h
  | .node .nil k v r _ _, _ => ⟨k, v, by simp [tMinKV], by simp [tEraseMin, ino]⟩
  | .node (.node ll lk lv lr lh ls) k v r h s, _ => by
    obtain ⟨mk, mv, hm, hsp⟩ := tMin_spec (.node ll lk lv lr lh ls) (by intro h; cases h)
    refine ⟨mk, mv, ?_, ?_⟩
    · simp only [tMinKV]; exact hm
    · rw [show tEraseMin (.node (.node ll lk lv lr lh ls) k v r h s)
            = tBal k v (tEraseMin (.node ll lk lv lr lh ls)) r from rfl,
          tBal_ino, ino_node, hsp]
      simp

/-- `treeErase` is `eraseKV` on the in-order sequence. -/
theorem tErase_ino (n : TNode V) (k : Int) :
    Sorted (ino n) → ino (tErase n k) = eraseKV (ino n) k := by
  induction n with
  | nil => intro _; simp [tErase, ino, eraseKV]
  | node l key val r h s ihl ihr =>
    intro hs
    simp only [ino] at hs ⊢
    obtain ⟨hl, hr, hlt, hgt⟩ := sorted_split hs
    rcases (show k < key ∨ k = key ∨ key < k by omega) with hk | hk | hk
    · have hc : treeCompareBig k key < 0 := (treeCompareBig_neg_iff k key).mpr hk
      have hB : ∀ x ∈ (key, val) :: ino r, k < x.1 := by
        intro x hx
        rcases List.mem_cons.mp hx with h' | h'
        · rw [h']; exact hk
        · have := hgt x h'; omega
      simp only [tErase, if_pos hc]
      by_cases heq : tErase l k = l
      · rw [if_pos heq]
        simp only [ino]
        have e := ihl hl
        rw [heq] at e
        rw [eraseKV_append_gt _ _ k hB, ← e]
      · rw [if_neg heq, tBal_ino, ihl hl, eraseKV_append_gt _ _ k hB]
    · have hc0 : treeCompareBig k key = 0 := by
        rw [hk]; exact (treeCompareBig_eq_zero_iff key key).mpr rfl
      have hn1 : ¬ treeCompareBig k key < 0 := by omega
      have hn2 : ¬ 0 < treeCompareBig k key := by omega
      simp only [tErase, if_neg hn1, if_neg hn2]
      cases l with
      | nil => simp [eraseKV, hk, ino]
      | node ll lk lv lr lh ls =>
        cases r with
        | nil =>
          have e := eraseKV_append_mid (ino (TNode.node ll lk lv lr lh ls)) [] key val hlt
            (fun x hx => by simp at hx)
          rw [hk]
          simp only [ino, List.append_nil, List.nil_append] at e ⊢
          exact e.symm
        | node rl rk rv rr rh rs =>
          obtain ⟨mk, mv, hm, hsp⟩ := tMin_spec (.node rl rk rv rr rh rs) (by intro h; cases h)
          simp only [hm]
          rw [tBal_ino, ← hsp, hk]
          exact (eraseKV_append_mid _ _ key val hlt hgt).symm
    · have hc2 : 0 < treeCompareBig k key := (treeCompareBig_pos_iff k key).mpr hk
      have hn1 : ¬ treeCompareBig k key < 0 := by
        rw [treeCompareBig_neg_iff]; omega
      have hA : ∀ x ∈ ino l, x.1 < k := fun x hx => by have := hlt x hx; omega
      simp only [tErase, if_neg hn1, if_pos hc2]
      by_cases heq : tErase r k = r
      · rw [if_pos heq]
        simp only [ino]
        have e := ihr hr
        rw [heq] at e
        rw [eraseKV_append_lt _ _ _ k hA hk, ← e]
      · rw [if_neg heq, tBal_ino, ihr hr, eraseKV_append_lt _ _ _ k hA hk]

/-! ## Against `Std.TreeMap` -/

theorem lookupKV_some_mem (L : List (Int × V)) (a : Int) (v : V) (hs : Sorted L) :
    lookupKV L a = some v → (a, v) ∈ L := by
  induction L with
  | nil => simp [lookupKV]
  | cons p L ih =>
    obtain ⟨x, b⟩ := p
    have hs' := sorted_cons.mp hs
    intro h
    rcases (show x < a ∨ a = x ∨ a < x by omega) with h1 | h1 | h1
    · have e : lookupKV ((x, b) :: L) a = lookupKV L a := by simp [lookupKV, h1]
      rw [e] at h
      exact List.mem_cons_of_mem _ (ih hs'.2 h)
    · subst h1
      have e : lookupKV ((a, b) :: L) a = some b := by simp [lookupKV]
      rw [e] at h
      cases h
      exact List.mem_cons_self
    · have e : lookupKV ((x, b) :: L) a = none := by
        have hn : ¬ x < a := by omega
        simp [lookupKV, hn, h1]
      rw [e] at h
      cases h

theorem lookupKV_none_not_mem (L : List (Int × V)) (a : Int) (hs : Sorted L) :
    lookupKV L a = none → ∀ w, (a, w) ∉ L := by
  induction L with
  | nil => intro _ w h; cases h
  | cons p L ih =>
    obtain ⟨x, b⟩ := p
    have hs' := sorted_cons.mp hs
    intro h w hm
    rcases (show x < a ∨ a = x ∨ a < x by omega) with h1 | h1 | h1
    · have e : lookupKV ((x, b) :: L) a = lookupKV L a := by simp [lookupKV, h1]
      rw [e] at h
      rcases List.mem_cons.mp hm with hm' | hm'
      · have := congrArg Prod.fst hm'; simp at this; omega
      · exact ih hs'.2 h w hm'
    · subst h1
      have e : lookupKV ((a, b) :: L) a = some b := by simp [lookupKV]
      rw [e] at h; cases h
    · have e : lookupKV ((x, b) :: L) a = none := by
        have hn : ¬ x < a := by omega
        simp [lookupKV, hn, h1]
      rcases List.mem_cons.mp hm with hm' | hm'
      · have := congrArg Prod.fst hm'; simp at this; omega
      · have := hs'.1 (a, w) hm'; simp at this; omega

theorem contains_false_of_ne (l : List Int) (a : Int) (h : ∀ x ∈ l, x ≠ a) :
    l.contains a = false := by
  cases hc : l.contains a with
  | false => rfl
  | true =>
    obtain ⟨a', ha', hb⟩ := List.contains_iff_exists_mem_beq.mp hc
    exact absurd (beq_iff_eq.mp hb).symm (h a' ha')

/-- Keys of a sorted list are pairwise distinct under the builtin `compare` on `Int`. -/
theorem sorted_pairwise_compare (L : List (Int × V)) (hs : Sorted L) :
    List.Pairwise (fun a b : Int × V => ¬ compare a.1 b.1 = Ordering.eq) L := by
  have hs' : List.Pairwise (fun a b : Int × V => a.1 < b.1) L := hs
  exact hs'.imp (fun {x y} (h : x.1 < y.1) e => by simp at e; omega)

theorem lookupKV_eraseKV (L : List (Int × V)) (k : Int) (a : Int) (hs : Sorted L) :
    lookupKV (eraseKV L k) a = if a = k then none else lookupKV L a := by
  induction L with
  | nil => by_cases h : a = k <;> simp [eraseKV, lookupKV, h]
  | cons p L ih =>
    obtain ⟨x, b⟩ := p
    have hs' := sorted_cons.mp hs
    rcases (show x < k ∨ x = k ∨ k < x by omega) with hx | hx | hx
    · rw [show eraseKV ((x, b) :: L) k = (x, b) :: eraseKV L k by simp [eraseKV, hx]]
      rcases (show x < a ∨ a = x ∨ a < x by omega) with hxa | hxa | hxa
      · have e1 : lookupKV ((x, b) :: eraseKV L k) a = lookupKV (eraseKV L k) a := by
          simp [lookupKV, hxa]
        have e2 : lookupKV ((x, b) :: L) a = lookupKV L a := by simp [lookupKV, hxa]
        rw [e1, e2, ih hs'.2]
      · have hak : x ≠ k := by omega
        simp [lookupKV, hxa, hak]
      · have hna : ¬ x < a := by omega
        have hak : a ≠ k := by omega
        simp [lookupKV, hna, hxa, hak]
    · rw [show eraseKV ((x, b) :: L) k = L by simp [eraseKV, hx]]
      by_cases hak : a = k
      · rw [if_pos hak]
        apply lookupKV_none_of_gt
        intro y hy
        have := hs'.1 y hy; omega
      · rw [if_neg hak]
        rcases (show x < a ∨ a < x by omega) with hxa | hxa
        · simp [lookupKV, hxa]
        · have e1 : lookupKV L a = none := lookupKV_none_of_gt L a (fun y hy => by
            have := hs'.1 y hy; omega)
          have e2 : lookupKV ((x, b) :: L) a = none := by
            simp [lookupKV, show ¬ x < a by omega, hxa]
          rw [e1, e2]
    · rw [show eraseKV ((x, b) :: L) k = (x, b) :: L by simp [eraseKV, show ¬ x < k by omega, hx]]
      by_cases hak : a = k
      · rw [if_pos hak, hak]
        simp [lookupKV, show ¬ x < k by omega, hx]
      · rw [if_neg hak]

/-- A sorted list's `Std.TreeMap` (built by `ofList`, ordered by the builtin `compare` on `Int`)
    answers lookups exactly as `lookupKV` does. -/
theorem std_get_ofList (L : List (Int × V)) (a : Int) (hs : Sorted L) :
    (Std.TreeMap.ofList L compare)[a]? = lookupKV L a := by
  cases hk : lookupKV L a with
  | some v =>
    exact Std.TreeMap.getElem?_ofList_of_mem (by simp) (sorted_pairwise_compare L hs)
      (lookupKV_some_mem L a v hs hk)
  | none =>
    apply Std.TreeMap.getElem?_ofList_of_contains_eq_false
    apply contains_false_of_ne
    intro x hx e
    obtain ⟨p, hp, hpx⟩ := List.mem_map.mp hx
    have hp' : (a, p.2) = p := Prod.ext (by simp [hpx, e]) rfl
    exact lookupKV_none_not_mem L a hs hk p.2 (hp' ▸ hp)

theorem std_insert_ofList (L : List (Int × V)) (k : Int) (v : V) (a : Int) (hs : Sorted L) :
    (Std.TreeMap.ofList (insertKV L k v) compare)[a]? =
      if a = k then some v else (Std.TreeMap.ofList L compare)[a]? := by
  rw [std_get_ofList _ _ (insertKV_sorted L k v hs), std_get_ofList _ _ hs,
    lookupKV_insertKV L k v a hs]

theorem std_erase_ofList (L : List (Int × V)) (k : Int) (a : Int) (hs : Sorted L) :
    (Std.TreeMap.ofList (eraseKV L k) compare)[a]? =
      if a = k then none else (Std.TreeMap.ofList L compare)[a]? := by
  rw [std_get_ofList _ _ (eraseKV_sorted L k hs), std_get_ofList _ _ hs,
    lookupKV_eraseKV L k a hs]

/-! ## Main theorems: the tree operations against `Std.TreeMap` -/

/-- `treeFind` answers as `Std.TreeMap` `get?` does on the tree's entries. -/
theorem tree_get_std (n : TNode V) (k : Int) (hs : Sorted (ino n)) :
    tFind n k = (Std.TreeMap.ofList (ino n) compare)[k]? := by
  rw [tFind_eq n k hs, std_get_ofList _ _ hs]

/-- `treeInsert` then `get?` is `Std.TreeMap.insert` then `get?`, and its entries stay sorted. -/
theorem tree_insert_std (n : TNode V) (k : Int) (v : V) (a : Int) (hs : Sorted (ino n)) :
    Sorted (ino (tIns n k v)) ∧
    (Std.TreeMap.ofList (ino (tIns n k v)) compare)[a]? =
      if a = k then some v else (Std.TreeMap.ofList (ino n) compare)[a]? := by
  refine ⟨?_, ?_⟩
  · rw [tIns_ino n k v hs]; exact insertKV_sorted _ k v hs
  · rw [tIns_ino n k v hs, std_insert_ofList _ k v a hs]

/-- `treeErase` then `get?` is `Std.TreeMap.erase` then `get?`, and its entries stay sorted. -/
theorem tree_erase_std (n : TNode V) (k : Int) (a : Int) (hs : Sorted (ino n)) :
    Sorted (ino (tErase n k)) ∧
    (Std.TreeMap.ofList (ino (tErase n k)) compare)[a]? =
      if a = k then none else (Std.TreeMap.ofList (ino n) compare)[a]? := by
  refine ⟨?_, ?_⟩
  · rw [tErase_ino n k hs]; exact eraseKV_sorted _ k hs
  · rw [tErase_ino n k hs, std_erase_ofList _ k a hs]

end Correctness.Runtime.TSTreeMap
