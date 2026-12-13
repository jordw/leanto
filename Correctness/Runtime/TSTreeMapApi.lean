import Correctness.Runtime.TSTreeMap

/-!
# `runtime/ts/runtime.ts`: the rest of the ordered-map API equals Lean's (M4, TreeMap, part 2)

`TSTreeMap.lean` proves `treeInsert`, `treeErase` and `treeFind` against the in-order
sequence `ino` of the tree. This file adds the functions that use them, over the same model
(`TNode`, `ino`, `tMk`), host clauses H1–H3 unchanged:

* `treeBuild`: `tBuild_ino`, the in-order sequence of the built tree is the slice of the entries.
* the `size` field: every node the runtime builds has `size = 1 + size left + size right`
  (`SizeOk`, preserved by `tMk`, `tBal`, `tIns`, `tEraseMin`, `tErase`, `tBuild`), so the
  `TreeMap.size` getter, `root?.size ?? 0`, is the length of `ino` (`size_eq_length`).
* `treeWalk` (the visitor, with its accumulator as the state), so `treeMapToList`,
  `treeMapKeys`, `treeMapValues`, `treeMapFoldl` and `treeSetFoldl` are `ino` and its folds.
* `treeMapAll`, `treeMapAny`, `treeSetAll`, `treeSetAny`, `treeMapMinKey`, `treeMapMaxKey`,
  `treeMapHas`, `treeMapGetD`, `treeMapGet`.
* `treeMapFilter`, `treeSetFilter` (through `treeFromSorted`/`treeBuild`).
* `treeMapOf`, `treeSetOf`: the insert loop is `Std.TreeMap.ofList` (a later pair for a
  key replaces an earlier one), on `get?`.

Host clauses used beyond TSTreeMap's: `Array.prototype.filter`, `every`, `some` call the
callback on each element in index order and return the kept elements / the conjunction /
the disjunction (ECMA-262), modelled as `List.filter`, `List.all`, `List.any` (all callbacks
are pure); `for (const [k, v] of entries)` visits the entries in order.
-/

namespace Correctness.Runtime.TSTreeMap

variable {V : Type}

/-! ## The `size` field -/

/-- Every node's `size` field is `1 +` the sizes of its children, as `treeMk` computes it. -/
def SizeOk : TNode V → Prop
  | .nil => True
  | .node l _ _ r _ s => SizeOk l ∧ SizeOk r ∧ s = 1 + tSz l + tSz r

theorem sizeOk_mk (k : Int) (v : V) (l r : TNode V) (hl : SizeOk l) (hr : SizeOk r) :
    SizeOk (tMk k v l r) := by
  simp [tMk, SizeOk, tSz, hl, hr]

theorem sizeOk_bal (k : Int) (v : V) (l r : TNode V) (hl : SizeOk l) (hr : SizeOk r) :
    SizeOk (tBal k v l r) := by
  unfold tBal
  split
  · split
    · exact sizeOk_mk _ _ _ _ hl hr
    · rename_i ll lk lv lr lh ls
      obtain ⟨hll, hlr, _⟩ := hl
      split
      · exact sizeOk_mk _ _ _ _ hll (sizeOk_mk _ _ _ _ hlr hr)
      · split
        · exact sizeOk_mk _ _ _ _ hll (sizeOk_mk _ _ _ _ hlr hr)
        · rename_i lrl lrk lrv lrr lrh lrs
          obtain ⟨h1, h2, _⟩ := hlr
          exact sizeOk_mk _ _ _ _ (sizeOk_mk _ _ _ _ hll h1) (sizeOk_mk _ _ _ _ h2 hr)
  · split
    · split
      · exact sizeOk_mk _ _ _ _ hl hr
      · rename_i rl rk rv rr rh rs
        obtain ⟨hrl, hrr, _⟩ := hr
        split
        · exact sizeOk_mk _ _ _ _ (sizeOk_mk _ _ _ _ hl hrl) hrr
        · split
          · exact sizeOk_mk _ _ _ _ (sizeOk_mk _ _ _ _ hl hrl) hrr
          · rename_i rll rlk rlv rlr rlh rls
            obtain ⟨h1, h2, _⟩ := hrl
            exact sizeOk_mk _ _ _ _ (sizeOk_mk _ _ _ _ hl h1) (sizeOk_mk _ _ _ _ h2 hrr)
    · exact sizeOk_mk _ _ _ _ hl hr

theorem sizeOk_ins (n : TNode V) (k : Int) (v : V) (h : SizeOk n) : SizeOk (tIns n k v) := by
  induction n with
  | nil => exact sizeOk_mk _ _ _ _ trivial trivial
  | node l key val r ht s ihl ihr =>
    obtain ⟨hl, hr, _⟩ := h
    simp only [tIns]
    split
    · exact sizeOk_bal _ _ _ _ (ihl hl) hr
    · split
      · exact sizeOk_bal _ _ _ _ hl (ihr hr)
      · exact sizeOk_mk _ _ _ _ hl hr

theorem sizeOk_eraseMin (n : TNode V) (h : SizeOk n) : SizeOk (tEraseMin n) := by
  induction n with
  | nil => trivial
  | node l key val r ht s ihl ihr =>
    obtain ⟨hl, hr, _⟩ := h
    simp only [tEraseMin]
    split
    · exact hr
    · exact sizeOk_bal _ _ _ _ (ihl hl) hr

theorem sizeOk_erase (n : TNode V) (k : Int) (h : SizeOk n) : SizeOk (tErase n k) := by
  induction n with
  | nil => simp [tErase, SizeOk]
  | node l key val r ht s ihl ihr =>
    have h0 := h
    obtain ⟨hl, hr, hs⟩ := h
    simp only [tErase]
    split
    · split
      · exact h0
      · exact sizeOk_bal _ _ _ _ (ihl hl) hr
    · split
      · split
        · exact h0
        · exact sizeOk_bal _ _ _ _ hl (ihr hr)
      · split
        · exact hr
        · exact hl
        · split
          · exact hl
          · exact sizeOk_bal _ _ _ _ hl (sizeOk_eraseMin r hr)

theorem sizeOk_build [Inhabited V] (es : List (Int × V)) (lo hi : Nat) :
    SizeOk (tBuild es lo hi) := by
  induction lo, hi using tBuild.induct (es := es) with
  | case1 lo hi h => rw [tBuild, if_pos h]; trivial
  | case2 lo hi h ihl ihr =>
    rw [tBuild, if_neg h]
    exact sizeOk_mk _ _ _ _ ihl ihr

/-- The `size` getter (`root?.size ?? 0`) is the number of entries. -/
theorem size_eq_length : ∀ (n : TNode V), SizeOk n → tSz n = (ino n).length
  | .nil, _ => by simp [tSz, ino]
  | .node l k v r h s, ⟨hl, hr, hs⟩ => by
    rw [ino_node]
    simp only [tSz, List.length_append, List.length_cons]
    rw [hs, ← size_eq_length l hl, ← size_eq_length r hr]
    simp only [tSz]; omega

/-! ## `treeBuild` -/

theorem tBuild_ino [Inhabited V] (es : List (Int × V)) (lo hi : Nat) (hh : hi ≤ es.length) :
    ino (tBuild es lo hi) = (es.drop lo).take (hi - lo) := by
  induction lo, hi using tBuild.induct (es := es) with
  | case1 lo hi h =>
    rw [tBuild, if_pos h]
    simp [ino]
    omega
  | case2 lo hi h ihl ihr =>
    rw [tBuild, if_neg h, tMk_ino]
    have hm1 : (lo + hi) / 2 < hi := by omega
    have hm2 : lo ≤ (lo + hi) / 2 := by omega
    rw [ihl (by omega), ihr hh]
    have hlen : (lo + hi) / 2 < es.length := by omega
    have e1 : hi - lo = ((lo + hi) / 2 - lo) + ((hi - (lo + hi) / 2 - 1) + 1) := by omega
    rw [e1, List.take_add, List.drop_drop, getElem!_pos es _ hlen]
    have e2 : lo + ((lo + hi) / 2 - lo) = (lo + hi) / 2 := by omega
    rw [e2, List.drop_eq_getElem_cons hlen, List.take_succ_cons]
    have e3 : hi - ((lo + hi) / 2 + 1) = hi - (lo + hi) / 2 - 1 := by omega
    rw [e3]

/-! ## `treeWalk` and the functions built on it -/

/- source: runtime/ts/runtime.ts
function treeWalk<K, V>(n: TreeNode<K, V> | null, visit: (n: TreeNode<K, V>) => void): void {
  if (n === null) return;
  treeWalk(n.left, visit);
  visit(n);
  treeWalk(n.right, visit);
}
-/
/-- `treeWalk` with the visitor's effect on the surrounding variables as a state `σ` (an
`out.push(...)` or an `acc = f(acc, ...)`): a visitor reads only `n.key` and `n.value`. -/
def walk {σ : Type} (f : Int → V → σ → σ) : TNode V → σ → σ
  | .nil, s => s
  | .node l k v r _ _, s => walk f r (f k v (walk f l s))

theorem walk_ino {σ : Type} (f : Int → V → σ → σ) : ∀ (n : TNode V) (s : σ),
    walk f n s = (ino n).foldl (fun s e => f e.1 e.2 s) s
  | .nil, s => by simp [walk, ino]
  | .node l k v r h sz, s => by
    rw [ino_node, List.foldl_append, List.foldl_cons, ← walk_ino f l s, ← walk_ino f r]
    rfl

/- source: runtime/ts/runtime.ts
export function treeMapToList<K, V>(m: TreeMap<K, V>): (readonly [K, V])[] {
  const out: (readonly [K, V])[] = [];
  treeWalk(m.root, (n) => { out.push([n.key, n.value] as const); });
  return out;
}
-/
def treeMapToList (n : TNode V) : List (Int × V) := walk (fun k v out => out ++ [(k, v)]) n []

/- source: runtime/ts/runtime.ts
export function treeMapKeys<K, V>(m: TreeMap<K, V>): K[] {
  const out: K[] = [];
  treeWalk(m.root, (n) => { out.push(n.key); });
  return out;
}
-/
def treeMapKeys (n : TNode V) : List Int := walk (fun k _ out => out ++ [k]) n []

/- source: runtime/ts/runtime.ts
export function treeMapValues<K, V>(m: TreeMap<K, V>): V[] {
  const out: V[] = [];
  treeWalk(m.root, (n) => { out.push(n.value); });
  return out;
}
-/
def treeMapValues (n : TNode V) : List V := walk (fun _ v out => out ++ [v]) n []

/- source: runtime/ts/runtime.ts
export function treeMapFoldl<K, V, D>(f: (acc: D, k: K, v: V) => D, init: D, m: TreeMap<K, V>): D {
  let acc = init;
  treeWalk(m.root, (n) => { acc = f(acc, n.key, n.value); });
  return acc;
}
-/
def treeMapFoldl {D : Type} (f : D → Int → V → D) (init : D) (n : TNode V) : D :=
  walk (fun k v acc => f acc k v) n init

/- source: runtime/ts/runtime.ts
export function treeSetFoldl<K, D>(f: (acc: D, k: K) => D, init: D, m: TreeMap<K, undefined>): D {
  let acc = init;
  treeWalk(m.root, (n) => { acc = f(acc, n.key); });
  return acc;
}
-/
def treeSetFoldl {D : Type} (f : D → Int → D) (init : D) (n : TNode V) : D :=
  walk (fun k _ acc => f acc k) n init

/-- The entries `treeMapToList` returns are the in-order sequence (so `Std.TreeMap.toList`'s
order: increasing keys). -/
theorem treeMapToList_eq (n : TNode V) : treeMapToList n = ino n := by
  unfold treeMapToList
  rw [walk_ino]
  have : ∀ (L : List (Int × V)) (acc : List (Int × V)),
      L.foldl (fun out e => out ++ [(e.1, e.2)]) acc = acc ++ L := by
    intro L; induction L with
    | nil => simp
    | cons x xs ih => intro acc; simp [ih]
  simpa using this (ino n) []

theorem treeMapKeys_eq (n : TNode V) : treeMapKeys n = (ino n).map Prod.fst := by
  unfold treeMapKeys
  rw [walk_ino]
  have : ∀ (L : List (Int × V)) (acc : List Int),
      L.foldl (fun out e => out ++ [e.1]) acc = acc ++ L.map Prod.fst := by
    intro L; induction L with
    | nil => simp
    | cons x xs ih => intro acc; simp [ih]
  simpa using this (ino n) []

theorem treeMapValues_eq (n : TNode V) : treeMapValues n = (ino n).map Prod.snd := by
  unfold treeMapValues
  rw [walk_ino]
  have : ∀ (L : List (Int × V)) (acc : List V),
      L.foldl (fun out e => out ++ [e.2]) acc = acc ++ L.map Prod.snd := by
    intro L; induction L with
    | nil => simp
    | cons x xs ih => intro acc; simp [ih]
  simpa using this (ino n) []

theorem treeMapFoldl_eq {D : Type} (f : D → Int → V → D) (init : D) (n : TNode V) :
    treeMapFoldl f init n = (ino n).foldl (fun acc e => f acc e.1 e.2) init := by
  unfold treeMapFoldl; rw [walk_ino]

theorem treeSetFoldl_eq {D : Type} (f : D → Int → D) (init : D) (n : TNode V) :
    treeSetFoldl f init n = (ino n).foldl (fun acc e => f acc e.1) init := by
  unfold treeSetFoldl; rw [walk_ino]

/-! ## Against `Std.TreeMap`: the entry list -/

theorem sorted_mem_iff_lookup (L : List (Int × V)) (hs : Sorted L) (a : Int) (v : V) :
    (a, v) ∈ L ↔ lookupKV L a = some v := by
  constructor
  · intro hm
    have h1 := std_get_ofList L a hs
    rw [← h1]
    exact Std.TreeMap.getElem?_ofList_of_mem (by simp) (sorted_pairwise_compare L hs) hm
  · exact lookupKV_some_mem L a v hs

/-- For a sorted list `L`, `(Std.TreeMap.ofList L compare).toList` is `L`: both are strictly
increasing by key and have the same entries. -/
theorem std_toList_ofList (L : List (Int × V)) (hs : Sorted L) :
    (Std.TreeMap.ofList L compare).toList = L := by
  have hmem : ∀ p : Int × V, p ∈ (Std.TreeMap.ofList L compare).toList ↔ p ∈ L := by
    intro p
    obtain ⟨a, v⟩ := p
    rw [Std.TreeMap.mem_toList_iff_getElem?_eq_some, std_get_ofList L a hs,
      sorted_mem_iff_lookup L hs]
  have hp1 : (Std.TreeMap.ofList L compare).toList.Pairwise (fun a b => a.1 < b.1) := by
    have := Std.TreeMap.ordered_keys_toList (t := Std.TreeMap.ofList L compare)
    exact this.imp (fun {x y} h => Int.compare_eq_lt.mp h)
  have hs' : L.Pairwise (fun a b => a.1 < b.1) := hs
  have nd1 : (Std.TreeMap.ofList L compare).toList.Nodup :=
    hp1.imp (fun {x y} (h : x.1 < y.1) e => by rw [e] at h; omega)
  have nd2 : L.Nodup := hs'.imp (fun {x y} (h : x.1 < y.1) e => by rw [e] at h; omega)
  have hperm := (List.perm_ext_iff_of_nodup nd1 nd2).mpr hmem
  exact List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => by omega) hp1 hs' hperm

theorem tree_toList_std (n : TNode V) (hs : Sorted (ino n)) :
    treeMapToList n = (Std.TreeMap.ofList (ino n) compare).toList := by
  rw [treeMapToList_eq, std_toList_ofList _ hs]

theorem tree_keys_std (n : TNode V) (hs : Sorted (ino n)) :
    treeMapKeys n = (Std.TreeMap.ofList (ino n) compare).keys := by
  rw [treeMapKeys_eq, ← Std.TreeMap.map_fst_toList_eq_keys, std_toList_ofList _ hs]

theorem tree_foldl_std {D : Type} (f : D → Int → V → D) (init : D) (n : TNode V)
    (hs : Sorted (ino n)) :
    treeMapFoldl f init n = (Std.TreeMap.ofList (ino n) compare).foldl f init := by
  rw [treeMapFoldl_eq, Std.TreeMap.foldl_eq_foldl_toList, std_toList_ofList _ hs]

theorem tree_size_std (n : TNode V) (hs : Sorted (ino n)) (hz : SizeOk n) :
    tSz n = (Std.TreeMap.ofList (ino n) compare).size := by
  rw [size_eq_length n hz, ← Std.TreeMap.length_toList, std_toList_ofList _ hs]

/-! ## `has`, `get`, `getD`, `any`, `all`, `minKey`, `maxKey` -/

/- source: runtime/ts/runtime.ts
export function treeMapGet<K, V>(m: TreeMap<K, V>, k: K): V | null {
  const n = treeFind(m.root, k, m.cmp);
  return n === null ? null : n.value;
}
-/
/-- `treeMapGet`: `tFind` already returns the node's value (`none` for `null`); a value
that is itself `null` is refused by design (docs/design.md §3.3.1). -/
def treeMapGet (n : TNode V) (k : Int) : Option V := tFind n k

/- source: runtime/ts/runtime.ts
export function treeMapGetD<K, V>(m: TreeMap<K, V>, k: K, d: V): V {
  const n = treeFind(m.root, k, m.cmp);
  return n === null ? d : n.value;
}
-/
def treeMapGetD (n : TNode V) (k : Int) (d : V) : V :=
  match tFind n k with
  | none => d
  | some v => v

/- source: runtime/ts/runtime.ts
export function treeMapHas<K, V>(m: TreeMap<K, V>, k: K): boolean {
  return treeFind(m.root, k, m.cmp) !== null;
}
-/
def treeMapHas (n : TNode V) (k : Int) : Bool := (tFind n k).isSome

theorem treeMapGet_std (n : TNode V) (k : Int) (hs : Sorted (ino n)) :
    treeMapGet n k = (Std.TreeMap.ofList (ino n) compare)[k]? := tree_get_std n k hs

theorem treeMapGetD_std (n : TNode V) (k : Int) (d : V) (hs : Sorted (ino n)) :
    treeMapGetD n k d = (Std.TreeMap.ofList (ino n) compare).getD k d := by
  rw [Std.TreeMap.getD_eq_getD_getElem?, ← tree_get_std n k hs]
  unfold treeMapGetD
  cases tFind n k <;> rfl

theorem treeMapHas_std (n : TNode V) (k : Int) (hs : Sorted (ino n)) :
    treeMapHas n k = (Std.TreeMap.ofList (ino n) compare).contains k := by
  rw [Std.TreeMap.contains_eq_isSome_getElem?, ← tree_get_std n k hs]
  rfl

/- source: runtime/ts/runtime.ts
export function treeMapAll<K, V>(m: TreeMap<K, V>, f: (k: K, v: V) => boolean): boolean {
  return treeMapToList(m).every(([k, v]) => f(k, v));
}
-/
def treeMapAll (n : TNode V) (f : Int → V → Bool) : Bool :=
  (treeMapToList n).all (fun e => f e.1 e.2)

/- source: runtime/ts/runtime.ts
export function treeMapAny<K, V>(m: TreeMap<K, V>, f: (k: K, v: V) => boolean): boolean {
  return treeMapToList(m).some(([k, v]) => f(k, v));
}
-/
def treeMapAny (n : TNode V) (f : Int → V → Bool) : Bool :=
  (treeMapToList n).any (fun e => f e.1 e.2)

/- source: runtime/ts/runtime.ts
export function treeSetAll<K>(m: TreeMap<K, undefined>, f: (k: K) => boolean): boolean {
  return treeMapKeys(m).every((k) => f(k));
}
-/
def treeSetAll (n : TNode V) (f : Int → Bool) : Bool := (treeMapKeys n).all f

/- source: runtime/ts/runtime.ts
export function treeSetAny<K>(m: TreeMap<K, undefined>, f: (k: K) => boolean): boolean {
  return treeMapKeys(m).some((k) => f(k));
}
-/
def treeSetAny (n : TNode V) (f : Int → Bool) : Bool := (treeMapKeys n).any f

/-- `Std.TreeMap.all`/`any` are `inner.all`/`inner.any`, folds Std states no lemma for
against `toList`. The evaluator (`Leanto/IR/EvalPrim.lean`, `tmap .all`/`.any`) reads them
as the conjunction/disjunction over `toList`, so that is what is proved here. -/
theorem treeMapAll_toList (n : TNode V) (f : Int → V → Bool) (hs : Sorted (ino n)) :
    treeMapAll n f = (Std.TreeMap.ofList (ino n) compare).toList.all (fun e => f e.1 e.2) := by
  unfold treeMapAll; rw [treeMapToList_eq, std_toList_ofList _ hs]

theorem treeMapAny_toList (n : TNode V) (f : Int → V → Bool) (hs : Sorted (ino n)) :
    treeMapAny n f = (Std.TreeMap.ofList (ino n) compare).toList.any (fun e => f e.1 e.2) := by
  unfold treeMapAny; rw [treeMapToList_eq, std_toList_ofList _ hs]

theorem treeSetAll_keys (n : TNode V) (f : Int → Bool) (hs : Sorted (ino n)) :
    treeSetAll n f = (Std.TreeMap.ofList (ino n) compare).keys.all f := by
  unfold treeSetAll; rw [tree_keys_std n hs]

theorem treeSetAny_keys (n : TNode V) (f : Int → Bool) (hs : Sorted (ino n)) :
    treeSetAny n f = (Std.TreeMap.ofList (ino n) compare).keys.any f := by
  unfold treeSetAny; rw [tree_keys_std n hs]

/- source: runtime/ts/runtime.ts
export function treeMapMinKey<K, V>(m: TreeMap<K, V>): K | null {
  if (m.root === null) return null;
  let n = m.root;
  while (n.left !== null) n = n.left;
  return n.key;
}
-/
/-- The key of the leftmost node (`tMinKV`'s loop), `none` for the empty map. -/
def treeMapMinKey (n : TNode V) : Option Int := (tMinKV n).map Prod.fst

/- source: runtime/ts/runtime.ts
export function treeMapMaxKey<K, V>(m: TreeMap<K, V>): K | null {
  if (m.root === null) return null;
  let n = m.root;
  while (n.right !== null) n = n.right;
  return n.key;
}
-/
/-- The rightmost node's entry. -/
def tMaxKV : TNode V → Option (Int × V)
  | .nil => none
  | .node _ k v .nil _ _ => some (k, v)
  | .node _ _ _ r _ _ => tMaxKV r

def treeMapMaxKey (n : TNode V) : Option Int := (tMaxKV n).map Prod.fst

theorem tMinKV_head : ∀ (n : TNode V), tMinKV n = (ino n).head?
  | .nil => by simp [tMinKV, ino]
  | .node .nil k v r _ _ => by simp [tMinKV, ino]
  | .node (.node ll lk lv lr lh ls) k v r h s => by
    have ih := tMinKV_head (.node ll lk lv lr lh ls)
    simp only [tMinKV]
    rw [ih, ino_node]
    simp only [ino]
    rw [List.append_assoc, List.head?_append]
    simp [ino]

theorem getLast?_append_cons {α : Type} (a : List α) (x : α) (b : List α) :
    (a ++ x :: b).getLast? = (x :: b).getLast? := by
  rw [List.getLast?_append]
  cases b <;> simp [List.getLast?_cons]

theorem tMaxKV_last : ∀ (n : TNode V), tMaxKV n = (ino n).getLast?
  | .nil => by simp [tMaxKV, ino]
  | .node l k v .nil _ _ => by simp [tMaxKV, ino]
  | .node l k v (.node rl rk rv rr rh rs) h s => by
    have ih := tMaxKV_last (.node rl rk rv rr rh rs)
    simp only [tMaxKV]
    rw [ih]
    have hne : ino (TNode.node rl rk rv rr rh rs) ≠ [] := by simp [ino]
    rw [ino_node l k v, getLast?_append_cons]
    rw [List.getLast?_cons]
    cases hg : (ino (TNode.node rl rk rv rr rh rs)).getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp hg) hne
    | some y => rfl

theorem treeMapMinKey_eq (n : TNode V) : treeMapMinKey n = ((ino n).map Prod.fst).head? := by
  unfold treeMapMinKey; rw [tMinKV_head, List.head?_map]

theorem treeMapMaxKey_eq (n : TNode V) : treeMapMaxKey n = ((ino n).map Prod.fst).getLast? := by
  unfold treeMapMaxKey; rw [tMaxKV_last, List.getLast?_map]

theorem treeMapMinKey_std (n : TNode V) (hs : Sorted (ino n)) :
    treeMapMinKey n = (Std.TreeMap.ofList (ino n) compare).minKey? := by
  rw [treeMapMinKey_eq, Std.TreeMap.minKey?_eq_head?_keys, ← Std.TreeMap.map_fst_toList_eq_keys,
    std_toList_ofList _ hs]

theorem treeMapMaxKey_std (n : TNode V) (hs : Sorted (ino n)) :
    treeMapMaxKey n = (Std.TreeMap.ofList (ino n) compare).maxKey? := by
  rw [treeMapMaxKey_eq, Std.TreeMap.maxKey?_eq_getLast?_keys, ← Std.TreeMap.map_fst_toList_eq_keys,
    std_toList_ofList _ hs]

/-! ## `treeFromSorted`, `treeMapFilter`, `treeSetFilter` -/

/- source: runtime/ts/runtime.ts
function treeFromSorted<K, V>(es: (readonly [K, V])[], cmp: (a: K, b: K) => number): TreeMap<K, V> {
  return new TreeMap(treeBuild(es, 0, es.length), cmp);
}
-/
def treeFromSorted [Inhabited V] (es : List (Int × V)) : TNode V := tBuild es 0 es.length

/- source: runtime/ts/runtime.ts
export function treeMapFilter<K, V>(f: (k: K, v: V) => boolean, m: TreeMap<K, V>): TreeMap<K, V> {
  return treeFromSorted(treeMapToList(m).filter(([k, v]) => f(k, v)), m.cmp);
}
-/
def treeMapFilter [Inhabited V] (f : Int → V → Bool) (n : TNode V) : TNode V :=
  treeFromSorted ((treeMapToList n).filter (fun e => f e.1 e.2))

/- source: runtime/ts/runtime.ts
export function treeSetFilter<K>(f: (k: K) => boolean, m: TreeMap<K, undefined>): TreeMap<K, undefined> {
  return treeFromSorted(treeMapToList(m).filter(([k]) => f(k)), m.cmp);
}
-/
def treeSetFilter [Inhabited V] (f : Int → Bool) (n : TNode V) : TNode V :=
  treeFromSorted ((treeMapToList n).filter (fun e => f e.1))

theorem treeFromSorted_ino [Inhabited V] (es : List (Int × V)) : ino (treeFromSorted es) = es := by
  unfold treeFromSorted; rw [tBuild_ino es 0 es.length (Nat.le_refl _)]; simp

theorem treeFromSorted_sizeOk [Inhabited V] (es : List (Int × V)) : SizeOk (treeFromSorted es) :=
  sizeOk_build es 0 es.length

theorem sorted_filter (L : List (Int × V)) (p : Int × V → Bool) (hs : Sorted L) :
    Sorted (L.filter p) := List.Pairwise.sublist (List.filter_sublist) hs

theorem treeMapFilter_ino [Inhabited V] (f : Int → V → Bool) (n : TNode V) :
    ino (treeMapFilter f n) = (ino n).filter (fun e => f e.1 e.2) := by
  unfold treeMapFilter; rw [treeFromSorted_ino, treeMapToList_eq]

theorem treeSetFilter_ino [Inhabited V] (f : Int → Bool) (n : TNode V) :
    ino (treeSetFilter f n) = (ino n).filter (fun e => f e.1) := by
  unfold treeSetFilter; rw [treeFromSorted_ino, treeMapToList_eq]

/-- `treeMapFilter` is `Std.TreeMap.filter` on the entry list, and its result is sorted and
has a correct `size` field. -/
theorem treeMapFilter_std [Inhabited V] (f : Int → V → Bool) (n : TNode V) (hs : Sorted (ino n)) :
    Sorted (ino (treeMapFilter f n)) ∧ SizeOk (treeMapFilter f n) ∧
    (Std.TreeMap.ofList (ino (treeMapFilter f n)) compare).toList
      = ((Std.TreeMap.ofList (ino n) compare).filter f).toList := by
  refine ⟨?_, treeFromSorted_sizeOk _, ?_⟩
  · rw [treeMapFilter_ino]; exact sorted_filter _ _ hs
  · rw [Std.TreeMap.toList_filter, std_toList_ofList _ hs,
      std_toList_ofList _ (by rw [treeMapFilter_ino]; exact sorted_filter _ _ hs),
      treeMapFilter_ino]

/-! ## `treeMapOf`, `treeSetOf` -/

/-- The `for (const [k, v] of entries) m = treeMapInsert(m, k, v)` loop. -/
def ofLoop : List (Int × V) → TNode V → TNode V
  | [], m => m
  | (k, v) :: es, m => ofLoop es (tIns m k v)

/- source: runtime/ts/runtime.ts
export function treeMapOf<K, V>(entries: Iterable<readonly [K, V]>, _kind?: string): TreeMap<K, V> {
  let m = treeMapEmpty<K, V>();
  for (const [k, v] of entries) m = treeMapInsert(m, k, v);
  return m;
}
-/
def treeMapOf (es : List (Int × V)) : TNode V := ofLoop es .nil

/-- Loop invariant: the tree agrees with a `Std.TreeMap` `tm` on every key; after inserting
the entries into both, they still do, the tree stays sorted and its size fields stay right. -/
theorem ofLoop_std (es : List (Int × V)) :
    ∀ (m : TNode V) (tm : Std.TreeMap Int V compare), Sorted (ino m) → SizeOk m →
      (∀ a, tm[a]? = lookupKV (ino m) a) →
      Sorted (ino (ofLoop es m)) ∧ SizeOk (ofLoop es m) ∧
      ∀ a, (tm.insertMany es)[a]? = lookupKV (ino (ofLoop es m)) a := by
  induction es with
  | nil =>
    intro m tm hs hz h
    refine ⟨hs, hz, fun a => ?_⟩
    simp only [ofLoop]
    simpa using h a
  | cons e es ih =>
    obtain ⟨k, v⟩ := e
    intro m tm hs hz h
    have hs' : Sorted (ino (tIns m k v)) := by
      rw [tIns_ino m k v hs]; exact insertKV_sorted _ k v hs
    have hz' := sizeOk_ins m k v hz
    have h' : ∀ a, (tm.insert k v)[a]? = lookupKV (ino (tIns m k v)) a := by
      intro a
      rw [Std.TreeMap.getElem?_insert, tIns_ino m k v hs, lookupKV_insertKV _ k v a hs, h a]
      by_cases hka : a = k
      · subst hka; simp
      · have : compare k a ≠ .eq := fun e => hka (Int.compare_eq_eq.mp e).symm
        simp [this, hka]
    obtain ⟨r1, r2, r3⟩ := ih (tIns m k v) (tm.insert k v) hs' hz' h'
    refine ⟨r1, r2, fun a => ?_⟩
    rw [Std.TreeMap.insertMany_cons]
    exact r3 a

/-- `treeMapOf` is `Std.TreeMap.ofList` (a later pair for a key replaces an earlier one):
the tree is sorted, its size field is right, and it answers `get?` as Std's does. -/
theorem treeMapOf_std (es : List (Int × V)) :
    Sorted (ino (treeMapOf es)) ∧ SizeOk (treeMapOf es) ∧
    ∀ a, (Std.TreeMap.ofList es compare)[a]? = lookupKV (ino (treeMapOf es)) a := by
  have := ofLoop_std es (.nil : TNode V) (∅ : Std.TreeMap Int V compare)
    (by simp [ino, Sorted]) trivial (by intro a; simp [ino, lookupKV])
  exact this

end Correctness.Runtime.TSTreeMap
