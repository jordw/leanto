import Correctness.Runtime.TSTreeMapApi

/-!
# Rust runtime: `TreeMap` (an AVL tree) equals `Std.TreeMap` on `Int` keys (link 4, proofs-0.8)

`rt.rs`'s `TreeMap<K, V>` is a persistent AVL tree. Its algorithm is the one of the TypeScript
runtime's `TreeMap` (`TSTreeMap.lean`, `TSTreeMapApi.lean`): the same `treeBalance` rotations, the
same insert, erase and build. This file transcribes the Rust functions over the same node type
(`TNode`, whose fields are the Rust `TreeNode`'s), proves each equal to the TypeScript model's
function (or, for `erase`, to have the same in-order entries), and so reuses that model's
theorems against `Std.TreeMap`.

* A `TreeLink` (`Option<Arc<TreeNode>>`) is a `TNode`: `None` is `.nil`.
* The `expect(...)` calls of `tree_balance` are `none` arms; `rBalance_eq` shows they are never
  taken (a left-heavy node has a left child, since its height is above 1).
* `rBalance`, `rInsert`, `rErase` return `Option` for that reason; the theorems say `= some _`.
* Rotations keep the in-order entries whatever the shape, so the balance invariant (the height
  difference) is not needed for the results; it is not stated or proved, only speed depends on it.

Host model (trusted, as `-- model:`):
* `K = Int`. The runtime's `Nat`, `Int` and fixed-width unsigned keys compare as the integers
  they stand for, and `Ord::cmp` on them is Lean's `compare`. Keys of type `String`, `char`,
  `bool` are **not covered** (their `Ord` is std's, claimed equal to Lean's in a comment of `rt.rs`).
* `height: u32` and `size: usize` are natural numbers: neither overflows (a tree of `2^64`
  nodes does not fit in memory; the height is at most `1.45 log2 n`).
* `Arc` sharing and `clone()` are identities on values.
-/

namespace Correctness.Runtime.RustTree
open Correctness.Runtime.TSTreeMap

variable {V : Type}

/-! ## The nodes -/

/- source: runtime/rs/rt.rs
fn tree_height<K, V>(t: &TreeLink<K, V>) -> u32 {
    t.as_ref().map_or(0, |n| n.height)
}
-/
def rH : TNode V → Nat
  | .nil => 0
  | .node _ _ _ _ h _ => h

/- source: runtime/rs/rt.rs
fn tree_size<K, V>(t: &TreeLink<K, V>) -> usize {
    t.as_ref().map_or(0, |n| n.size)
}
-/
def rSz : TNode V → Nat
  | .nil => 0
  | .node _ _ _ _ _ s => s

theorem rH_eq : (rH : TNode V → Nat) = tH := by funext t; cases t <;> rfl
theorem rSz_eq : (rSz : TNode V → Nat) = tSz := by funext t; cases t <;> rfl

/- source: runtime/rs/rt.rs
fn tree_node<K, V>(key: K, value: V, left: TreeLink<K, V>, right: TreeLink<K, V>) -> TreeLink<K, V> {
    let height = 1 + tree_height(&left).max(tree_height(&right));
    let size = 1 + tree_size(&left) + tree_size(&right);
    Some(Arc::new(TreeNode { key, value, left, right, height, size }))
}
-/
def rNode (key : Int) (value : V) (left right : TNode V) : TNode V :=
  .node left key value right (1 + max (rH left) (rH right)) (1 + rSz left + rSz right)

theorem rNode_eq : (rNode : Int → V → TNode V → TNode V → TNode V) = tMk := by
  funext k v l r; simp [rNode, tMk, rH_eq, rSz_eq]

/- source: runtime/rs/rt.rs
fn tree_balance<K: Clone, V: Clone>(key: K, value: V, left: TreeLink<K, V>, right: TreeLink<K, V>) -> TreeLink<K, V> {
    let (hl, hr) = (tree_height(&left), tree_height(&right));
    if hl > hr + 1 {
        let l = left.expect("left-heavy node has a left child");
        if tree_height(&l.left) >= tree_height(&l.right) {
            return tree_node(l.key.clone(), l.value.clone(), l.left.clone(), tree_node(key, value, l.right.clone(), right));
        }
        let lr = l.right.clone().expect("left-right child");
        return tree_node(
            lr.key.clone(),
            lr.value.clone(),
            tree_node(l.key.clone(), l.value.clone(), l.left.clone(), lr.left.clone()),
            tree_node(key, value, lr.right.clone(), right),
        );
    }
    if hr > hl + 1 {
        let r = right.expect("right-heavy node has a right child");
        if tree_height(&r.right) >= tree_height(&r.left) {
            return tree_node(r.key.clone(), r.value.clone(), tree_node(key, value, left, r.left.clone()), r.right.clone());
        }
        let rl = r.left.clone().expect("right-left child");
        return tree_node(
            rl.key.clone(),
            rl.value.clone(),
            tree_node(key, value, left, rl.left.clone()),
            tree_node(r.key.clone(), r.value.clone(), rl.right.clone(), r.right.clone()),
        );
    }
    tree_node(key, value, left, right)
}
-/
def rBalance (key : Int) (value : V) (left right : TNode V) : Option (TNode V) :=
  if rH left > rH right + 1 then
    match left with
    | .nil => none
    | .node ll lk lv lr _ _ =>
      if rH ll ≥ rH lr then some (rNode lk lv ll (rNode key value lr right))
      else match lr with
        | .nil => none
        | .node lrl lrk lrv lrr _ _ =>
          some (rNode lrk lrv (rNode lk lv ll lrl) (rNode key value lrr right))
  else if rH right > rH left + 1 then
    match right with
    | .nil => none
    | .node rl rk rv rr _ _ =>
      if rH rr ≥ rH rl then some (rNode rk rv (rNode key value left rl) rr)
      else match rl with
        | .nil => none
        | .node rll rlk rlv rlr _ _ =>
          some (rNode rlk rlv (rNode key value left rll) (rNode rk rv rlr rr))
  else some (rNode key value left right)

/-- `tree_balance` never reaches an `expect`, and is `treeBalance` of the TypeScript model. -/
theorem rBalance_eq (key : Int) (value : V) (l r : TNode V) :
    rBalance key value l r = some (tBal key value l r) := by
  unfold rBalance tBal
  simp only [rH_eq, rNode_eq]
  split
  · rename_i h1
    cases l with
    | nil => simp [tH] at h1
    | node ll lk lv lr lh ls =>
      dsimp only
      split
      · rfl
      · rename_i h2
        cases lr with
        | nil => simp [tH] at h2
        | node lrl lrk lrv lrr _ _ => rfl
  · split
    · rename_i h1 h2
      cases r with
      | nil => simp [tH] at h2
      | node rl rk rv rr rh rs =>
        dsimp only
        split
        · rfl
        · rename_i h3
          cases rl with
          | nil => simp [tH] at h3
          | node rll rlk rlv rlr _ _ => rfl
    · rfl


/-! ## insert, erase, find -/

-- model: `k.cmp(&n.key)` on `Int` keys is Lean's `compare` (the runtime's `Nat`, `Int` and unsigned keys are integers).
/- source: runtime/rs/rt.rs
fn tree_insert<K: Ord + Clone, V: Clone>(t: &TreeLink<K, V>, k: K, v: V) -> TreeLink<K, V> {
    match t {
        None => tree_node(k, v, None, None),
        Some(n) => match k.cmp(&n.key) {
            std::cmp::Ordering::Less => tree_balance(n.key.clone(), n.value.clone(), tree_insert(&n.left, k, v), n.right.clone()),
            std::cmp::Ordering::Greater => tree_balance(n.key.clone(), n.value.clone(), n.left.clone(), tree_insert(&n.right, k, v)),
            std::cmp::Ordering::Equal => tree_node(k, v, n.left.clone(), n.right.clone()),
        },
    }
}
-/
def rInsert : TNode V → Int → V → Option (TNode V)
  | .nil, k, v => some (rNode k v .nil .nil)
  | .node l nk nv r _ _, k, v =>
    match compare k nk with
    | .lt => (rInsert l k v).bind (fun l' => rBalance nk nv l' r)
    | .gt => (rInsert r k v).bind (fun r' => rBalance nk nv l r')
    | .eq => some (rNode k v l r)

theorem cmp_lt (a b : Int) : compare a b = .lt ↔ treeCompareBig a b < 0 := by
  rw [treeCompareBig_neg_iff]; exact Int.compare_eq_lt
theorem cmp_gt (a b : Int) : compare a b = .gt ↔ 0 < treeCompareBig a b := by
  rw [treeCompareBig_pos_iff]; exact Int.compare_eq_gt
theorem cmp_eq (a b : Int) : compare a b = .eq ↔ treeCompareBig a b = 0 := by
  rw [treeCompareBig_eq_zero_iff]; exact Int.compare_eq_eq

theorem rInsert_eq (t : TNode V) (k : Int) (v : V) : rInsert t k v = some (tIns t k v) := by
  induction t with
  | nil => simp [rInsert, tIns, rNode_eq]
  | node l nk nv r h s ihl ihr =>
    simp only [rInsert, tIns]
    rcases h3 : compare k nk with _ | _ | _
    · have hc : treeCompareBig k nk < 0 := (cmp_lt _ _).1 h3
      simp [ihl, rBalance_eq, hc]
    · have hc : treeCompareBig k nk = 0 := (cmp_eq _ _).1 h3
      have h1 : ¬ treeCompareBig k nk < 0 := by omega
      have h2 : ¬ 0 < treeCompareBig k nk := by omega
      simp [h1, h2, rNode_eq]
    · have hc : 0 < treeCompareBig k nk := (cmp_gt _ _).1 h3
      have h1 : ¬ treeCompareBig k nk < 0 := by omega
      simp [ihr, rBalance_eq, h1, hc]

/- source: runtime/rs/rt.rs
fn tree_erase_min<K: Clone, V: Clone>(n: &TreeNode<K, V>) -> TreeLink<K, V> {
    match &n.left {
        None => n.right.clone(),
        Some(l) => tree_balance(n.key.clone(), n.value.clone(), tree_erase_min(l), n.right.clone()),
    }
}
-/
/-- (Called on a node; `nil` is not a case of the Rust function.) -/
def rEraseMin : TNode V → Option (TNode V)
  | .nil => none
  | .node l k v r _ _ =>
    match l with
    | .nil => some r
    | .node .. => (rEraseMin l).bind (fun l' => rBalance k v l' r)

theorem rEraseMin_eq : ∀ (n : TNode V), n ≠ .nil → rEraseMin n = some (tEraseMin n)
  | .nil, h => absurd rfl h
  | .node .nil k v r _ _, _ => by simp [rEraseMin, tEraseMin]
  | .node (.node ll lk lv lr lh ls) k v r h s, _ => by
    have ih := rEraseMin_eq (.node ll lk lv lr lh ls) (by intro h; cases h)
    have e1 : rEraseMin (.node (.node ll lk lv lr lh ls) k v r h s) =
        (rEraseMin (.node ll lk lv lr lh ls)).bind (fun l' => rBalance k v l' r) := rfl
    have e2 : tEraseMin (.node (.node ll lk lv lr lh ls) k v r h s) =
        tBal k v (tEraseMin (.node ll lk lv lr lh ls)) r := rfl
    rw [e1, e2, ih]; simp [rBalance_eq]

/-- The leftmost entry (`let mut m = r; while let Some(next) = &m.left { m = next }`). -/
def rMin : TNode V → Option (Int × V) := tMinKV

/- source: runtime/rs/rt.rs
fn tree_erase<K: Ord + Clone, V: Clone>(t: &TreeLink<K, V>, k: &K) -> TreeLink<K, V> {
    let n = t.as_ref()?;
    match k.cmp(&n.key) {
        std::cmp::Ordering::Less => tree_balance(n.key.clone(), n.value.clone(), tree_erase(&n.left, k), n.right.clone()),
        std::cmp::Ordering::Greater => tree_balance(n.key.clone(), n.value.clone(), n.left.clone(), tree_erase(&n.right, k)),
        std::cmp::Ordering::Equal => match (&n.left, &n.right) {
            (None, _) => n.right.clone(),
            (_, None) => n.left.clone(),
            (Some(_), Some(r)) => {
                let mut m = r;
                while let Some(next) = &m.left {
                    m = next;
                }
                tree_balance(m.key.clone(), m.value.clone(), n.left.clone(), tree_erase_min(r))
            }
        },
    }
}
-/
def rErase : TNode V → Int → Option (TNode V)
  | .nil, _ => some .nil
  | .node l nk nv r _ _, k =>
    match compare k nk with
    | .lt => (rErase l k).bind (fun l' => rBalance nk nv l' r)
    | .gt => (rErase r k).bind (fun r' => rBalance nk nv l r')
    | .eq =>
      match l, r with
      | .nil, _ => some r
      | _, .nil => some l
      | _, _ =>
        match rMin r with
        | none => none
        | some (mk, mv) => (rEraseMin r).bind (fun r' => rBalance mk mv l r')

/-- `tree_erase` on a search tree: the in-order entries are the sorted list without the key, and
the `size` fields stay right. (It rebuilds the path even when the key is absent, where the
TypeScript model returns the same node; the entries are the same.) -/
theorem rErase_spec (n : TNode V) (k : Int) : Sorted (ino n) →
    ∃ n', rErase n k = some n' ∧ ino n' = eraseKV (ino n) k ∧ (SizeOk n → SizeOk n') := by
  induction n with
  | nil => intro _; exact ⟨.nil, rfl, by simp [ino, eraseKV], fun _ => trivial⟩
  | node l key val r h s ihl ihr =>
    intro hs
    simp only [ino] at hs
    obtain ⟨hl, hr, hlt, hgt⟩ := sorted_split hs
    rcases h3 : compare k key with _ | _ | _
    · have hk : k < key := Int.compare_eq_lt.1 h3
      obtain ⟨l', hl', hino, hsz⟩ := ihl hl
      have hB : ∀ x ∈ (key, val) :: ino r, k < x.1 := by
        intro x hx
        rcases List.mem_cons.mp hx with h' | h'
        · rw [h']; exact hk
        · have := hgt x h'; omega
      refine ⟨(tBal key val l' r), ?_, ?_, ?_⟩
      · simp [rErase, h3, hl', rBalance_eq]
      · rw [tBal_ino, hino]; simp only [ino]; rw [eraseKV_append_gt _ _ k hB]
      · intro hz
        obtain ⟨hzl, hzr, _⟩ := hz
        exact sizeOk_bal _ _ _ _ (hsz hzl) hzr
    · have hk : k = key := Int.compare_eq_eq.1 h3
      subst hk
      cases l with
      | nil =>
        refine ⟨r, by simp [rErase, h3], ?_, fun hz => hz.2.1⟩
        simp [ino, eraseKV]
      | node ll lk lv lr lh ls =>
        cases r with
        | nil =>
          refine ⟨.node ll lk lv lr lh ls, by simp [rErase, h3], ?_, fun hz => hz.1⟩
          have e := eraseKV_append_mid (ino (TNode.node ll lk lv lr lh ls)) [] k val hlt
            (fun x hx => by simp at hx)
          simp only [ino, List.append_nil, List.nil_append] at e ⊢
          exact e.symm
        | node rl rk rv rr rh rs =>
          obtain ⟨mk, mv, hm, hsp⟩ := tMin_spec (.node rl rk rv rr rh rs) (by intro h; cases h)
          have hme : rMin (.node rl rk rv rr rh rs) = some (mk, mv) := hm
          have hee := rEraseMin_eq (.node rl rk rv rr rh rs) (by intro h; cases h)
          refine ⟨tBal mk mv (.node ll lk lv lr lh ls) (tEraseMin (.node rl rk rv rr rh rs)), ?_, ?_, ?_⟩
          · simp [rErase, h3, hme, hee, rBalance_eq]
          · rw [tBal_ino, ← hsp]
            exact (eraseKV_append_mid _ _ k val hlt hgt).symm
          · intro hz
            obtain ⟨hzl, hzr, _⟩ := hz
            exact sizeOk_bal _ _ _ _ hzl (sizeOk_eraseMin _ hzr)
    · have hk : key < k := Int.compare_eq_gt.1 h3
      obtain ⟨r', hr', hino, hsz⟩ := ihr hr
      have hA : ∀ x ∈ ino l, x.1 < k := fun x hx => by have := hlt x hx; omega
      refine ⟨(tBal key val l r'), ?_, ?_, ?_⟩
      · simp [rErase, h3, hr', rBalance_eq]
      · rw [tBal_ino, hino]; simp only [ino]; rw [eraseKV_append_lt _ _ _ k hA hk]
      · intro hz
        obtain ⟨hzl, hzr, _⟩ := hz
        exact sizeOk_bal _ _ _ _ hzl (hsz hzr)

/- source: runtime/rs/rt.rs
fn tree_find<'a, K: Ord, V>(mut t: &'a TreeLink<K, V>, k: &K) -> Option<&'a TreeNode<K, V>> {
    while let Some(n) = t {
        match k.cmp(&n.key) {
            std::cmp::Ordering::Equal => return Some(n),
            std::cmp::Ordering::Less => t = &n.left,
            std::cmp::Ordering::Greater => t = &n.right,
        }
    }
    None
}
-/
/-- The loop as a recursion; returns the node's value (`get_opt` clones it). -/
def rFind : TNode V → Int → Option V
  | .nil, _ => none
  | .node l nk nv r _ _, k =>
    match compare k nk with
    | .eq => some nv
    | .lt => rFind l k
    | .gt => rFind r k

theorem rFind_eq (t : TNode V) (k : Int) : rFind t k = tFind t k := by
  induction t with
  | nil => rfl
  | node l nk nv r h s ihl ihr =>
    simp only [rFind, tFind]
    rcases h3 : compare k nk with _ | _ | _
    · have hc := (cmp_lt _ _).1 h3
      have hn : treeCompareBig k nk ≠ 0 := by omega
      simp [hn, hc, ihl]
    · have hc := (cmp_eq _ _).1 h3
      simp [hc]
    · have hc := (cmp_gt _ _).1 h3
      have hn : treeCompareBig k nk ≠ 0 := by omega
      have hn2 : ¬ treeCompareBig k nk < 0 := by omega
      simp [hn, hn2, ihr]


/-! ## build, and the in-order walk -/

-- model: `es[mid]` is the `mid`th element (`mid = len / 2 < len`, so it exists); `&es[..mid]` and `&es[mid + 1..]` are `take` and `drop`.
/- source: runtime/rs/rt.rs
fn tree_build<K: Clone, V: Clone>(es: &[(K, V)]) -> TreeLink<K, V> {
    if es.is_empty() {
        return None;
    }
    let mid = es.len() / 2;
    tree_node(es[mid].0.clone(), es[mid].1.clone(), tree_build(&es[..mid]), tree_build(&es[mid + 1..]))
}
-/
def rBuild (es : List (Int × V)) : TNode V :=
  if h : es.isEmpty then .nil
  else
    match es.drop (es.length / 2) with
    | [] => .nil
    | e :: _ => rNode e.1 e.2 (rBuild (es.take (es.length / 2))) (rBuild (es.drop (es.length / 2 + 1)))
termination_by es.length
decreasing_by
  all_goals
    have : 0 < es.length := List.length_pos_iff.2 (by simpa [List.isEmpty_iff] using h)
    simp only [List.length_take, List.length_drop]
    omega

theorem rBuild_spec : ∀ (n : Nat) (es : List (Int × V)), es.length = n →
    ino (rBuild es) = es ∧ SizeOk (rBuild es) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro es hn
  by_cases h : es.isEmpty
  · have : es = [] := List.isEmpty_iff.1 h
    subst this; simp [rBuild, ino, SizeOk]
  · have hpos : 0 < es.length := List.length_pos_iff.2 (by simpa [List.isEmpty_iff] using h)
    have hmid : es.length / 2 < es.length := by omega
    obtain ⟨e, rest, hdr⟩ : ∃ e rest, es.drop (es.length / 2) = e :: rest := by
      cases hd : es.drop (es.length / 2) with
      | nil => simp [List.drop_eq_nil_iff] at hd; omega
      | cons e rest => exact ⟨e, rest, rfl⟩
    have hr : rBuild es = rNode e.1 e.2 (rBuild (es.take (es.length / 2)))
        (rBuild (es.drop (es.length / 2 + 1))) := by
      rw [rBuild, dif_neg h]; simp only [hdr]
    have hdr2 : es.drop (es.length / 2 + 1) = rest := by
      rw [← List.drop_drop]; simp [hdr]
    obtain ⟨a1, a2⟩ := ih _ (by simp; omega) (es.take (es.length / 2)) rfl
    obtain ⟨b1, b2⟩ := ih _ (by simp; omega) (es.drop (es.length / 2 + 1)) rfl
    rw [hr, rNode_eq]
    refine ⟨?_, sizeOk_mk _ _ _ _ a2 b2⟩
    rw [tMk_ino, a1, b1, hdr2]
    have h1 := List.take_append_drop (es.length / 2) es
    rw [hdr] at h1
    simpa using h1

/- source: runtime/rs/rt.rs
fn tree_collect<'a, K, V>(t: &'a TreeLink<K, V>, out: &mut Vec<&'a TreeNode<K, V>>) {
    if let Some(n) = t {
        tree_collect(&n.left, out);
        out.push(n);
        tree_collect(&n.right, out);
    }
}
-/
def rCollect : TNode V → List (Int × V) → List (Int × V)
  | .nil, out => out
  | .node l k v r _ _, out => rCollect r (rCollect l out ++ [(k, v)])

theorem rCollect_eq : ∀ (t : TNode V) (out : List (Int × V)), rCollect t out = out ++ ino t
  | .nil, out => by simp [rCollect, ino]
  | .node l k v r _ _, out => by
    rw [rCollect, rCollect_eq r, rCollect_eq l]; simp [ino]

/- source: runtime/rs/rt.rs
fn tree_nodes<K, V>(t: &TreeLink<K, V>) -> Vec<&TreeNode<K, V>> {
    let mut out = Vec::with_capacity(tree_size(t));
    tree_collect(t, &mut out);
    out
}
-/
def rNodes (t : TNode V) : List (Int × V) := rCollect t []

theorem rNodes_eq (t : TNode V) : rNodes t = ino t := by
  unfold rNodes; rw [rCollect_eq]; simp


/-! ## The `TreeMap` methods against `Std.TreeMap` -/

/-- The `Std.TreeMap` a search tree stands for: the one built from its entries. -/
def tmOf (t : TNode V) : Std.TreeMap Int V compare := Std.TreeMap.ofList (ino t) compare

/-- Two `Std.TreeMap`s on `Int` keys that answer every `get?` alike have the same entry list. -/
theorem toList_eq_of_get (m1 m2 : Std.TreeMap Int V compare) (h : ∀ a : Int, m1[a]? = m2[a]?) :
    m1.toList = m2.toList := by
  have hmem : ∀ p : Int × V, p ∈ m1.toList ↔ p ∈ m2.toList := by
    intro p
    obtain ⟨a, v⟩ := p
    rw [Std.TreeMap.mem_toList_iff_getElem?_eq_some, Std.TreeMap.mem_toList_iff_getElem?_eq_some, h a]
  have hp1 : m1.toList.Pairwise (fun a b => a.1 < b.1) :=
    (Std.TreeMap.ordered_keys_toList (t := m1)).imp (fun {x y} h => Int.compare_eq_lt.mp h)
  have hp2 : m2.toList.Pairwise (fun a b => a.1 < b.1) :=
    (Std.TreeMap.ordered_keys_toList (t := m2)).imp (fun {x y} h => Int.compare_eq_lt.mp h)
  have nd1 : m1.toList.Nodup := hp1.imp (fun {x y} (h : x.1 < y.1) e => by rw [e] at h; omega)
  have nd2 : m2.toList.Nodup := hp2.imp (fun {x y} (h : x.1 < y.1) e => by rw [e] at h; omega)
  have hperm := (List.perm_ext_iff_of_nodup nd1 nd2).mpr hmem
  exact List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => by omega) hp1 hp2 hperm

theorem tmOf_toList (t : TNode V) (hs : Sorted (ino t)) : (tmOf t).toList = ino t :=
  std_toList_ofList _ hs

/- source: runtime/rs/rt.rs
    pub fn insert(self, k: K, v: V) -> TreeMap<K, V> {
        TreeMap(tree_insert(&self.0, k, v))
    }
-/
def mInsert (t : TNode V) (k : Int) (v : V) : Option (TNode V) := rInsert t k v

theorem mInsert_spec (t : TNode V) (k : Int) (v : V) (hs : Sorted (ino t)) (hz : SizeOk t) :
    ∃ t', mInsert t k v = some t' ∧ Sorted (ino t') ∧ SizeOk t' ∧
      (tmOf t').toList = ((tmOf t).insert k v).toList := by
  refine ⟨tIns t k v, rInsert_eq t k v, (tree_insert_std t k v k hs).1, sizeOk_ins t k v hz, ?_⟩
  apply toList_eq_of_get
  intro a
  rw [Std.TreeMap.getElem?_insert]
  unfold tmOf
  rw [(tree_insert_std t k v a hs).2]
  by_cases hka : a = k
  · subst hka; simp
  · have : compare k a ≠ .eq := fun e => hka (Int.compare_eq_eq.mp e).symm
    simp [this, hka]

/- source: runtime/rs/rt.rs
    pub fn erase(self, k: &K) -> TreeMap<K, V> {
        TreeMap(tree_erase(&self.0, k))
    }
-/
def mErase (t : TNode V) (k : Int) : Option (TNode V) := rErase t k

theorem mErase_spec (t : TNode V) (k : Int) (hs : Sorted (ino t)) (hz : SizeOk t) :
    ∃ t', mErase t k = some t' ∧ Sorted (ino t') ∧ SizeOk t' ∧
      (tmOf t').toList = ((tmOf t).erase k).toList := by
  obtain ⟨t', h1, h2, h3⟩ := rErase_spec t k hs
  have hs' : Sorted (ino t') := by rw [h2]; exact eraseKV_sorted _ k hs
  refine ⟨t', h1, hs', h3 hz, ?_⟩
  apply toList_eq_of_get
  intro a
  rw [Std.TreeMap.getElem?_erase]
  unfold tmOf
  rw [h2, std_erase_ofList _ k a hs]
  by_cases hka : a = k
  · subst hka; simp
  · have : compare k a ≠ .eq := fun e => hka (Int.compare_eq_eq.mp e).symm
    simp [this, hka]

/- source: runtime/rs/rt.rs
    pub fn get_opt(&self, k: &K) -> Option<V> {
        tree_find(&self.0, k).map(|n| n.value.clone())
    }
-/
def mGetOpt (t : TNode V) (k : Int) : Option V := rFind t k

theorem mGetOpt_spec (t : TNode V) (k : Int) (hs : Sorted (ino t)) :
    mGetOpt t k = (tmOf t)[k]? := by
  unfold mGetOpt tmOf; rw [rFind_eq]; exact tree_get_std t k hs

/- source: runtime/rs/rt.rs
    pub fn get_d(&self, k: &K, d: V) -> V {
        self.get_opt(k).unwrap_or(d)
    }
-/
def mGetD (t : TNode V) (k : Int) (d : V) : V := (mGetOpt t k).getD d

theorem mGetD_spec (t : TNode V) (k : Int) (d : V) (hs : Sorted (ino t)) :
    mGetD t k d = (tmOf t).getD k d := by
  rw [Std.TreeMap.getD_eq_getD_getElem?, ← mGetOpt_spec t k hs]; rfl

/- source: runtime/rs/rt.rs
    pub fn contains_key(&self, k: &K) -> bool {
        tree_find(&self.0, k).is_some()
    }
-/
def mContainsKey (t : TNode V) (k : Int) : Bool := (rFind t k).isSome

theorem mContainsKey_spec (t : TNode V) (k : Int) (hs : Sorted (ino t)) :
    mContainsKey t k = (tmOf t).contains k := by
  rw [Std.TreeMap.contains_eq_isSome_getElem?, ← mGetOpt_spec t k hs]
  unfold mContainsKey mGetOpt; rfl

/- source: runtime/rs/rt.rs
    pub fn is_empty(&self) -> bool {
        self.0.is_none()
    }
-/
def mIsEmpty : TNode V → Bool
  | .nil => true
  | .node .. => false

theorem mIsEmpty_spec (t : TNode V) (hs : Sorted (ino t)) : mIsEmpty t = (tmOf t).isEmpty := by
  have h1 : (tmOf t).isEmpty = (tmOf t).toList.isEmpty := Std.TreeMap.isEmpty_toList.symm
  rw [h1, tmOf_toList t hs]
  cases t <;> simp [mIsEmpty, ino]

/- source: runtime/rs/rt.rs
    pub fn size(&self) -> Nat {
        Nat::from_usize(tree_size(&self.0))
    }
-/
def mSize (t : TNode V) : Nat := rSz t

theorem mSize_spec (t : TNode V) (hs : Sorted (ino t)) (hz : SizeOk t) : mSize t = (tmOf t).size := by
  unfold mSize tmOf; rw [rSz_eq]; exact tree_size_std t hs hz

/- source: runtime/rs/rt.rs
    pub fn filter(self, mut f: impl FnMut(&K, &V) -> bool) -> TreeMap<K, V> {
        let kept: Vec<(K, V)> = tree_nodes(&self.0).into_iter().filter(|n| f(&n.key, &n.value)).map(|n| (n.key.clone(), n.value.clone())).collect();
        TreeMap(tree_build(&kept))
    }
-/
def mFilter (t : TNode V) (f : Int → V → Bool) : TNode V :=
  rBuild ((rNodes t).filter (fun p => f p.1 p.2))

theorem mFilter_spec (t : TNode V) (f : Int → V → Bool) (hs : Sorted (ino t)) :
    Sorted (ino (mFilter t f)) ∧ SizeOk (mFilter t f) ∧
      (tmOf (mFilter t f)).toList = ((tmOf t).filter f).toList := by
  have hb := rBuild_spec _ ((rNodes t).filter (fun p => f p.1 p.2)) rfl
  have hino : ino (mFilter t f) = (ino t).filter (fun p => f p.1 p.2) := by
    unfold mFilter; rw [hb.1, rNodes_eq]
  have hs' : Sorted (ino (mFilter t f)) := by rw [hino]; exact sorted_filter _ _ hs
  refine ⟨hs', hb.2, ?_⟩
  unfold tmOf
  rw [Std.TreeMap.toList_filter, std_toList_ofList _ hs', std_toList_ofList _ hs, hino]

/- source: runtime/rs/rt.rs
    pub fn filter_keys(self, mut f: impl FnMut(&K) -> bool) -> TreeMap<K, V> {
        self.filter(|k, _| f(k))
    }
-/
def mFilterKeys (t : TNode V) (f : Int → Bool) : TNode V := mFilter t (fun k _ => f k)

theorem mFilterKeys_spec (t : TNode V) (f : Int → Bool) (hs : Sorted (ino t)) :
    Sorted (ino (mFilterKeys t f)) ∧ SizeOk (mFilterKeys t f) ∧
      (tmOf (mFilterKeys t f)).toList = ((tmOf t).filter (fun k _ => f k)).toList :=
  mFilter_spec t (fun k _ => f k) hs

/- source: runtime/rs/rt.rs
    pub fn all(&self, mut f: impl FnMut(&K, &V) -> bool) -> bool {
        tree_nodes(&self.0).into_iter().all(|n| f(&n.key, &n.value))
    }
-/
def mAll (t : TNode V) (f : Int → V → Bool) : Bool := (rNodes t).all (fun p => f p.1 p.2)

theorem mAll_spec (t : TNode V) (f : Int → V → Bool) (hs : Sorted (ino t)) :
    mAll t f = (tmOf t).toList.all (fun e => f e.1 e.2) := by
  unfold mAll; rw [rNodes_eq, tmOf_toList t hs]

/- source: runtime/rs/rt.rs
    pub fn any(&self, mut f: impl FnMut(&K, &V) -> bool) -> bool {
        tree_nodes(&self.0).into_iter().any(|n| f(&n.key, &n.value))
    }
-/
def mAny (t : TNode V) (f : Int → V → Bool) : Bool := (rNodes t).any (fun p => f p.1 p.2)

theorem mAny_spec (t : TNode V) (f : Int → V → Bool) (hs : Sorted (ino t)) :
    mAny t f = (tmOf t).toList.any (fun e => f e.1 e.2) := by
  unfold mAny; rw [rNodes_eq, tmOf_toList t hs]

/- source: runtime/rs/rt.rs
    pub fn all_keys(&self, mut f: impl FnMut(&K) -> bool) -> bool {
        tree_nodes(&self.0).into_iter().all(|n| f(&n.key))
    }
-/
def mAllKeys (t : TNode V) (f : Int → Bool) : Bool := (rNodes t).all (fun p => f p.1)

theorem mAllKeys_spec (t : TNode V) (f : Int → Bool) (hs : Sorted (ino t)) :
    mAllKeys t f = (tmOf t).keys.all f := by
  unfold mAllKeys; rw [rNodes_eq, ← Std.TreeMap.map_fst_toList_eq_keys, tmOf_toList t hs, List.all_map]; rfl

/- source: runtime/rs/rt.rs
    pub fn any_keys(&self, mut f: impl FnMut(&K) -> bool) -> bool {
        tree_nodes(&self.0).into_iter().any(|n| f(&n.key))
    }
-/
def mAnyKeys (t : TNode V) (f : Int → Bool) : Bool := (rNodes t).any (fun p => f p.1)

theorem mAnyKeys_spec (t : TNode V) (f : Int → Bool) (hs : Sorted (ino t)) :
    mAnyKeys t f = (tmOf t).keys.any f := by
  unfold mAnyKeys; rw [rNodes_eq, ← Std.TreeMap.map_fst_toList_eq_keys, tmOf_toList t hs, List.any_map]; rfl

/- source: runtime/rs/rt.rs
    pub fn foldl<D>(&self, init: D, mut f: impl FnMut(D, &K, &V) -> D) -> D {
        tree_nodes(&self.0).into_iter().fold(init, |acc, n| f(acc, &n.key, &n.value))
    }
-/
def mFoldl {D : Type} (t : TNode V) (init : D) (f : D → Int → V → D) : D :=
  (rNodes t).foldl (fun acc p => f acc p.1 p.2) init

theorem mFoldl_spec {D : Type} (t : TNode V) (init : D) (f : D → Int → V → D) (hs : Sorted (ino t)) :
    mFoldl t init f = (tmOf t).foldl f init := by
  unfold mFoldl
  rw [Std.TreeMap.foldl_eq_foldl_toList, tmOf_toList t hs, rNodes_eq]

/- source: runtime/rs/rt.rs
    pub fn foldl_keys<D>(&self, init: D, mut f: impl FnMut(D, &K) -> D) -> D {
        tree_nodes(&self.0).into_iter().fold(init, |acc, n| f(acc, &n.key))
    }
-/
def mFoldlKeys {D : Type} (t : TNode V) (init : D) (f : D → Int → D) : D :=
  (rNodes t).foldl (fun acc p => f acc p.1) init

theorem mFoldlKeys_spec {D : Type} (t : TNode V) (init : D) (f : D → Int → D) (hs : Sorted (ino t)) :
    mFoldlKeys t init f = (tmOf t).foldl (fun acc k _ => f acc k) init := by
  unfold mFoldlKeys
  rw [Std.TreeMap.foldl_eq_foldl_toList, tmOf_toList t hs, rNodes_eq]

/- source: runtime/rs/rt.rs
    pub fn min_key(&self) -> Option<K> {
        let mut t = self.0.as_ref()?;
        while let Some(l) = &t.left {
            t = l;
        }
        Some(t.key.clone())
    }
-/
def mMinKey (t : TNode V) : Option Int := (rMin t).map Prod.fst

theorem mMinKey_spec (t : TNode V) (hs : Sorted (ino t)) : mMinKey t = (tmOf t).minKey? :=
  treeMapMinKey_std t hs

/- source: runtime/rs/rt.rs
    pub fn max_key(&self) -> Option<K> {
        let mut t = self.0.as_ref()?;
        while let Some(r) = &t.right {
            t = r;
        }
        Some(t.key.clone())
    }
-/
/-- The rightmost entry (`while let Some(r) = &t.right`). -/
def rMax : TNode V → Option (Int × V) := tMaxKV

def mMaxKey (t : TNode V) : Option Int := (rMax t).map Prod.fst

theorem mMaxKey_spec (t : TNode V) (hs : Sorted (ino t)) : mMaxKey t = (tmOf t).maxKey? :=
  treeMapMaxKey_std t hs

/- source: runtime/rs/rt.rs
    pub fn key_list(&self) -> List<K> {
        tree_nodes(&self.0).into_iter().map(|n| n.key.clone()).collect()
    }
-/
def mKeyList (t : TNode V) : List Int := (rNodes t).map Prod.fst

theorem mKeyList_spec (t : TNode V) (hs : Sorted (ino t)) : mKeyList t = (tmOf t).keys := by
  unfold mKeyList; rw [rNodes_eq, ← Std.TreeMap.map_fst_toList_eq_keys, tmOf_toList t hs]

/- source: runtime/rs/rt.rs
    pub fn to_list(&self) -> List<(K, V)> {
        tree_nodes(&self.0).into_iter().map(|n| (n.key.clone(), n.value.clone())).collect()
    }
-/
def mToList (t : TNode V) : List (Int × V) := rNodes t

theorem mToList_spec (t : TNode V) (hs : Sorted (ino t)) : mToList t = (tmOf t).toList := by
  unfold mToList; rw [rNodes_eq, tmOf_toList t hs]

/- source: runtime/rs/rt.rs
    pub fn value_list(&self) -> List<V> {
        tree_nodes(&self.0).into_iter().map(|n| n.value.clone()).collect()
    }
-/
def mValueList (t : TNode V) : List V := (rNodes t).map Prod.snd

theorem mValueList_spec (t : TNode V) (hs : Sorted (ino t)) :
    mValueList t = (tmOf t).toList.map Prod.snd := by
  unfold mValueList; rw [rNodes_eq, tmOf_toList t hs]


/- source: runtime/rs/rt.rs
    pub fn of_list(xs: List<(K, V)>) -> TreeMap<K, V> {
        xs.into_iter().fold(TreeMap::new(), |m, (k, v)| m.insert(k, v))
    }
-/
/-- The `fold` of inserts; `none` only if an insert hit an `expect` (it never does). -/
def mOfList (xs : List (Int × V)) : Option (TNode V) :=
  xs.foldlM (fun m p => rInsert m p.1 p.2) .nil

theorem foldlM_insert (xs : List (Int × V)) : ∀ m : TNode V,
    xs.foldlM (fun m p => rInsert m p.1 p.2) m = some (ofLoop xs m) := by
  induction xs with
  | nil => intro m; rfl
  | cons p xs ih =>
    intro m; obtain ⟨k, v⟩ := p
    rw [List.foldlM_cons]
    have h1 : rInsert m k v = some (tIns m k v) := rInsert_eq m k v
    simp only [h1]
    exact ih _

theorem mOfList_spec (xs : List (Int × V)) :
    ∃ t', mOfList xs = some t' ∧ Sorted (ino t') ∧ SizeOk t' ∧
      (tmOf t').toList = (Std.TreeMap.ofList xs compare).toList := by
  obtain ⟨h1, h2, h3⟩ := treeMapOf_std xs
  refine ⟨treeMapOf xs, foldlM_insert xs .nil, h1, h2, ?_⟩
  apply toList_eq_of_get
  intro a
  unfold tmOf
  rw [std_get_ofList _ _ h1, h3 a]

/- source: runtime/rs/rt.rs
impl<K: Ord + Clone> TreeMap<K, ()> {
    /// `Std.TreeSet.ofList`.
    pub fn of_keys(xs: List<K>) -> TreeMap<K, ()> {
        xs.into_iter().fold(TreeMap::new(), |m, k| m.insert(k, ()))
    }
}
-/

def mOfKeys (xs : List Int) : Option (TNode Unit) :=
  xs.foldlM (fun m k => rInsert m k ()) .nil

theorem foldlM_keys (xs : List Int) : ∀ m : TNode Unit,
    xs.foldlM (fun m k => rInsert m k ()) m =
      (xs.map (fun k => (k, ()))).foldlM (fun m p => rInsert m p.1 p.2) m := by
  induction xs with
  | nil => intro m; rfl
  | cons k xs ih => intro m; simp only [List.foldlM_cons, List.map_cons, ih]

/-- A `TreeSet` is a `TreeMap` with `()` values: `of_keys` is `ofList` of the keys paired with `()`. -/
theorem mOfKeys_spec (xs : List Int) :
    ∃ t', mOfKeys xs = some t' ∧ Sorted (ino t') ∧ SizeOk t' ∧
      (tmOf t').toList = (Std.TreeMap.ofList (xs.map fun k => (k, ())) compare).toList := by
  obtain ⟨t', h1, h2, h3, h4⟩ := mOfList_spec (xs.map fun k => (k, ()))
  exact ⟨t', by unfold mOfKeys; rw [foldlM_keys]; exact h1, h2, h3, h4⟩

end Correctness.Runtime.RustTree
