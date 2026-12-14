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

end Correctness.Runtime.RustTree
