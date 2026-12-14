import Correctness.Runtime.TSTreeMapApi

/-!
# `runtime/ts/runtime.ts`: `treeMapErase`

`treeMapErase` returns the same map when `treeErase` returned the root node itself
(`r === m.root`, object identity, clause H2 of `TSTreeMap.lean`) and a new map over `r`
otherwise. Either way the root is `r`, so the result is `treeErase`'s tree.
-/

namespace Correctness.Runtime.TSTreeMap

open Classical in
/- source: runtime/ts/runtime.ts
export function treeMapErase<K, V>(m: TreeMap<K, V>, k: K): TreeMap<K, V> {
  const r = treeErase(m.root, k, m.cmp);
  return r === m.root ? m : new TreeMap(r, m.cmp);
}
-/
/-- -- model: the map is its root node; `===` on nodes is object identity (H2), here `=`. -/
noncomputable def treeMapErase {V : Type} (m : TNode V) (k : Int) : TNode V :=
  let r := tErase m k
  if r = m then m else r

theorem treeMapErase_eq {V : Type} (m : TNode V) (k : Int) : treeMapErase m k = tErase m k := by
  unfold treeMapErase
  by_cases h : tErase m k = m <;> simp [h]

/-- `treeMapErase` is `Std.TreeMap.erase` on the entries: sorted, size right, `get?` agrees. -/
theorem treeMapErase_std {V : Type} (m : TNode V) (k a : Int) (hs : Sorted (ino m)) (hz : SizeOk m) :
    Sorted (ino (treeMapErase m k)) ∧ SizeOk (treeMapErase m k) ∧
    (Std.TreeMap.ofList (ino (treeMapErase m k)) compare)[a]? =
      if a = k then none else (Std.TreeMap.ofList (ino m) compare)[a]? := by
  rw [treeMapErase_eq]
  exact ⟨(tree_erase_std m k a hs).1, sizeOk_erase m k hz, (tree_erase_std m k a hs).2⟩

end Correctness.Runtime.TSTreeMap
