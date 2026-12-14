import Correctness.Runtime.TSHashMapApi

/-!
# `runtime/ts/runtime.ts`: the thin `HashMap` and `HashSet` wrappers

`mapEmpty`, `mapInsertIfNew`, `mapGetIn`, `mapAlterBoxed`, `mapOfList`, `setInsertMany`/`setOfList`
are compositions of the functions `TSHashMapApi.lean` proves. Each theorem is about the map
content, as there (`Rep`: the version's `get` is `Std.HashMap`'s `getElem?`).

Not here: `mapFilter`, `mapAll`, `mapAny`, `mapUnion`, `mapInter`, `mapDiff`, `setEq`. They
enumerate a map's entries (`for (const [k, v] of m)`), and the model of a host `Map` here
(`K → Option V`) has no enumeration; it needs one (and the insertion order is not Lean's
`HashMap` order, which no Lean program may rely on).
-/

namespace Correctness.Runtime.TSHashMap

open Std

variable {K V : Type} [DecidableEq K] [Inhabited V] [BEq K] [Hashable K] [LawfulBEq K]
  [LawfulHashable K]

set_option linter.unusedSectionVars false

/- source: runtime/ts/runtime.ts
export function mapEmpty<K, V>(): HashMap<K, V> {
  return new PMap(new Map<K, V>());
}
-/

/-- A new version holding an empty `Map` has `∅`'s entries. -/
theorem mapEmpty_correct : Rep (fun _ => (none : Option V)) (∅ : HashMap K V) := by
  intro k; simp

/- source: runtime/ts/runtime.ts
export function mapInsertIfNew<K, V>(m: HashMap<K, V>, k: K, v: V, kf?: KeyFn<K>): HashMap<K, V> {
  return mapHas(m, k, kf) ? m : mapInsert(m, k, v, kf);
}
-/

/-- Insert unless the key is present: `Std.HashMap.insertIfNew`. -/
theorem mapInsertIfNew_correct {m : M K V} {hm : HashMap K V} (r : Rep m hm) (k : K) (v : V) :
    Rep (if mhas m k then m else mset m k v) (hm.insertIfNew k v) := by
  intro k'
  rw [HashMap.getElem?_insertIfNew]
  by_cases hc : hm.contains k = true
  · have hk : mhas m k = true := by rw [mapHas_correct r k]; exact hc
    have hmem : k ∈ hm := HashMap.mem_iff_contains.2 hc
    simp only [hk, hmem, not_true_eq_false, and_false, ↓reduceIte]
    exact r k'
  · have hk : ¬ mhas m k = true := by rw [mapHas_correct r k]; exact hc
    have hmem : k ∉ hm := fun h => hc (HashMap.mem_iff_contains.1 h)
    simp only [hk, hmem, not_false_eq_true, and_true, ↓reduceIte]
    by_cases h : k' = k
    · subst h; simp [mset]
    · have : ¬ (k == k') = true := by simp; exact fun e => h e.symm
      simp [mset, h, this, r k']

/- source: runtime/ts/runtime.ts
export function mapGetIn<K, V>(m: HashMap<K, V>, k: K, kf?: KeyFn<K>): V {
  return ours(m, k, kf).get(k) as V;
}
-/

/-- `m[k]` where Lean has a proof `h : k ∈ hm`. -/
theorem mapGetIn_correct {m : M K V} {hm : HashMap K V} (r : Rep m hm) (k : K) (h : k ∈ hm) :
    mget m k = hm[k] := by
  have := r k
  rw [HashMap.getElem?_eq_some_getElem h] at this
  simp [mget, this]

/- source: runtime/ts/runtime.ts
export function mapAlterBoxed<K, V>(
  m: HashMap<K, V>,
  k: K,
  f: (v: Some<V> | null) => Some<V> | null,
  kf?: KeyFn<K>,
): HashMap<K, V> {
  const v = f(mapGetBoxed(m, k, kf));
  return v === null ? mapErase(m, k, kf) : mapInsert(m, k, v.some, kf);
}
-/

/-- `alter` with a nullable `V`: `f` sees `mapGetBoxed`'s answer (`m[k]?`), and the result is
`Std.HashMap.alter`'s. -/
theorem mapAlterBoxed_correct {m : M K V} {hm : HashMap K V} (r : Rep m hm) (k : K)
    (f : Option V → Option V) :
    Rep (match f (if mhas m k then some (mget m k) else none) with
      | none => mdel m k | some v => mset m k v) (hm.alter k f) :=
  mapAlter_correct r k f

/- source: runtime/ts/runtime.ts
export function mapOfList<K, V>(kvs: readonly (readonly [K, V])[], kf?: KeyFn<K>): HashMap<K, V> {
  return mapInsertMany(mapEmpty<K, V>(), kvs, kf);
}
-/

/-- `HashMap.ofList`: `insertMany` on the empty map (the later of two pairs with a key wins). -/
theorem mapOfList_correct (kvs : List (K × V)) :
    Rep (applyOps (kvs.map fun p => Op.set p.1 p.2) (fun _ => none)) (HashMap.ofList kvs) := by
  have := rep_insertMany (hm := (∅ : HashMap K V)) kvs mapEmpty_correct
  rw [HashMap.ofList_eq_insertMany_empty]
  exact this

/- source: runtime/ts/runtime.ts
export function setInsertMany<K>(m: HashMap<K, undefined>, xs: readonly K[], kf?: KeyFn<K>): HashMap<K, undefined> {
  if (xs.length === 0) return m;
  return PMap.edit(m, xs.some(isObjectKey), (set) => {
    for (const x of xs) set(x, undefined);
  }, kf);
}
-/

/- source: runtime/ts/runtime.ts
export function setOfList<K>(xs: readonly K[], kf?: KeyFn<K>): HashMap<K, undefined> {
  return setInsertMany(mapEmpty<K, undefined>(), xs, kf);
}
-/

/-- A set is a map to `Unit`: after `setInsertMany` the elements are `HashSet.insertMany`'s. -/
theorem setInsertMany_correct {m : M K Unit} {hm : HashMap K Unit} (r : Rep m hm) (xs : List K) (k : K) :
    (applyOps (xs.map fun x => Op.set x ()) m k).isSome =
      (HashSet.insertMany (⟨hm⟩ : HashSet K) xs).contains k := by
  have h := rep_insertMany (hm := hm) (xs.map fun x => (x, ())) (m := m) r
  have h2 : applyOps (xs.map fun x => Op.set x ()) m = applyOps ((xs.map fun x => (x, ())).map fun p => Op.set p.1 p.2) m := by
    simp [List.map_map, Function.comp_def]
  rw [h2]
  have hk := h k
  rw [HashSet.contains_insertMany_list, hk, ← HashMap.contains_eq_isSome_getElem?,
    HashMap.contains_insertMany_list]
  simp [List.map_map, Function.comp_def]
  rfl

end Correctness.Runtime.TSHashMap
