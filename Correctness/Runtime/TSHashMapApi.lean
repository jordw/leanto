import Std.Data.HashMap
import Correctness.Runtime.TSHashMap

/-!
# `runtime/ts/runtime.ts`: the `HashMap` functions equal `Std.HashMap`'s (M4, HashMap)

On top of `TSHashMap.lean` (the version chain): the functions generated code calls on a
map, `mapInsert`, `mapGet`, `mapHas`, `mapGetD`, `mapErase`, `mapAlter`, `mapModify`,
`mapInsertMany` and `mapGetBoxed`, are proved to compute `Std.HashMap`'s `insert`, `getElem?`,
`contains`, `getD`, `erase`, `alter`, `modify`, `insertMany`. A version `m` represents the
`Std.HashMap` `hm` (`Rep m hm`) when `m k = hm[k]?` for every key. The key type's `==` is
equality (`LawfulBEq`), which Lean's derived `BEq` for the types leanto accepts is.

Each update lemma has the same shape: from a version with entries `hm`, `edit` returns a
version with the entries of the updated `Std.HashMap`, and every version that existed keeps
its entries. The `kf` (key function) argument only indexes object keys and is not modelled
(see `TSHashMap.lean`). `mapGet` and `mapGetBoxed` are modelled on `V` with no `undefined`
value among its values besides a `Unit` set's, as their comments say; a `null`-valued `V`
uses `mapGetBoxed`.
-/

namespace Correctness.Runtime.TSHashMap

open Std

variable {K V : Type} [DecidableEq K] [Inhabited V] [BEq K] [Hashable K] [LawfulBEq K]
  [LawfulHashable K]

set_option linter.unusedSectionVars false

/-- The version's entries are `hm`'s. -/
def Rep (m : M K V) (hm : HashMap K V) : Prop := ∀ k, m k = hm[k]?

theorem rep_set {m : M K V} {hm} (r : Rep m hm) (k : K) (v : V) : Rep (mset m k v) (hm.insert k v) := by
  intro k'
  by_cases h : k' = k
  · subst h; simp [mset, HashMap.getElem?_insert]
  · have : ¬ (k == k') = true := by simp; exact fun e => h e.symm
    simp [mset, h, HashMap.getElem?_insert, this, r k']

theorem rep_del {m : M K V} {hm} (r : Rep m hm) (k : K) : Rep (mdel m k) (hm.erase k) := by
  intro k'
  by_cases h : k' = k
  · subst h; simp [mdel, HashMap.getElem?_erase]
  · have : ¬ (k == k') = true := by simp; exact fun e => h e.symm
    simp [mdel, h, HashMap.getElem?_erase, this, r k']

theorem rep_alter {m : M K V} {hm} (r : Rep m hm) (k : K) (f : Option V → Option V) :
    Rep (match f (m k) with | none => mdel m k | some v => mset m k v) (hm.alter k f) := by
  intro k'
  by_cases h : k' = k
  · subst h; rw [HashMap.getElem?_alter]; simp only [beq_self_eq_true, if_true, ← r k']
    cases f (m k') <;> simp [mdel, mset]
  · have : ¬ (k == k') = true := by simp; exact fun e => h e.symm
    rw [HashMap.getElem?_alter]; simp only [this, if_false, ← r k']
    cases f (m k) <;> simp [mdel, mset, h]

theorem rep_insertMany {hm : HashMap K V} (l : List (K × V)) :
    ∀ {m : M K V}, Rep m hm →
      Rep (applyOps (l.map fun p => Op.set p.1 p.2) m) (hm.insertMany l) := by
  induction l generalizing hm with
  | nil => intro m r; simpa [applyOps] using r
  | cons p l ih =>
    intro m r
    obtain ⟨a, b⟩ := p
    have := ih (hm := hm.insert a b) (rep_set r a b)
    rw [HashMap.insertMany_cons]
    simpa [applyOps, applyOp] using this

/-! ### Lookups -/

/- source: runtime/ts/runtime.ts
export function mapHas<K, V>(m: HashMap<K, V>, k: K, kf?: KeyFn<K>): boolean {
  return ours(m, k, kf).has(k);
}
-/

theorem mapHas_correct {m : M K V} {hm} (r : Rep m hm) (k : K) : mhas m k = hm.contains k := by
  rw [HashMap.contains_eq_isSome_getElem?, ← r k]; rfl

/- source: runtime/ts/runtime.ts
export function mapGet<K, V>(m: HashMap<K, V>, k: K, kf?: KeyFn<K>): V | null {
  return ours(m, k, kf).get(k) ?? null;
}
-/

/-- `m.get(k) ?? null` is `m[k]?` for a `V` without `undefined`/`null` values. -/
theorem mapGet_correct {m : M K V} {hm} (r : Rep m hm) (k : K) : m k = hm[k]? := r k

/- source: runtime/ts/runtime.ts
export function mapGetD<K, V>(m: HashMap<K, V>, k: K, d: V, kf?: KeyFn<K>): V {
  const v = ours(m, k, kf).get(k);
  // one lookup, unless the value is `undefined` (a `Unit` value)
  return v !== undefined || m.has(k) ? (v as V) : d;
}
-/

/-- `v !== undefined || m.has(k) ? v : d`, with `v = m.get(k)`, is `getD`, for any `V`
(`v = default` stands for `undefined`). -/
theorem mapGetD_correct [DecidableEq V] {m : M K V} {hm} (r : Rep m hm) (k : K) (d : V) :
    (if (decide (mget m k ≠ default) || mhas m k) = true then mget m k else d) = hm.getD k d := by
  have hr := r k
  rw [HashMap.getD_eq_getD_getElem?, ← hr]
  cases hk : m k with
  | none => simp [mget, mhas, hk]
  | some v => simp [mget, mhas, hk]

/- source: runtime/ts/runtime.ts
export function mapGetBoxed<K, V>(m: HashMap<K, V>, k: K, kf?: KeyFn<K>): Some<V> | null {
  return mapHas(m, k, kf) ? { some: m.get(k) as V } : null;
}
-/

/-- `mapHas ? { some: get } : null` is `m[k]?`. -/
theorem mapGetBoxed_correct {m : M K V} {hm} (r : Rep m hm) (k : K) :
    (if mhas m k then some (mget m k) else none) = hm[k]? := by
  rw [← r k]
  cases hk : m k <;> simp [mget, mhas, hk]

/-! ### Updates: `edit` returns the updated map and old versions keep theirs -/

/-- An update on version `i` (entries `hm`): the new version has the entries of `hm'`
whenever `ops` computes them, and every version that existed keeps its entries. -/
theorem update_correct {h : H K V} {i : Nat} {m : M K V} {hm hm' : HashMap K V}
    (o : Own h i m) (r : Rep m hm) (needConv cut : Bool) (ops : List (Op K V))
    (r' : Rep (applyOps ops m) hm') :
    ∃ fuel h' out, edit h i fuel needConv cut ops = some (h', out) ∧
      (∃ m', Own h' out m' ∧ Rep m' hm') ∧
      (∀ j v, Own h j v → Own h' j v) ∧ (WF h → WF h') := by
  obtain ⟨fuel, h', out, e, o', pres, wf⟩ := edit_new o needConv cut ops
  exact ⟨fuel, h', out, e, ⟨_, o', r'⟩, pres, wf⟩

/- source: runtime/ts/runtime.ts
export function mapInsert<K, V>(m: HashMap<K, V>, k: K, v: V, kf?: KeyFn<K>): HashMap<K, V> {
  return PMap.edit(m, isObjectKey(k), (set) => set(k, v), kf);
}
-/

theorem mapInsert_correct {h : H K V} {i m} {hm : HashMap K V} (o : Own h i m) (r : Rep m hm)
    (nc cut : Bool) (k : K) (v : V) :
    ∃ fuel h' out, edit h i fuel nc cut [Op.set k v] = some (h', out) ∧
      (∃ m', Own h' out m' ∧ Rep m' (hm.insert k v)) ∧
      (∀ j w, Own h j w → Own h' j w) ∧ (WF h → WF h') :=
  update_correct o r nc cut _ (by simpa [applyOps, applyOp] using rep_set r k v)

/- source: runtime/ts/runtime.ts
export function mapErase<K, V>(m: HashMap<K, V>, k: K, kf?: KeyFn<K>): HashMap<K, V> {
  if (!mapHas(m, k, kf)) return m;
  return PMap.edit(m, false, (_, del) => del(k), kf);
}
-/

/-- With the key present, `edit` with a `delete`; absent, the same version
(`hm.erase k = hm`): either way the result has `hm.erase k`'s entries. -/
theorem mapErase_correct {h : H K V} {i m} {hm : HashMap K V} (o : Own h i m) (r : Rep m hm)
    (nc : Bool) (k : K) :
    (hm.contains k = true →
      ∃ fuel h' out, edit h i fuel nc false [Op.del k] = some (h', out) ∧
        (∃ m', Own h' out m' ∧ Rep m' (hm.erase k)) ∧
        (∀ j w, Own h j w → Own h' j w) ∧ (WF h → WF h')) ∧
    (hm.contains k = false → Rep m (hm.erase k)) := by
  refine ⟨fun _ => update_correct o r nc false _ (by simpa [applyOps, applyOp] using rep_del r k), ?_⟩
  intro hc k'
  rw [HashMap.getElem?_erase, HashMap.contains_eq_isSome_getElem?] at *
  by_cases hk : k = k'
  · subst hk
    have : hm[k]? = none := by cases h2 : hm[k]? <;> simp_all
    simp [r k, this]
  · have : ¬ (k == k') = true := by simpa using hk
    simp [this, r k']

/- source: runtime/ts/runtime.ts
export function mapInsertMany<K, V>(m: HashMap<K, V>, kvs: readonly (readonly [K, V])[], kf?: KeyFn<K>): HashMap<K, V> {
  if (kvs.length === 0) return m;
  return PMap.edit(m, kvs.some(([k]) => isObjectKey(k)), (set) => {
    for (const [k, v] of kvs) set(k, v);
  }, kf);
}
-/

/-- A non-empty list of pairs: one `edit` of `set`s is `insertMany`; the empty list returns
the same version, and `insertMany` of `[]` changes nothing. -/
theorem mapInsertMany_correct {h : H K V} {i m} {hm : HashMap K V} (o : Own h i m) (r : Rep m hm)
    (nc : Bool) (kvs : List (K × V)) :
    ∃ fuel h' out, edit h i fuel nc false (kvs.map fun p => Op.set p.1 p.2) = some (h', out) ∧
      (∃ m', Own h' out m' ∧ Rep m' (hm.insertMany kvs)) ∧
      (∀ j w, Own h j w → Own h' j w) ∧ (WF h → WF h') :=
  update_correct o r nc false _ (rep_insertMany kvs r)

/- source: runtime/ts/runtime.ts
export function mapAlter<K, V>(m: HashMap<K, V>, k: K, f: (v: V | null) => V | null, kf?: KeyFn<K>): HashMap<K, V> {
  const v = f(mapHas(m, k, kf) ? (m.get(k) as V) : null);
  return v === null ? mapErase(m, k, kf) : mapInsert(m, k, v, kf);
}
-/

/-- `alter` is `erase` or `insert` of `f`'s answer: its result is `Std.HashMap.alter`'s
(the `Rep` of each branch is `mapErase_correct`/`mapInsert_correct`; here the map content). -/
theorem mapAlter_correct {m : M K V} {hm : HashMap K V} (r : Rep m hm) (k : K)
    (f : Option V → Option V) :
    Rep (match f (if mhas m k then some (mget m k) else none) with
      | none => mdel m k | some v => mset m k v) (hm.alter k f) := by
  have : (if mhas m k then some (mget m k) else none) = m k := by
    cases hk : m k <;> simp [mhas, mget, hk]
  rw [this]; exact rep_alter r k f

/- source: runtime/ts/runtime.ts
export function mapModify<K, V>(m: HashMap<K, V>, k: K, f: (v: V) => V, kf?: KeyFn<K>): HashMap<K, V> {
  return mapHas(m, k, kf) ? mapInsert(m, k, f(m.get(k) as V), kf) : m;
}
-/

theorem mapModify_correct {m : M K V} {hm : HashMap K V} (r : Rep m hm) (k : K) (f : V → V) :
    Rep (if mhas m k then mset m k (f (mget m k)) else m) (hm.modify k f) := by
  intro k'
  rw [HashMap.getElem?_modify]
  by_cases h : k' = k
  · subst h
    cases hk : m k' <;> simp [mhas, mget, mset, hk, ← r k', hk]
  · have : ¬ (k == k') = true := by simp; exact fun e => h e.symm
    split <;> simp [mset, h, this, r k']

end Correctness.Runtime.TSHashMap
