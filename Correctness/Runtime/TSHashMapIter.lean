import Correctness.Runtime.TSHashMapMore

/-!
# `runtime/ts/runtime.ts`: the `HashMap` functions that walk the entries

`mapAny`, `mapAll`, `mapFilter`, `mapUnion`, `mapInter`, `mapDiff` and `setEq` iterate a host
`Map` (`for (const [k, v] of m)`). Model (trusted, `-- model:`): iterating a `Map` visits each
entry once, in some order (ECMA-262 24.1.3: insertion order; the proofs do not use it): the
iteration is a list `es` of the entries, `Enum m es`, with distinct keys and `(k, v) ∈ es` exactly
when the map holds `k ↦ v`. Every result is independent of the order, as the theorems say, by
comparing with `Std.HashMap.toList`.
-/

namespace Correctness.Runtime.TSHashMap

open Std

variable {K V : Type} [DecidableEq K] [Inhabited V] [BEq K] [Hashable K] [LawfulBEq K]
  [LawfulHashable K]

set_option linter.unusedSectionVars false

/-- -- model: `es` is the entries `for (const [k, v] of m)` visits. -/
def Enum (m : M K V) (es : List (K × V)) : Prop :=
  (es.map Prod.fst).Nodup ∧ ∀ k v, m k = some v ↔ (k, v) ∈ es

theorem enum_of_rep {m : M K V} {hm : HashMap K V} (r : Rep m hm) : Enum m hm.toList := by
  refine ⟨?_, fun k v => ?_⟩
  · have := HashMap.distinct_keys_toList (m := hm)
    rw [List.Nodup, List.pairwise_map]
    refine this.imp fun {a b} h hab => ?_
    rw [hab] at h; simp at h
  · rw [HashMap.mem_toList_iff_getElem?_eq_some, r k]

theorem enum_perm {m : M K V} {es es' : List (K × V)} (h : Enum m es) (h' : Enum m es') :
    es.Perm es' := by
  have nd : ∀ l : List (K × V), (l.map Prod.fst).Nodup → l.Nodup := by
    intro l hl
    rw [List.Nodup, List.pairwise_map] at hl
    exact hl.imp fun {a b} h hab => h (by rw [hab])
  have n1 : es.Nodup := nd _ h.1
  have n2 : es'.Nodup := nd _ h'.1
  rw [List.perm_ext_iff_of_nodup n1 n2]
  intro p
  rw [← h.2 p.1 p.2, ← h'.2 p.1 p.2]

/- source: runtime/ts/runtime.ts
export function mapAny<K, V>(m: HashMap<K, V>, f: (k: K, v: V) => boolean): boolean {
  return PMap.some(m, f);
}
-/
/- source: runtime/ts/runtime.ts
export function mapAll<K, V>(m: HashMap<K, V>, f: (k: K, v: V) => boolean): boolean {
  return !PMap.some(m, (k, v) => !f(k, v));
}
-/

/-- -- model: `PMap.some(m, f)`: `f` on the entries in turn, stopping at the first `true`. -/
def some' (es : List (K × V)) (f : K → V → Bool) : Bool := es.any fun p => f p.1 p.2

/-- `mapAny` is "some entry satisfies `f`": it equals `any` over `Std`'s `toList`, whatever the
iteration order. -/
theorem mapAny_correct {m : M K V} {hm : HashMap K V} (r : Rep m hm) {es} (h : Enum m es)
    (f : K → V → Bool) : some' es f = hm.toList.any fun p => f p.1 p.2 :=
  (enum_perm h (enum_of_rep r)).any_eq

theorem mapAll_correct {m : M K V} {hm : HashMap K V} (r : Rep m hm) {es} (h : Enum m es)
    (f : K → V → Bool) : (!some' es fun k v => !f k v) = hm.toList.all fun p => f p.1 p.2 := by
  unfold some'
  rw [(enum_perm h (enum_of_rep r)).any_eq]
  simp [List.all_eq_not_any_not]

end Correctness.Runtime.TSHashMap
