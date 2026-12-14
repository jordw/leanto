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

/-- -- model: `for (const [k, v] of es) d.set(k, v)`. -/
def setAll (d : M K V) (es : List (K × V)) : M K V := es.foldl (fun d p => mset d p.1 p.2) d

theorem setAll_spec (es : List (K × V)) (hn : (es.map Prod.fst).Nodup) : ∀ (d : M K V) (k : K),
    (∀ v, (k, v) ∈ es → setAll d es k = some v) ∧ ((∀ w, (k, w) ∉ es) → setAll d es k = d k) := by
  induction es with
  | nil => intro d k; simp [setAll]
  | cons p rest ih =>
    intro d k
    have hn' : (rest.map Prod.fst).Nodup := (List.nodup_cons.1 (by simpa using hn)).2
    have hp : p.1 ∉ rest.map Prod.fst := by
      have := List.nodup_cons.1 (by simpa using hn : (p.1 :: rest.map Prod.fst).Nodup)
      exact this.1
    obtain ⟨a, b⟩ := p
    simp only [setAll, List.foldl_cons] at *
    have ih' := ih hn' (mset d a b) k
    refine ⟨fun v hv => ?_, fun hno => ?_⟩
    · rcases List.mem_cons.1 hv with h | h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        have : ∀ w, (k, w) ∉ rest := fun w hw => hp (List.mem_map.2 ⟨_, hw, rfl⟩)
        rw [ih'.2 this]; simp [mset]
      · exact ih'.1 v h
    · have h1 : ∀ w, (k, w) ∉ rest := fun w hw => hno w (List.mem_cons_of_mem _ hw)
      rw [ih'.2 h1]
      have : k ≠ a := fun h => hno b (by rw [h]; exact List.mem_cons_self)
      simp [mset, this]

/-- Pointwise, the result of `setAll` on an enumeration `es` of `mb` is `mb`'s entry, else `d`'s. -/
theorem setAll_enum {d mb : M K V} {es} (h : Enum mb es) (k : K) :
    setAll d es k = (mb k).or (d k) := by
  cases hk : mb k with
  | some v => simp [(setAll_spec es h.1 d k).1 v ((h.2 k v).1 hk)]
  | none =>
    have : ∀ w, (k, w) ∉ es := fun w hw => by have := (h.2 k w).2 hw; rw [hk] at this; cases this
    simp [(setAll_spec es h.1 d k).2 this]

/- source: runtime/ts/runtime.ts
export function mapUnion<K, V>(a: HashMap<K, V>, b: HashMap<K, V>, kf?: KeyFn<K>): HashMap<K, V> {
  if (b.size === 0) return a;
  const entries = [...b];
  // object keys from the entries themselves: `b` may hold them in a plain
  // `Map` (a host map past the `HashMap` brand)
  return PMap.edit(a, byValue(b) || entries.some(([k]) => isObjectKey(k)), (set) => {
    for (const [k, v] of entries) set(k, v);
  }, kf);
}
-/

/-- `mapUnion`: the entries of `b` set over `a` (on a key in both, `b`'s value) are
`a.insertMany b.toList`, which is what `Std`'s union does. An empty `b` returns `a`, and then
`setAll` changes nothing. -/
theorem mapUnion_correct {ma mb : M K V} {ha hb : HashMap K V} (ra : Rep ma ha) (rb : Rep mb hb)
    {es} (h : Enum mb es) : Rep (setAll ma es) (ha.insertMany hb.toList) := by
  intro k
  rw [setAll_enum h k, rb k, ra k]
  by_cases hc : hb.contains k = true
  · obtain ⟨v, hv⟩ : ∃ v, hb[k]? = some v := by
      rw [HashMap.contains_eq_isSome_getElem?] at hc; exact Option.isSome_iff_exists.1 hc
    rw [hv]
    have := HashMap.getElem?_insertMany_list_of_mem (m := ha) (l := hb.toList) (k := k) (k' := k)
      (by simp) (HashMap.distinct_keys_toList) (HashMap.mem_toList_iff_getElem?_eq_some.2 hv) (v := v)
    rw [this]; rfl
  · have hn : hb[k]? = none := by
      rw [HashMap.contains_eq_isSome_getElem?] at hc; simpa using hc
    rw [hn, HashMap.getElem?_insertMany_list_of_contains_eq_false]
    · rfl
    · simp only [List.contains_eq_any_beq, List.any_eq_false]
      intro p hp
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.1 hp
      have := (HashMap.mem_toList_iff_getElem?_eq_some (m := hb)).1 hab
      intro hbeq
      have : k = a := by simpa using hbeq
      subst this; rw [hn] at *; simp_all

/- source: runtime/ts/runtime.ts
export function mapFilter<K, V>(f: (k: K, v: V) => boolean, m: HashMap<K, V>, kf?: KeyFn<K>): HashMap<K, V> {
  if (kf !== undefined) adopt(m, kf);
  const out = byValue(m) ? new ValueMap<K, V>(undefined, kf ?? kfOf(m)) : new Map<K, V>();
  for (const [k, v] of m) if (f(k, v)) out.set(k, v);
  return new PMap(out);
}
-/

/-- -- model: the new `Map` after `for (const [k, v] of m) if (f(k, v)) out.set(k, v)`. -/
def filterMap' (f : K → V → Bool) (es : List (K × V)) : M K V :=
  setAll (fun _ => none) (es.filter fun p => f p.1 p.2)

/-- `mapFilter` is `Std.HashMap.filter`. -/
theorem mapFilter_correct {m : M K V} {hm : HashMap K V} (r : Rep m hm) {es} (h : Enum m es)
    (f : K → V → Bool) : Rep (filterMap' f es) (hm.filter f) := by
  intro k
  rw [HashMap.getElem?_filter']
  have hnd : ((es.filter fun p => f p.1 p.2).map Prod.fst).Nodup :=
    (List.Nodup.sublist ((List.filter_sublist).map _) h.1)
  unfold filterMap'
  cases hk : m k with
  | none =>
    have : ∀ w, (k, w) ∉ es.filter (fun p => f p.1 p.2) := fun w hw => by
      have := (h.2 k w).2 (List.mem_filter.1 hw).1; rw [hk] at this; cases this
    rw [(setAll_spec _ hnd _ k).2 this, ← r k, hk]; rfl
  | some v =>
    rw [← r k, hk]
    by_cases hf : f k v = true
    · rw [(setAll_spec _ hnd _ k).1 v (List.mem_filter.2 ⟨(h.2 k v).1 hk, hf⟩)]
      simp [Option.filter, hf]
    · have : ∀ w, (k, w) ∉ es.filter (fun p => f p.1 p.2) := fun w hw => by
        obtain ⟨hm1, hm2⟩ := List.mem_filter.1 hw
        have : m k = some w := (h.2 k w).2 hm1
        rw [hk] at this; cases this; exact hf hm2
      rw [(setAll_spec _ hnd _ k).2 this]; simp [Option.filter, hf]

/- source: runtime/ts/runtime.ts
export function mapInter<K, V>(a: HashMap<K, V>, b: HashMap<K, V>, kf?: KeyFn<K>): HashMap<K, V> {
  if (kf !== undefined) adopt(b, kf);
  return mapFilter((k: K) => b.has(k), a, kf);
}
-/

/-- `mapInter` is `mapFilter` with `b.has`: `a.filter (fun k _ => b.contains k)`. -/
theorem mapInter_correct {ma mb : M K V} {ha hb : HashMap K V} (ra : Rep ma ha) (rb : Rep mb hb)
    {es} (h : Enum ma es) :
    Rep (filterMap' (fun k _ => mhas mb k) es) (ha.filter fun k _ => hb.contains k) := by
  have := mapFilter_correct ra h (fun k _ => mhas mb k)
  have e : (fun (k : K) (_ : V) => mhas mb k) = fun k _ => hb.contains k := by
    funext k _; exact mapHas_correct rb k
  rw [e] at this ⊢; exact this

/- source: runtime/ts/runtime.ts
export function mapDiff<K, V>(a: HashMap<K, V>, b: HashMap<K, V>, kf?: KeyFn<K>): HashMap<K, V> {
  if (kf !== undefined) adopt(b, kf);
  return mapFilter((k: K) => !b.has(k), a, kf);
}
-/

/-- `mapDiff`: `a.filter (fun k _ => !b.contains k)`. -/
theorem mapDiff_correct {ma mb : M K V} {ha hb : HashMap K V} (ra : Rep ma ha) (rb : Rep mb hb)
    {es} (h : Enum ma es) :
    Rep (filterMap' (fun k _ => !mhas mb k) es) (ha.filter fun k _ => !hb.contains k) := by
  have := mapFilter_correct ra h (fun k _ => !mhas mb k)
  have e : (fun (k : K) (_ : V) => !mhas mb k) = fun k _ => !hb.contains k := by
    funext k _; rw [mapHas_correct rb k]
  rw [e] at this ⊢; exact this

/- source: runtime/ts/runtime.ts
export function setEq<K>(a: ReadonlyMap<K, undefined>, b: ReadonlyMap<K, undefined>, kf?: KeyFn<K>): boolean {
  if (kf !== undefined) adopt(b, kf);
  if (a.size !== b.size) return false;
  return !PMap.some(a, (k) => !b.has(k));
}
-/

/-- `setEq`: the same size, and every element of `a` in `b`. (`a.size` is the number of entries.) -/
theorem setEq_correct {ma mb : M K V} {ha hb : HashMap K V} (ra : Rep ma ha) (rb : Rep mb hb)
    {esa esb} (hA : Enum ma esa) (hB : Enum mb esb) :
    (decide (esa.length = esb.length) && !some' esa fun k _ => !mhas mb k) =
      (ha.size == hb.size && ha.toList.all fun p => hb.contains p.1) := by
  have l1 : esa.length = ha.size := by
    rw [← HashMap.length_toList, (enum_perm hA (enum_of_rep ra)).length_eq]
  have l2 : esb.length = hb.size := by
    rw [← HashMap.length_toList, (enum_perm hB (enum_of_rep rb)).length_eq]
  rw [l1, l2]
  have := mapAll_correct ra hA (fun k _ => mhas mb k)
  rw [this]
  simp only [mapHas_correct rb]
  rfl

end Correctness.Runtime.TSHashMap
