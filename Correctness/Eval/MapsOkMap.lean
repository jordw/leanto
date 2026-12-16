import Correctness.Eval.MapsOkPost
import Correctness.Eval.RawMap

/-!
# `MapsOk` through the evaluator's `HashMap` operations

A map is `MapsOk` when it is well formed and every value in it is (`map_iff`).
Each operation the evaluator runs on a map (`Raw.insert`, `erase`, `filter`,
`ofList`, `rawAlter`, ..., and the key normalization `mapKeyIn`) keeps that,
and every value it reads out of a map is `MapsOk`. The proofs go through `Std`'s
lookup lemmas, which ask for `EquivBEq Key` and `LawfulHashable Key`.
-/

namespace Correctness.Eval.MapsOk

open Leanto.IR Leanto.IR.Eval Correctness.Eval

variable [EquivBEq Key] [LawfulHashable Key]

/-- The values of a well-formed map, by lookup. -/
theorem vals_iff {m : Std.HashMap.Raw Key Val} (hw : m.WF) :
    (∀ p ∈ m.toList, MapsOk p.2) ↔ ∀ (k : Key) (v : Val), m[k]? = some v → MapsOk v := by
  constructor
  · intro h k v hk
    obtain ⟨k', -, hm⟩ := (Std.HashMap.Raw.getElem?_eq_some_iff_exists_beq_and_mem_toList hw).mp hk
    exact h _ hm
  · intro h p hp
    have := (Std.HashMap.Raw.mem_toList_iff_getKey?_eq_some_and_getElem?_eq_some hw).mp hp
    exact h p.1 p.2 this.2

theorem map_iff' {m : Std.HashMap.Raw Key Val} :
    MapsOk (.map m) ↔ m.WF ∧ ∀ (k : Key) (v : Val), m[k]? = some v → MapsOk v := by
  rw [map_iff]
  constructor
  · rintro ⟨hw, h⟩; exact ⟨hw, (vals_iff hw).mp h⟩
  · rintro ⟨hw, h⟩; exact ⟨hw, (vals_iff hw).mpr h⟩

omit [EquivBEq Key] [LawfulHashable Key] in
theorem ok_empty : MapsOk (.map (∅ : Std.HashMap.Raw Key Val)) :=
  map_iff.mpr ⟨Std.HashMap.Raw.WF.empty, by simp [Std.HashMap.Raw.toList_empty]⟩

theorem ok_get {m : Std.HashMap.Raw Key Val} (h : MapsOk (.map m)) {k : Key} {v : Val}
    (hk : m[k]? = some v) : MapsOk v :=
  (map_iff'.mp h).2 k v hk

theorem ok_insert {m : Std.HashMap.Raw Key Val} (h : MapsOk (.map m)) {k : Key} {v : Val}
    (hv : MapsOk v) : MapsOk (.map (m.insert k v)) := by
  obtain ⟨hw, hm⟩ := map_iff'.mp h
  refine map_iff'.mpr ⟨hw.insert, fun a w ha => ?_⟩
  rw [Std.HashMap.Raw.getElem?_insert hw] at ha
  split at ha
  · cases ha; exact hv
  · exact hm a w ha

theorem ok_insertIfNew {m : Std.HashMap.Raw Key Val} (h : MapsOk (.map m)) {k : Key} {v : Val}
    (hv : MapsOk v) : MapsOk (.map (m.insertIfNew k v)) := by
  obtain ⟨hw, hm⟩ := map_iff'.mp h
  refine map_iff'.mpr ⟨hw.insertIfNew, fun a w ha => ?_⟩
  rw [Std.HashMap.Raw.getElem?_insertIfNew hw] at ha
  split at ha
  · cases ha; exact hv
  · exact hm a w ha

theorem ok_erase {m : Std.HashMap.Raw Key Val} (h : MapsOk (.map m)) {k : Key} :
    MapsOk (.map (m.erase k)) := by
  obtain ⟨hw, hm⟩ := map_iff'.mp h
  refine map_iff'.mpr ⟨hw.erase, fun a w ha => ?_⟩
  rw [Std.HashMap.Raw.getElem?_erase hw] at ha
  split at ha
  · cases ha
  · exact hm a w ha

omit [EquivBEq Key] [LawfulHashable Key] in
theorem ok_filter {m : Std.HashMap.Raw Key Val} (h : MapsOk (.map m)) {f : Key → Val → Bool} :
    MapsOk (.map (m.filter f)) := by
  obtain ⟨hw, hm⟩ := map_iff.mp h
  refine map_iff.mpr ⟨hw.filter, fun p hp => ?_⟩
  have := (Std.HashMap.Raw.toList_filter hw).mem_iff.mp hp
  exact hm p (List.mem_filter.mp this).1

theorem ok_ofList {l : List (Key × Val)} (hl : ∀ p ∈ l, MapsOk p.2) :
    MapsOk (.map (Std.HashMap.Raw.ofList l)) := by
  rw [Std.HashMap.Raw.ofList_eq_insertMany_empty]
  have hw : (∅ : Std.HashMap.Raw Key Val).WF := Std.HashMap.Raw.WF.empty
  refine map_iff'.mpr ⟨hw.insertMany, fun a w ha => ?_⟩
  rw [Std.HashMap.Raw.getElem?_insertMany_list hw] at ha
  simp only [Std.HashMap.Raw.getElem?_empty, Option.or_none] at ha
  rw [List.findSomeRev?_eq_findSome?_reverse] at ha
  obtain ⟨p, hp, hpw⟩ := List.exists_of_findSome?_eq_some ha
  rw [List.mem_reverse] at hp
  split at hpw
  · cases hpw; exact hl p hp
  · cases hpw

omit [EquivBEq Key] [LawfulHashable Key] in
theorem values_eq (m : Std.HashMap.Raw Key Val) : m.values = m.toList.map Prod.snd := by
  simp only [Std.HashMap.Raw.values, Std.HashMap.Raw.toList,
    Std.DHashMap.Internal.Raw.values_eq_values_toListModel,
    Std.DHashMap.Internal.Raw.Const.toList_eq_toListModel_map, List.map_map]
  induction (Std.DHashMap.Internal.toListModel m.inner.buckets) with
  | nil => rfl
  | cons x xs ih => simp only [Std.Internal.List.values, ih]; rfl

omit [EquivBEq Key] [LawfulHashable Key] in
theorem ok_values {m : Std.HashMap.Raw Key Val} (h : MapsOk (.map m)) : ∀ v ∈ m.values, MapsOk v := by
  rw [values_eq]
  intro v hv
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
  exact (map_iff.mp h).2 p hp

omit [EquivBEq Key] [LawfulHashable Key] in
theorem ok_toList {m : Std.HashMap.Raw Key Val} (h : MapsOk (.map m)) : ∀ p ∈ m.toList, MapsOk p.2 :=
  (map_iff.mp h).2

theorem ok_getD {m : Std.HashMap.Raw Key Val} (h : MapsOk (.map m)) {k : Key} {d : Val}
    (hd : MapsOk d) : MapsOk (m.getD k d) := by
  rw [Std.HashMap.Raw.getD_eq_getD_getElem? (map_iff.mp h).1]
  exact mapsOk_getD (fun v hv => ok_get h hv) hd

theorem ok_getElem? {m : Std.HashMap.Raw Key Val} (h : MapsOk (.map m)) {k : Key} :
    MapsOk (.opt m[k]?) := by
  simp only [opt_iff]
  exact fun v hv => ok_get h hv

theorem ok_toList' {m : Std.HashMap.Raw Key Val} (h : MapsOk (.map m)) :
    ∀ (k : Key) (v : Val), (k, v) ∈ m.toList → MapsOk v :=
  fun _ _ hm => ok_toList h _ hm

/-- A well-formed map as a `Std.HashMap`. -/
def hmOf (m : Std.HashMap.Raw Key Val) (hw : m.WF) : Std.HashMap Key Val := ⟨⟨m.inner, hw.out⟩⟩

theorem ok_raw (hm : Std.HashMap Key Val) (h : ∀ (k : Key) (v : Val), hm[k]? = some v → MapsOk v) :
    MapsOk (.map (RawMap.raw hm)) := by
  refine map_iff.mpr ⟨⟨hm.inner.wf⟩, fun p hp => ?_⟩
  have hp' : p ∈ hm.toList := hp
  have := Std.HashMap.mem_toList_iff_getKey?_eq_some_and_getElem?_eq_some.mp hp'
  exact h p.1 p.2 this.2

theorem ok_hmOf {m : Std.HashMap.Raw Key Val} (h : MapsOk (.map m)) :
    ∀ (k : Key) (v : Val), (hmOf m (map_iff.mp h).1)[k]? = some v → MapsOk v := by
  intro k v hk
  obtain ⟨k', -, hm⟩ := Std.HashMap.getElem?_eq_some_iff_exists_beq_and_mem_toList.mp hk
  exact (map_iff.mp h).2 _ hm

/-- `rawAlter` with the new value already computed (the evaluator's `map_alter`). -/
theorem ok_rawAlter {m : Std.HashMap.Raw Key Val} (h : MapsOk (.map m)) {a : Key} {r : Option Val}
    (hr : ∀ x, r = some x → MapsOk x) : MapsOk (.map (rawAlter m a (fun _ => r))) := by
  have e : rawAlter m a (fun _ => r) = RawMap.raw ((hmOf m (map_iff.mp h).1).alter a (fun _ => r)) :=
    RawMap.rawAlter_eq (hmOf m (map_iff.mp h).1) a _
  rw [e]
  refine ok_raw _ (fun k v hk => ?_)
  rw [Std.HashMap.getElem?_alter] at hk
  split at hk
  · exact hr v hk
  · exact ok_hmOf h k v hk

theorem ok_rawModify {m : Std.HashMap.Raw Key Val} (h : MapsOk (.map m)) {a : Key} {r : Val}
    (hr : MapsOk r) : MapsOk (.map (rawModify m a (fun _ => r))) := by
  have e : rawModify m a (fun _ => r) = RawMap.raw ((hmOf m (map_iff.mp h).1).modify a (fun _ => r)) :=
    RawMap.rawModify_eq (hmOf m (map_iff.mp h).1) a _
  rw [e]
  refine ok_raw _ (fun k v hk => ?_)
  rw [Std.HashMap.getElem?_modify] at hk
  split at hk
  · simp only [Option.map_eq_some_iff] at hk
    obtain ⟨_, -, rfl⟩ := hk
    exact hr
  · exact ok_hmOf h k v hk

theorem ok_mapKeyIn {m : Std.HashMap.Raw Key Val} (h : MapsOk (.map m)) {k : Key} :
    MapsOk (.map (mapKeyIn m k).1) := by
  have hrb : ∀ t : Key, MapsOk (.map
      (if m.toList.any (fun (s, _) => !(convertKeyLike t s == s)) then
        Std.HashMap.Raw.ofList (m.toList.map fun (s, v) => (convertKeyLike t s, v)) else m)) := by
    intro t
    split
    · refine ok_ofList (fun p hp => ?_)
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact ok_toList h q hq
    · exact h
  unfold mapKeyIn
  split
  · exact hrb _
  · split
    · exact hrb _
    · exact h

theorem ok_insertNorm {m : Std.HashMap.Raw Key Val} (h : MapsOk (.map m)) {k : Key} {v : Val}
    (hv : MapsOk v) : MapsOk (.map (insertNorm m k v)) := by
  unfold insertNorm
  exact ok_insert (ok_mapKeyIn h) hv

theorem post_mapKeyOf {m : Std.HashMap.Raw Key Val} (h : MapsOk (.map m)) (kv : Val) :
    Post (mapKeyOf m kv) := by
  unfold mapKeyOf
  refine post_bind post_trivial (fun k _ => post_pure ?_)
  simp only [ok_prod, ok_hashMap]
  exact ⟨ok_mapKeyIn h, trivial⟩

end Correctness.Eval.MapsOk
