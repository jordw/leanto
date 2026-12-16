import Correctness.Eval.MapsOkPost
import Std.Data.TreeMap.Raw.Lemmas

/-!
# `MapsOk` through the evaluator's `TreeMap` operations

A `TreeMap.Raw` is `MapsOk` when it is well formed and every value in it is
(`tmap_iff`). `Std` states its `TreeMap.Raw` lemmas under `TransCmp cmp`, which
`Key.cmp` does not satisfy (it calls keys of different kinds equal), so nothing
here uses them. Instead the proofs go one level down, to `Std`'s internal trees:
the internal well-formedness predicate `Impl.WF` is closed under `insert`,
`erase` and `filter` by its constructors, without any law on the order, and the
in-order list of a rebalanced tree (`toListModel_balanceL`, ...) is the
in-order list of its parts, also without laws. So every value in the result of
an operation was in its input or was the value passed to it.

Lookups (`get?`, `getD`) are only shown to return a value of the tree; what they
return for a given key needs the order's laws and is not stated.
-/

namespace Correctness.Eval.MapsOk

open Leanto.IR Leanto.IR.Eval Correctness.Eval Std.DTreeMap.Internal

/-- The order `TreeMap.Raw Key Val Key.cmp` runs its operations with. -/
local instance ordKey : Ord Key := ⟨Key.cmp⟩

/-- `Std`'s internal tree for a `TreeMap.Raw Key Val Key.cmp`. -/
abbrev Tr := Impl Key (fun _ => Val)

/-- Every value in a tree is `MapsOk`. -/
def VOk (t : Tr) : Prop := ∀ e ∈ t.toListModel, MapsOk e.2

theorem vok_leaf : VOk (Impl.leaf : Tr) := by simp [VOk, Impl.toListModel]

theorem vok_inner {sz : Nat} {k : Key} {v : Val} {l r : Tr} :
    VOk (.inner sz k v l r) ↔ VOk l ∧ MapsOk v ∧ VOk r := by
  simp only [VOk, Impl.toListModel_inner, List.mem_append, List.mem_cons]
  constructor
  · intro h
    exact ⟨fun e he => h e (.inl he), h ⟨k, v⟩ (.inr (.inl rfl)), fun e he => h e (.inr (.inr he))⟩
  · rintro ⟨hl, hv, hr⟩ e (he | rfl | he)
    · exact hl e he
    · exact hv
    · exact hr e he

theorem vok_app {a b : Tr} {k : Key} {v : Val} {xs : List ((_ : Key) × Val)}
    (h : xs = a.toListModel ++ ⟨k, v⟩ :: b.toListModel) (ha : VOk a) (hv : MapsOk v) (hb : VOk b) :
    ∀ e ∈ xs, MapsOk e.2 := by
  subst h
  intro e he
  simp only [List.mem_append, List.mem_cons] at he
  rcases he with he | rfl | he
  · exact ha e he
  · exact hv
  · exact hb e he

theorem vok_insert {k : Key} {v : Val} (hv : MapsOk v) :
    ∀ (t : Tr) (h : t.Balanced), VOk t → VOk (t.insert k v h).impl
  | .leaf, _, _ => by
    simp only [Impl.insert]
    exact vok_inner.mpr ⟨vok_leaf, hv, vok_leaf⟩
  | .inner sz k' v' l r, h, ht => by
    obtain ⟨hl, hv', hr⟩ := vok_inner.mp ht
    simp only [Impl.insert]
    split
    · exact vok_app Impl.toListModel_balanceL (vok_insert hv l _ hl) hv' hr
    · exact vok_app Impl.toListModel_balanceR hl hv' (vok_insert hv r _ hr)
    · exact vok_inner.mpr ⟨hl, hv, hr⟩

theorem vok_glue {l r : Tr} {hl hr hlr} (h1 : VOk l) (h2 : VOk r) :
    VOk (Impl.glue l r hl hr hlr) := by
  intro e he
  rw [Impl.toListModel_glue, List.mem_append] at he
  rcases he with he | he
  · exact h1 e he
  · exact h2 e he

theorem vok_erase {k : Key} : ∀ (t : Tr) (h : t.Balanced), VOk t → VOk (t.erase k h).impl
  | .leaf, _, _ => by simp only [Impl.erase]; exact vok_leaf
  | .inner sz k' v' l r, h, ht => by
    obtain ⟨hl, hv', hr⟩ := vok_inner.mp ht
    simp only [Impl.erase]
    split
    · exact vok_app Impl.toListModel_balanceRErase (vok_erase l _ hl) hv' hr
    · exact vok_app Impl.toListModel_balanceLErase hl hv' (vok_erase r _ hr)
    · exact vok_glue hl hr

theorem vok_filter {f : (_ : Key) → Val → Bool} {t : Tr} {h} (ht : VOk t) :
    VOk (t.filter f h).impl := by
  intro e he
  rw [Impl.toListModel_filter] at he
  exact ht e (List.mem_filter.mp he).1

theorem vok_insert! {k : Key} {v : Val} (hv : MapsOk v) {t : Tr} (hw : t.WF) (ht : VOk t) :
    VOk (t.insert! k v) ∧ (t.insert! k v).WF := by
  rw [← Impl.insert_eq_insert! (h := hw.balanced)]
  exact ⟨vok_insert hv t _ ht, .insert hw⟩

theorem vok_foldl_insert! {l : List (Key × Val)} (hl : ∀ p ∈ l, MapsOk p.2) :
    ∀ {t : Tr}, t.WF → VOk t →
      VOk (l.foldl (fun acc (p : Key × Val) => acc.insert! p.1 p.2) t) ∧
        (l.foldl (fun acc (p : Key × Val) => acc.insert! p.1 p.2) t).WF := by
  induction l with
  | nil => intro t hw ht; exact ⟨ht, hw⟩
  | cons p ps ih =>
    intro t hw ht
    simp only [List.mem_cons, forall_eq_or_imp] at hl
    have := vok_insert! (k := p.1) hl.1 hw ht
    exact ih hl.2 this.2 this.1

/-! ## On `TreeMap.Raw` -/

theorem vals_eq_vok (m : Std.TreeMap.Raw Key Val Key.cmp) :
    (∀ p ∈ m.toList, MapsOk p.2) ↔ VOk m.inner.inner := by
  simp only [VOk, Std.TreeMap.Raw.toList, Std.DTreeMap.Raw.Const.toList,
    Impl.Const.toList_eq_toListModel_map, List.mem_map]
  constructor
  · intro h e he
    exact h (e.1, e.2) ⟨e, he, rfl⟩
  · rintro h p ⟨e, he, rfl⟩
    exact h e he

theorem tmap_iff' {m : Std.TreeMap.Raw Key Val Key.cmp} :
    MapsOk (.tmap m) ↔ m.inner.inner.WF ∧ VOk m.inner.inner := by
  rw [tmap_iff, vals_eq_vok]
  exact ⟨fun ⟨hw, h⟩ => ⟨hw.out.out, h⟩, fun ⟨hw, h⟩ => ⟨⟨⟨hw⟩⟩, h⟩⟩

theorem ok_tempty : MapsOk (.tmap (∅ : Std.TreeMap.Raw Key Val Key.cmp)) :=
  tmap_iff'.mpr ⟨.empty, vok_leaf⟩

theorem ok_tinsert {m : Std.TreeMap.Raw Key Val Key.cmp} (h : MapsOk (.tmap m)) {k : Key} {v : Val}
    (hv : MapsOk v) : MapsOk (.tmap (m.insert k v)) := by
  obtain ⟨hw, ht⟩ := tmap_iff'.mp h
  have := vok_insert! (k := k) hv hw ht
  exact tmap_iff'.mpr ⟨this.2, this.1⟩

theorem ok_terase {m : Std.TreeMap.Raw Key Val Key.cmp} (h : MapsOk (.tmap m)) {k : Key} :
    MapsOk (.tmap (m.erase k)) := by
  obtain ⟨hw, ht⟩ := tmap_iff'.mp h
  refine tmap_iff'.mpr ⟨?_, ?_⟩
  · show (m.inner.inner.erase! k).WF
    rw [← Impl.erase_eq_erase! (h := hw.balanced)]
    exact .erase hw
  · show VOk (m.inner.inner.erase! k)
    rw [← Impl.erase_eq_erase! (h := hw.balanced)]
    exact vok_erase _ _ ht

theorem ok_tfilter {m : Std.TreeMap.Raw Key Val Key.cmp} (h : MapsOk (.tmap m))
    {f : Key → Val → Bool} : MapsOk (.tmap (m.filter f)) := by
  obtain ⟨hw, ht⟩ := tmap_iff'.mp h
  refine tmap_iff'.mpr ⟨?_, ?_⟩
  · show (m.inner.inner.filter! f).WF
    rw [← Impl.filter_eq_filter! (h := hw.balanced)]
    exact .filter hw
  · show VOk (m.inner.inner.filter! f)
    rw [← Impl.filter_eq_filter! (h := hw.balanced)]
    exact vok_filter ht

theorem ok_tofList {l : List (Key × Val)} (hl : ∀ p ∈ l, MapsOk p.2) :
    MapsOk (.tmap (Std.TreeMap.Raw.ofList l Key.cmp)) := by
  refine tmap_iff'.mpr ?_
  show (Impl.Const.ofList l).WF ∧ VOk (Impl.Const.ofList l)
  simp only [Impl.Const.ofList, Impl.Const.insertMany_eq_foldl]
  have := vok_foldl_insert! hl (t := Impl.empty) .empty vok_leaf
  exact ⟨this.2, this.1⟩

theorem ok_ttoList {m : Std.TreeMap.Raw Key Val Key.cmp} (h : MapsOk (.tmap m)) :
    ∀ p ∈ m.toList, MapsOk p.2 :=
  (tmap_iff.mp h).2

theorem ok_tvalues {m : Std.TreeMap.Raw Key Val Key.cmp} (h : MapsOk (.tmap m)) :
    ∀ v ∈ m.values, MapsOk v := by
  intro v hv
  have ht := (tmap_iff'.mp h).2
  simp only [Std.TreeMap.Raw.values, Std.DTreeMap.Raw.values, Impl.values_eq_map_snd,
    List.mem_map] at hv
  obtain ⟨e, he, rfl⟩ := hv
  exact ht e he

theorem vok_get? {k : Key} : ∀ {t : Tr} {v : Val}, VOk t → Impl.Const.get? t k = some v → MapsOk v
  | .leaf, _, _, h => by simp [Impl.Const.get?] at h
  | .inner _ k' v' l r, v, ht, h => by
    obtain ⟨hl, hv', hr⟩ := vok_inner.mp ht
    simp only [Impl.Const.get?] at h
    split at h
    · exact vok_get? hl h
    · exact vok_get? hr h
    · cases h; exact hv'

theorem vok_getD {k : Key} {d : Val} (hd : MapsOk d) :
    ∀ {t : Tr}, VOk t → MapsOk (Impl.Const.getD t k d)
  | .leaf, _ => by simpa [Impl.Const.getD] using hd
  | .inner _ k' v' l r, ht => by
    obtain ⟨hl, hv', hr⟩ := vok_inner.mp ht
    simp only [Impl.Const.getD]
    split
    · exact vok_getD hd hl
    · exact vok_getD hd hr
    · exact hv'

theorem ok_tget? {m : Std.TreeMap.Raw Key Val Key.cmp} (h : MapsOk (.tmap m)) {k : Key} :
    MapsOk (.opt (m.get? k)) := by
  rw [opt_iff]
  intro v hv
  exact vok_get? (tmap_iff'.mp h).2 hv

theorem ok_tgetD {m : Std.TreeMap.Raw Key Val Key.cmp} (h : MapsOk (.tmap m)) {k : Key} {d : Val}
    (hd : MapsOk d) : MapsOk (m.getD k d) :=
  vok_getD hd (tmap_iff'.mp h).2

theorem ok_tget {m : Std.TreeMap.Raw Key Val Key.cmp} (h : MapsOk (.tmap m)) {k : Key} {v : Val}
    (hv : m.get? k = some v) : MapsOk v :=
  vok_get? (tmap_iff'.mp h).2 hv

theorem ok_ttoList' {m : Std.TreeMap.Raw Key Val Key.cmp} (h : MapsOk (.tmap m)) :
    ∀ (k : Key) (v : Val), (k, v) ∈ m.toList → MapsOk v :=
  fun _ _ hm => ok_ttoList h _ hm

theorem ok_tofList_unit (ks : List Key) :
    MapsOk (.tmap (Std.TreeMap.Raw.ofList (ks.map fun k => (k, Val.unit)) Key.cmp)) :=
  ok_tofList (by simp)

end Correctness.Eval.MapsOk
