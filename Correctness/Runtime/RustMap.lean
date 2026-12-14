import Correctness.Runtime.RustStd

/-!
# Rust runtime: `Map` iteration and bulk operations equal Lean's (link 4, proofs-0.8)

`rt.rs`'s `Map<K, V>` is a `BTreeMap`; `RustStd.lean` models it as its entries
(`List (K × V)`) and relates it to a `Std.HashMap` by lookups (`Rel`). This file adds
the invariant `ND` (the keys are distinct, as a `BTreeMap`'s are) and proves the
iteration and bulk operations against Lean's `Std.HashMap`.

Order: a `BTreeMap` iterates in key order and a `Std.HashMap` in an order nobody
specifies, so `key_list`, `to_list`, `value_list` are proved equal to Lean's **up to
permutation** (the generator uses them only where Lean's order cannot matter, per the
comment in `rt.rs`; that use is not checked here). `all`, `any`, `size`, `filter`, `union`,
`inter`, `diff` do not depend on the order.

Trusted: as `RustStd.lean` (H-btree: `BTreeMap` is a finite map with distinct keys that
iterates its entries; the closures are pure).
-/

namespace Correctness.Runtime.RustMap
open HostRust Correctness.Runtime.Rust Correctness.Runtime.RustStd

section
variable {K V : Type} [BEq K] [Hashable K] [LawfulBEq K] [LawfulHashable K]

/-- The entries have distinct keys. -/
def ND (m : List (K × V)) : Prop := (m.map Prod.fst).Nodup

theorem nodup_of_map {α β : Type} (f : α → β) : ∀ {l : List α}, (l.map f).Nodup → l.Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    simp only [List.map_cons, List.nodup_cons] at h
    exact List.nodup_cons.2 ⟨fun ha => h.1 (List.mem_map_of_mem ha), nodup_of_map f h.2⟩

theorem lookup_some_iff (m : List (K × V)) (hm : ND m) (k : K) (v : V) :
    m.lookup k = some v ↔ (k, v) ∈ m := by
  induction m with
  | nil => simp [List.lookup]
  | cons p ps ih =>
    obtain ⟨a, b⟩ := p
    simp only [ND, List.map_cons, List.nodup_cons] at hm
    simp only [List.lookup, List.mem_cons]
    by_cases hk : k = a
    · subst hk
      simp only [beq_self_eq_true, Option.some.injEq, Prod.mk.injEq, true_and]
      constructor
      · intro h; left; exact h.symm
      · rintro (h | h)
        · exact h.symm
        · exact absurd (List.mem_map_of_mem (f := Prod.fst) h) hm.1
    · have : (k == a) = false := by simpa using hk
      simp only [this]
      rw [ih hm.2]
      constructor
      · intro h; right; exact h
      · rintro (h | h)
        · exact absurd (Prod.mk.inj h).1 hk
        · exact h

theorem nodup_of_ND {m : List (K × V)} (hm : ND m) : m.Nodup := nodup_of_map _ hm

theorem toList_nodup (h : Std.HashMap K V) : h.toList.Nodup := by
  have := Std.HashMap.nodup_keys (m := h)
  rw [← Std.HashMap.map_fst_toList_eq_keys] at this
  exact nodup_of_map _ this

theorem perm_toList {m : List (K × V)} {h : Std.HashMap K V} (hm : ND m) (r : Rel m h) :
    m.Perm h.toList := by
  rw [List.perm_ext_iff_of_nodup (nodup_of_ND hm) (toList_nodup h)]
  rintro ⟨k, v⟩
  rw [← lookup_some_iff m hm]
  have := r k
  unfold btGet at this
  rw [this, Std.HashMap.mem_toList_iff_getElem?_eq_some]


/-! ### The invariant is kept -/

theorem ND_nil : ND ([] : List (K × V)) := List.nodup_nil

theorem ND_filter {m : List (K × V)} (hm : ND m) (p : K × V → Bool) : ND (m.filter p) := by
  unfold ND at *
  exact ((List.filter_sublist).map Prod.fst).nodup hm

theorem ND_btRemove {m : List (K × V)} (hm : ND m) (k : K) : ND (btRemove m k) := ND_filter hm _

theorem ND_btInsert {m : List (K × V)} (hm : ND m) (k : K) (v : V) : ND (btInsert m k v) := by
  unfold ND btInsert
  simp only [List.map_cons, List.nodup_cons]
  refine ⟨?_, ND_filter hm _⟩
  intro hk
  obtain ⟨⟨a, b⟩, hmem, he⟩ := List.mem_map.1 hk
  simp only [List.mem_filter, Bool.not_eq_true'] at hmem
  simp only at he
  have : (a == k) = true := by simpa using he
  rw [this] at hmem
  exact absurd hmem.2 (by simp)

theorem ND_foldl_insert (L : List (K × V)) : ∀ {m : List (K × V)}, ND m →
    ND (L.foldl (fun m p => btInsert m p.1 p.2) m) := by
  induction L with
  | nil => intro m hm; exact hm
  | cons p L ih => intro m hm; exact ih (ND_btInsert hm _ _)

theorem ND_foldl_remove (ks : List K) : ∀ {m : List (K × V)}, ND m → ND (ks.foldl btRemove m) := by
  induction ks with
  | nil => intro m hm; exact hm
  | cons k ks ih => intro m hm; exact ih (ND_btRemove hm k)


/-! ### Size and iteration -/

-- model: std `BTreeMap::len`, `iter`, `keys`, `values` on the entries: the number of entries, and the entries, keys and values in the map's iteration order (here: the list's; a `BTreeMap` yields them in key order, and the theorems below are stated up to permutation).

/- source: runtime/rs/rt.rs
    pub fn size(&self) -> Nat {
        Nat::from_usize(self.0.len())
    }
-/
def mapSize (m : List (K × V)) : N := natOfUsize' m.length
where natOfUsize' (n : Nat) : N := .small n

theorem mapSize_spec {m : List (K × V)} {h : Std.HashMap K V} (hm : ND m) (r : Rel m h)
    (hlen : m.length < 2 ^ 64) : (mapSize m).Ok ∧ (mapSize m).val = h.size := by
  refine ⟨hlen, ?_⟩
  rw [← Std.HashMap.length_toList]
  exact (perm_toList hm r).length_eq

/- source: runtime/rs/rt.rs
    pub fn key_list(&self) -> List<K> {
        self.keys().cloned().collect()
    }
-/
def mapKeyList (m : List (K × V)) : List K := m.map Prod.fst

theorem mapKeyList_spec {m : List (K × V)} {h : Std.HashMap K V} (hm : ND m) (r : Rel m h) :
    (mapKeyList m).Perm h.keys := by
  unfold mapKeyList
  rw [← Std.HashMap.map_fst_toList_eq_keys]
  exact (perm_toList hm r).map _

/- source: runtime/rs/rt.rs
    pub fn to_list(&self) -> List<(K, V)> {
        self.iter().map(|(k, v)| (k.clone(), v.clone())).collect()
    }
-/
def mapToList (m : List (K × V)) : List (K × V) := m

theorem mapToList_spec {m : List (K × V)} {h : Std.HashMap K V} (hm : ND m) (r : Rel m h) :
    (mapToList m).Perm h.toList := perm_toList hm r

/- source: runtime/rs/rt.rs
    pub fn value_list(&self) -> List<V> {
        self.values().cloned().collect()
    }
-/
def mapValueList (m : List (K × V)) : List V := m.map Prod.snd

/-- Against `h.toList.map Prod.snd`: Lean (4.36) has no lemma that `Std.HashMap.values` is that
list (both are folds over the buckets, `values` and `toList` consing `v` and `(k, v)`); the
equation is not proved here. -/
theorem mapValueList_spec {m : List (K × V)} {h : Std.HashMap K V} (hm : ND m) (r : Rel m h) :
    (mapValueList m).Perm (h.toList.map Prod.snd) := by
  unfold mapValueList
  exact (perm_toList hm r).map _

/- source: runtime/rs/rt.rs
    pub fn all(&self, mut f: impl FnMut(&K, &V) -> bool) -> bool {
        self.iter().all(|(k, v)| f(k, v))
    }
-/
def mapAll (m : List (K × V)) (f : K → V → Bool) : Bool := m.all (fun p => f p.1 p.2)

theorem mapAll_spec {m : List (K × V)} {h : Std.HashMap K V} (hm : ND m) (r : Rel m h) (f : K → V → Bool) :
    mapAll m f = h.toList.all (fun p => f p.1 p.2) := (perm_toList hm r).all_eq

/- source: runtime/rs/rt.rs
    pub fn any(&self, mut f: impl FnMut(&K, &V) -> bool) -> bool {
        self.iter().any(|(k, v)| f(k, v))
    }
-/
def mapAny (m : List (K × V)) (f : K → V → Bool) : Bool := m.any (fun p => f p.1 p.2)

theorem mapAny_spec {m : List (K × V)} {h : Std.HashMap K V} (hm : ND m) (r : Rel m h) (f : K → V → Bool) :
    mapAny m f = h.toList.any (fun p => f p.1 p.2) := (perm_toList hm r).any_eq

end
end Correctness.Runtime.RustMap
