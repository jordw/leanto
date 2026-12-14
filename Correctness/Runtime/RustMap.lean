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


/-! ### `filter`, `inter`, `diff` -/

theorem lookup_foldl_remove (ks : List K) : ∀ (m : List (K × V)) (a : K),
    btGet (ks.foldl btRemove m) a = if ks.any (fun k => k == a) = true then none else btGet m a := by
  induction ks with
  | nil => intro m a; simp
  | cons k ks ih =>
    intro m a
    simp only [List.foldl_cons, ih, btGet_remove, List.any_cons]
    by_cases h1 : (k == a) = true
    · simp [h1]
    · simp only [Bool.not_eq_true] at h1
      simp [h1]

theorem lookup_none_of_mem_key {m : List (K × V)} {a : K} {p : K × V} (hp : p ∈ m) (ha : p.1 = a) :
    ∃ v, m.lookup a = some v := by
  induction m with
  | nil => simp at hp
  | cons q qs ih =>
    obtain ⟨x, y⟩ := q
    simp only [List.lookup]
    by_cases hx : a = x
    · subst hx; simp
    · have : (a == x) = false := by simpa using hx
      simp only [this]
      rcases List.mem_cons.1 hp with h | h
      · subst h; exact absurd ha.symm hx
      · exact ih h

/- source: runtime/rs/rt.rs
    pub fn filter(mut self, mut f: impl FnMut(&K, &V) -> bool) -> Map<K, V> {
        let drop: Vec<K> = self.iter().filter(|(k, v)| !f(k, v)).map(|(k, _)| k.clone()).collect();
        if drop.is_empty() {
            return self;
        }
        let m = Arc::make_mut(&mut self.0);
        for k in &drop {
            m.remove(k);
        }
        self
    }
-/
def mapFilter (self : List (K × V)) (f : K → V → Bool) : List (K × V) :=
  let drop := (self.filter (fun p => !f p.1 p.2)).map Prod.fst
  if drop.isEmpty then self else drop.foldl btRemove self

theorem mapFilter_eq (self : List (K × V)) (f : K → V → Bool) :
    mapFilter self f = ((self.filter (fun p => !f p.1 p.2)).map Prod.fst).foldl btRemove self := by
  unfold mapFilter
  dsimp only
  split
  · rename_i h
    have : (self.filter (fun p => !f p.1 p.2)).map Prod.fst = [] := List.isEmpty_iff.1 h
    rw [this]; rfl
  · rfl

theorem ND_mapFilter {m : List (K × V)} (hm : ND m) (f : K → V → Bool) : ND (mapFilter m f) := by
  rw [mapFilter_eq]; exact ND_foldl_remove _ hm

theorem Rel_mapFilter {m : List (K × V)} {h : Std.HashMap K V} (hm : ND m) (r : Rel m h)
    (f : K → V → Bool) : Rel (mapFilter m f) (h.filter f) := by
  intro a
  rw [mapFilter_eq, lookup_foldl_remove, Std.HashMap.getElem?_filter', ← r a]
  cases hv : btGet m a with
  | none =>
    have : ((m.filter (fun p => !f p.1 p.2)).map Prod.fst).any (fun k => k == a) = false := by
      refine Bool.eq_false_iff.2 (fun hany => ?_)
      obtain ⟨k, hk, hka⟩ := List.any_eq_true.1 hany
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hk
      have hpm := (List.mem_filter.1 hp).1
      obtain ⟨v, hv'⟩ := lookup_none_of_mem_key hpm (by simpa using hka)
      unfold btGet at hv
      rw [hv] at hv'; simp at hv'
    simp [this]
  | some v =>
    have hmem : (a, v) ∈ m := (lookup_some_iff m hm a v).1 hv
    have key : ((m.filter (fun p => !f p.1 p.2)).map Prod.fst).any (fun k => k == a) = !(f a v) := by
      by_cases hf : f a v = true
      · simp only [hf, Bool.not_true]
        refine Bool.eq_false_iff.2 (fun hany => ?_)
        obtain ⟨k, hk, hka⟩ := List.any_eq_true.1 hany
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hk
        obtain ⟨hpm, hpf⟩ := List.mem_filter.1 hp
        have hpa : p.1 = a := by simpa using hka
        have : p = (a, v) := by
          have := (lookup_some_iff m hm p.1 p.2).2 hpm
          rw [hpa] at this
          unfold btGet at hv
          rw [hv] at this
          have h2 := Option.some.inj this
          ext
          · exact hpa
          · exact h2.symm
        rw [this] at hpf
        simp [hf] at hpf
      · simp only [Bool.not_eq_true] at hf
        simp only [hf, Bool.not_false]
        refine List.any_eq_true.2 ⟨a, List.mem_map.2 ⟨(a, v), List.mem_filter.2 ⟨hmem, by simp [hf]⟩, rfl⟩, by simp⟩
    rw [key]
    by_cases hf : f a v = true
    · simp [hf, Option.filter_some]
    · simp only [Bool.not_eq_true] at hf
      simp [hf, Option.filter_some]


/- source: runtime/rs/rt.rs
    pub fn inter(self, o: &Map<K, V>) -> Map<K, V> {
        self.filter(|k, _| o.contains_key(k))
    }
-/
def mapInter (self o : List (K × V)) : List (K × V) := mapFilter self (fun k _ => (btGet o k).isSome)

/- source: runtime/rs/rt.rs
    pub fn diff(self, o: &Map<K, V>) -> Map<K, V> {
        self.filter(|k, _| !o.contains_key(k))
    }
-/
def mapDiff (self o : List (K × V)) : List (K × V) := mapFilter self (fun k _ => !(btGet o k).isSome)

theorem isSome_btGet {o : List (K × V)} {ho : Std.HashMap K V} (r : Rel o ho) (k : K) :
    (btGet o k).isSome = ho.contains k := by
  rw [r k, Std.HashMap.contains_eq_isSome_getElem?]

theorem Rel_mapInter {m o : List (K × V)} {h ho : Std.HashMap K V} (hm : ND m) (r : Rel m h) (ro : Rel o ho) :
    Rel (mapInter m o) (h.filter fun k _ => ho.contains k) := by
  have : (fun k (_ : V) => (btGet o k).isSome) = fun k _ => ho.contains k := by
    funext k _; exact isSome_btGet ro k
  unfold mapInter; rw [this]; exact Rel_mapFilter hm r _

theorem Rel_mapDiff {m o : List (K × V)} {h ho : Std.HashMap K V} (hm : ND m) (r : Rel m h) (ro : Rel o ho) :
    Rel (mapDiff m o) (h.filter fun k _ => !ho.contains k) := by
  have : (fun k (_ : V) => !(btGet o k).isSome) = fun k _ => !ho.contains k := by
    funext k _; rw [isSome_btGet ro k]
  unfold mapDiff; rw [this]; exact Rel_mapFilter hm r _

/-! ### `union` -/

theorem foldl_insert_lookup (L : List (K × V)) (hL : ND L) : ∀ (m : List (K × V)) (a : K),
    btGet (L.foldl (fun m p => btInsert m p.1 p.2) m) a =
      match L.lookup a with | some v => some v | none => btGet m a := by
  induction L with
  | nil => intro m a; simp [List.lookup]
  | cons p L ih =>
    obtain ⟨k, v⟩ := p
    intro m a
    simp only [ND, List.map_cons, List.nodup_cons] at hL
    simp only [List.foldl_cons]
    rw [ih hL.2 _ a, btGet_insert]
    simp only [List.lookup]
    by_cases hk : a = k
    · subst hk
      have : L.lookup a = none := by
        cases hl : L.lookup a with
        | none => rfl
        | some w =>
          exfalso
          have := (lookup_some_iff L hL.2 a w).1 hl
          exact hL.1 (List.mem_map_of_mem (f := Prod.fst) this)
      simp [this]
    · have h1 : (a == k) = false := by simpa using hk
      have h2 : (k == a) = false := by simpa using Ne.symm hk
      simp [h1, h2]

theorem foldl_hinsert_lookup (L : List (K × V)) (hL : ND L) : ∀ (h : Std.HashMap K V) (a : K),
    (L.foldl (fun acc p => acc.insert p.1 p.2) h)[a]? =
      match L.lookup a with | some v => some v | none => h[a]? := by
  induction L with
  | nil => intro m a; simp [List.lookup]
  | cons p L ih =>
    obtain ⟨k, v⟩ := p
    intro m a
    simp only [ND, List.map_cons, List.nodup_cons] at hL
    simp only [List.foldl_cons]
    rw [ih hL.2 _ a, Std.HashMap.getElem?_insert]
    simp only [List.lookup]
    by_cases hk : a = k
    · subst hk
      have : L.lookup a = none := by
        cases hl : L.lookup a with
        | none => rfl
        | some w =>
          exfalso
          have := (lookup_some_iff L hL.2 a w).1 hl
          exact hL.1 (List.mem_map_of_mem (f := Prod.fst) this)
      simp [this]
    · have h1 : (a == k) = false := by simpa using hk
      have h2 : (k == a) = false := by simpa using Ne.symm hk
      simp [h1, h2]

theorem lookup_toList (ho : Std.HashMap K V) (a : K) : ho.toList.lookup a = ho[a]? := by
  cases hv : ho[a]? with
  | some v =>
    exact (lookup_some_iff _ (by
      have := Std.HashMap.nodup_keys (m := ho)
      rw [← Std.HashMap.map_fst_toList_eq_keys] at this
      exact this) a v).2 (Std.HashMap.mem_toList_iff_getElem?_eq_some.2 hv)
  | none =>
    cases hl : ho.toList.lookup a with
    | none => rfl
    | some w =>
      exfalso
      have := (lookup_some_iff _ (by
        have := Std.HashMap.nodup_keys (m := ho)
        rw [← Std.HashMap.map_fst_toList_eq_keys] at this
        exact this) a w).1 hl
      have := Std.HashMap.mem_toList_iff_getElem?_eq_some.1 this
      rw [hv] at this; simp at this

/- source: runtime/rs/rt.rs
    pub fn union(mut self, o: &Map<K, V>) -> Map<K, V> {
        if !o.is_empty() {
            let m = Arc::make_mut(&mut self.0);
            for (k, v) in o.iter() {
                m.insert(k.clone(), v.clone());
            }
        }
        self
    }
-/
def mapUnion (self o : List (K × V)) : List (K × V) :=
  if !o.isEmpty then o.foldl (fun m p => btInsert m p.1 p.2) self else self

theorem mapUnion_eq (self o : List (K × V)) : mapUnion self o = o.foldl (fun m p => btInsert m p.1 p.2) self := by
  unfold mapUnion
  cases o <;> simp

theorem ND_mapUnion {m o : List (K × V)} (hm : ND m) : ND (mapUnion m o) := by
  rw [mapUnion_eq]; exact ND_foldl_insert o hm

/-- Lean's union as the evaluator computes it: insert every entry of `n` into `m`. -/
theorem Rel_mapUnion {m o : List (K × V)} {h ho : Std.HashMap K V} (ho' : ND o) (r : Rel m h) (ro : Rel o ho) :
    Rel (mapUnion m o) (ho.toList.foldl (fun acc p => acc.insert p.1 p.2) h) := by
  intro a
  rw [mapUnion_eq, foldl_insert_lookup o ho' _ a,
    foldl_hinsert_lookup ho.toList (by
      have := Std.HashMap.nodup_keys (m := ho)
      rw [← Std.HashMap.map_fst_toList_eq_keys] at this
      exact this) _ a, lookup_toList, ← ro a, ← r a]
  rfl


/-! ### Sets (`Map<K, ()>`) -/

/- source: runtime/rs/rt.rs
    pub fn set_filter(self, mut p: impl FnMut(&K) -> bool) -> Map<K, ()> {
        self.filter(|k, _| p(k))
    }
-/
def mapSetFilter (self : List (K × Unit)) (p : K → Bool) : List (K × Unit) := mapFilter self (fun k _ => p k)

theorem Rel_mapSetFilter {m : List (K × Unit)} {h : Std.HashMap K Unit} (hm : ND m) (r : Rel m h) (p : K → Bool) :
    Rel (mapSetFilter m p) (h.filter fun k _ => p k) := Rel_mapFilter hm r _

/- source: runtime/rs/rt.rs
    pub fn set_all(&self, p: impl FnMut(&K) -> bool) -> bool {
        self.keys().all(p)
    }
-/
def mapSetAll (self : List (K × Unit)) (p : K → Bool) : Bool := (self.map Prod.fst).all p

theorem mapSetAll_spec {m : List (K × Unit)} {h : Std.HashMap K Unit} (hm : ND m) (r : Rel m h) (p : K → Bool) :
    mapSetAll m p = h.toList.all (fun x => p x.1) := by
  unfold mapSetAll
  rw [List.all_map]
  exact (perm_toList hm r).all_eq

/- source: runtime/rs/rt.rs
    pub fn set_any(&self, p: impl FnMut(&K) -> bool) -> bool {
        self.keys().any(p)
    }
-/
def mapSetAny (self : List (K × Unit)) (p : K → Bool) : Bool := (self.map Prod.fst).any p

theorem mapSetAny_spec {m : List (K × Unit)} {h : Std.HashMap K Unit} (hm : ND m) (r : Rel m h) (p : K → Bool) :
    mapSetAny m p = h.toList.any (fun x => p x.1) := by
  unfold mapSetAny
  rw [List.any_map]
  exact (perm_toList hm r).any_eq

/- source: runtime/rs/rt.rs
    pub fn set_insert_many(mut self, xs: List<K>) -> Map<K, ()> {
        if !xs.is_empty() {
            let m = Arc::make_mut(&mut self.0);
            for x in xs.into_iter() {
                m.insert(x, ());
            }
        }
        self
    }
-/
def mapSetInsertMany (self : List (K × Unit)) (xs : List K) : List (K × Unit) :=
  if !xs.isEmpty then xs.foldl (fun m x => btInsert m x ()) self else self

theorem mapSetInsertMany_eq (self : List (K × Unit)) (xs : List K) :
    mapSetInsertMany self xs = xs.foldl (fun m x => btInsert m x ()) self := by
  unfold mapSetInsertMany; cases xs <;> simp

theorem ND_mapSetInsertMany {m : List (K × Unit)} (hm : ND m) (xs : List K) : ND (mapSetInsertMany m xs) := by
  rw [mapSetInsertMany_eq]
  induction xs generalizing m with
  | nil => exact hm
  | cons x xs ih => exact ih (ND_btInsert hm _ _)

theorem Rel_mapSetInsertMany {m : List (K × Unit)} {h : Std.HashMap K Unit} (r : Rel m h) (xs : List K) :
    Rel (mapSetInsertMany m xs) (xs.foldl (fun acc x => acc.insert x ()) h) := by
  rw [mapSetInsertMany_eq]
  induction xs generalizing m h with
  | nil => exact r
  | cons x xs ih => exact ih (Rel_insert r x ())


/-! ### The invariant is closed under the operations of `RustStd.lean` -/

theorem ND_mapInsertIfNew {m : List (K × V)} (hm : ND m) (k : K) (v : V) : ND (mapInsertIfNew m k v) := by
  unfold mapInsertIfNew; split
  · exact hm
  · exact ND_btInsert hm _ _

theorem ND_mapErase {m : List (K × V)} (hm : ND m) (k : K) : ND (mapErase m k) := by
  unfold mapErase; split
  · exact ND_btRemove hm _
  · exact hm

theorem ND_mapAlter (unique : Bool) {m : List (K × V)} (hm : ND m) (k : K) (f : Option V → Option V) :
    ND (mapAlter unique m k f) := by
  unfold mapAlter
  cases unique <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · cases f (btGet m k) with
    | none => exact ND_mapErase hm k
    | some v => exact ND_btInsert hm _ _
  · cases f (btGet m k) with
    | none => exact ND_btRemove hm k
    | some v => exact ND_btInsert (ND_btRemove hm k) _ _

theorem ND_mapModify (unique : Bool) {m : List (K × V)} (hm : ND m) (k : K) (f : V → V) :
    ND (mapModify unique m k f) := by
  unfold mapModify
  cases unique <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · cases btGet m k with
    | none => exact hm
    | some v => exact ND_btInsert hm _ _
  · cases btGet m k with
    | none => exact hm
    | some v => exact ND_btInsert (ND_btRemove hm k) _ _

theorem ND_mapInsertMany {m : List (K × V)} (hm : ND m) (kvs : List (K × V)) : ND (mapInsertMany m kvs) := by
  unfold mapInsertMany; split
  · exact ND_foldl_insert kvs hm
  · exact hm

end
end Correctness.Runtime.RustMap
