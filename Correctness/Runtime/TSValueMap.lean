import Correctness.Runtime.TSEffects

/-!
# `runtime/ts/runtime.ts`: `ValueMap` is a map keyed by the `KeyFn`'s equality

`ValueMap extends Map` and indexes its keys by value: with a `KeyFn` `kf` in a hash table
(`#byHash`: hash to a chain of slots), without one by `keyOf` (`#byKey`). The base `Map` holds the
entries in insertion order, keyed by the stored key objects (the first one of each value); the
index finds the stored key from any equal one.

Model (trusted, `-- model:`): the state is the entry list `base` (what `super` holds, in order)
and the index. A slot is shared by the index and the base (`e.v = v; super.set(e.k, v)` changes
both), so the model updates the entry with that key in both. The base `Map` is keyed by object
identity; the stored keys of two different entries are never `eq` (the invariant), so "the entry
whose key is `e.k`" is "the entry whose key is `eq` to `k`".

Assumed of the `KeyFn` (its docstring: "`hash` agrees with `eq`"): `eq` is an equivalence and
`eq a b` gives `hash a = hash b` (`Lawful`).

Proved: `get`/`has` find exactly the entry a map from keys-up-to-`eq` would hold
(`find_lookup`), `set` and `delete` give the updated map and keep the invariant
(`set_lookup`, `delete_lookup`, `set_inv`, `delete_inv`).
-/

namespace Correctness.Runtime.TSValueMap

set_option linter.unusedSectionVars false

variable {K V H : Type} [DecidableEq H]

/-- -- model: a `KeyFn`. -/
structure KF (K H : Type) where
  hash : K → H
  eq : K → K → Bool

structure Lawful (kf : KF K H) : Prop where
  refl : ∀ a, kf.eq a a = true
  symm : ∀ a b, kf.eq a b = true → kf.eq b a = true
  trans : ∀ a b c, kf.eq a b = true → kf.eq b c = true → kf.eq a c = true
  hash_eq : ∀ a b, kf.eq a b = true → kf.hash a = kf.hash b

/-- -- model: the `ValueMap` state with a `KeyFn`: the base `Map`'s entries in order, and `#byHash`
(hash to its chain of slots, newest first). -/
structure St (K V H : Type) where
  base : List (K × V)
  idx : H → List (K × V)

/-- The invariant: no two stored keys are `eq`, and each chain holds exactly the entries with its
hash. -/
def Inv (kf : KF K H) (s : St K V H) : Prop :=
  s.base.Pairwise (fun a b => kf.eq a.1 b.1 = false) ∧
  ∀ h, (s.idx h).Perm (s.base.filter fun p => kf.hash p.1 = h)

/- source: runtime/ts/runtime.ts
  #find(k: K): Slot<K, V> | undefined {
    const kf = this.#kf;
    if (kf === undefined) return this.#byKey.get(keyOf(k));
    for (let e = this.#byHash.get(kf.hash(k)); e !== undefined; e = e.next) if (kf.eq(e.k, k)) return e;
    return undefined;
  }
-/
/-- `#find` with a `KeyFn`: the first slot of the hash's chain whose key is `eq`. -/
def find (kf : KF K H) (s : St K V H) (k : K) : Option (K × V) :=
  (s.idx (kf.hash k)).find? fun e => kf.eq e.1 k

/-- What the map holds: the value of the entry whose key is `eq` to `k`. -/
def lookup (kf : KF K H) (s : St K V H) (k : K) : Option V :=
  (s.base.find? fun p => kf.eq p.1 k).map (·.2)

theorem find_unique {P : K × V → Bool} : ∀ (l : List (K × V)),
    (∀ a ∈ l, ∀ b ∈ l, P a = true → P b = true → a = b) → ∀ x ∈ l, P x = true → l.find? P = some x
  | [], _, x, hx, _ => by cases hx
  | y :: l, hu, x, hx, hp => by
    rw [List.find?_cons]
    by_cases hy : P y = true
    · rw [hy]
      have : y = x := hu y List.mem_cons_self x hx hy hp
      rw [this]
    · have hy' : P y = false := by simpa using hy
      rw [hy']
      have hxl : x ∈ l := by
        rcases List.mem_cons.1 hx with h | h
        · rw [h] at hp; exact absurd hp hy
        · exact h
      exact find_unique l (fun a ha b hb => hu a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)) x hxl hp

theorem unique_of_inv {kf : KF K H} (hl : Lawful kf) {l : List (K × V)}
    (hp : l.Pairwise (fun a b => kf.eq a.1 b.1 = false)) (k : K) :
    ∀ a ∈ l, ∀ b ∈ l, kf.eq a.1 k = true → kf.eq b.1 k = true → a = b := by
  induction l with
  | nil => intro a ha; cases ha
  | cons y l ih =>
    intro a ha b hb ha' hb'
    have hy := List.pairwise_cons.1 hp
    rcases List.mem_cons.1 ha with rfl | ha2 <;> rcases List.mem_cons.1 hb with rfl | hb2
    · rfl
    · exfalso
      have := hy.1 b hb2
      have e := hl.trans _ _ _ ha' (hl.symm _ _ hb')
      rw [this] at e; cases e
    · exfalso
      have := hy.1 a ha2
      have e := hl.trans _ _ _ hb' (hl.symm _ _ ha')
      rw [this] at e; cases e
    · exact ih hy.2 a ha2 b hb2 ha' hb'

/-- `#find` finds the entry the abstract map has for `k` (same value). -/
theorem find_lookup {kf : KF K H} (hl : Lawful kf) {s : St K V H} (hi : Inv kf s) (k : K) :
    (find kf s k).map (·.2) = lookup kf s k := by
  unfold find lookup
  have hperm := hi.2 (kf.hash k)
  have hu := unique_of_inv hl hi.1 k
  by_cases hex : ∃ x ∈ s.base, kf.eq x.1 k = true
  · obtain ⟨x, hx, hxp⟩ := hex
    have hxc : x ∈ s.idx (kf.hash k) := by
      rw [hperm.mem_iff, List.mem_filter]
      exact ⟨hx, by simpa using hl.hash_eq _ _ hxp⟩
    have hsub : ∀ a ∈ s.idx (kf.hash k), a ∈ s.base := fun a ha => by
      rw [hperm.mem_iff, List.mem_filter] at ha; exact ha.1
    rw [find_unique _ (fun a ha b hb => hu a (hsub a ha) b (hsub b hb)) x hxc hxp,
      find_unique _ hu x hx hxp]
  · have h1 : ∀ x ∈ s.base, ¬ kf.eq x.1 k = true := fun x hx h => hex ⟨x, hx, h⟩
    have e1 : (s.base.find? fun p => kf.eq p.1 k) = none := List.find?_eq_none.2 (fun x hx => by simpa using h1 x hx)
    have e2 : ((s.idx (kf.hash k)).find? fun p => kf.eq p.1 k) = none := by
      apply List.find?_eq_none.2
      intro x hx
      rw [hperm.mem_iff, List.mem_filter] at hx
      simpa using h1 x hx.1
    rw [e1, e2]


/-- The entry with key `eq` to `k` gets value `v` (the slot `e.v = v` and `super.set(e.k, v)`). -/
def upd (kf : KF K H) (k : K) (v : V) (p : K × V) : K × V := if kf.eq p.1 k then (p.1, v) else p

/- source: runtime/ts/runtime.ts
  override set(k: K, v: V): this {
    // `super()` adds nothing, so the fields exist whenever `set` runs
    const kf = this.#kf;
    if (kf === undefined) {
      const s = keyOf(k);
      const e = this.#byKey.get(s);
      if (e !== undefined) {
        e.v = v;
        return super.set(e.k, v);
      }
      this.#byKey.set(s, { k, v, next: undefined });
      return super.set(k, v);
    }
    const h = kf.hash(k);
    const first = this.#byHash.get(h);
    for (let e = first; e !== undefined; e = e.next) {
      if (kf.eq(e.k, k)) {
        e.v = v;
        return super.set(e.k, v);
      }
    }
    this.#byHash.set(h, { k, v, next: first });
    return super.set(k, v);
  }
-/
/-- `set` with a `KeyFn`. -/
def set (kf : KF K H) (s : St K V H) (k : K) (v : V) : St K V H :=
  match find kf s k with
  | some _ =>
    { base := s.base.map (upd kf k v)
      idx := fun h => if h = kf.hash k then (s.idx h).map (upd kf k v) else s.idx h }
  | none =>
    { base := s.base ++ [(k, v)]
      idx := fun h => if h = kf.hash k then (k, v) :: s.idx h else s.idx h }

theorem upd_key (kf : KF K H) (k : K) (v : V) (p : K × V) : (upd kf k v p).1 = p.1 := by
  unfold upd; split <;> rfl

theorem upd_other {kf : KF K H} (hl : Lawful kf) (k : K) (v : V) (p : K × V) (h : kf.hash p.1 ≠ kf.hash k) :
    upd kf k v p = p := by
  unfold upd
  have : ¬ kf.eq p.1 k = true := fun e => h (hl.hash_eq _ _ e)
  simp [this]

theorem not_found_base {kf : KF K H} (hl : Lawful kf) {s : St K V H} (hi : Inv kf s) {k : K}
    (hn : find kf s k = none) : ∀ x ∈ s.base, kf.eq x.1 k = false := by
  intro x hx
  cases hc : kf.eq x.1 k with
  | false => rfl
  | true => ?_
  have hc' : kf.eq x.1 k = true := hc
  have hxc : x ∈ s.idx (kf.hash k) := by
    rw [(hi.2 (kf.hash k)).mem_iff, List.mem_filter]
    exact ⟨hx, by simpa using hl.hash_eq _ _ hc'⟩
  unfold find at hn
  have := List.find?_eq_none.1 hn x hxc
  simp [hc'] at this

theorem set_lookup {kf : KF K H} (hl : Lawful kf) {s : St K V H} (hi : Inv kf s) (k : K) (v : V) (k' : K) :
    lookup kf (set kf s k v) k' = if kf.eq k k' = true then some v else lookup kf s k' := by
  unfold set
  cases hf : find kf s k with
  | some e =>
    show ((s.base.map (upd kf k v)).find? fun p => kf.eq p.1 k').map (·.2) = _
    rw [List.find?_map]
    have hfun : ((fun p : K × V => kf.eq p.1 k') ∘ upd kf k v) = fun p => kf.eq p.1 k' := by
      funext p; simp [Function.comp, upd_key]
    rw [hfun]
    have hu := unique_of_inv hl hi.1 k'
    have hex : ∃ x ∈ s.base, kf.eq x.1 k = true := by
      have hm := List.mem_of_find?_eq_some (show (s.idx (kf.hash k)).find? (fun p => kf.eq p.1 k) = some e from hf)
      have hp := List.find?_some (show (s.idx (kf.hash k)).find? (fun p => kf.eq p.1 k) = some e from hf)
      rw [(hi.2 _).mem_iff, List.mem_filter] at hm
      exact ⟨e, hm.1, hp⟩
    obtain ⟨x, hx, hxk⟩ := hex
    unfold lookup
    cases hq : s.base.find? (fun p => kf.eq p.1 k') with
    | none =>
      have : ¬ kf.eq k k' = true := by
        intro hkk
        have := List.find?_eq_none.1 hq x hx
        simp [hl.trans _ _ _ hxk hkk] at this
      simp [this]
    | some p =>
      have hp := List.find?_some hq
      simp only [Option.map_some, Option.some.injEq]
      by_cases hkk : kf.eq k k' = true
      · have : kf.eq p.1 k = true := hl.trans _ _ _ hp (hl.symm _ _ hkk)
        simp [hkk, upd, this]
      · have : ¬ kf.eq p.1 k = true := fun h => hkk (hl.trans _ _ _ (hl.symm _ _ h) hp)
        simp [hkk, upd, this]
  | none =>
    show ((s.base ++ [(k, v)]).find? fun p => kf.eq p.1 k').map (·.2) = _
    rw [List.find?_append]
    have hnb := not_found_base hl hi hf
    unfold lookup
    cases hq : s.base.find? (fun p => kf.eq p.1 k') with
    | some p =>
      have hp := List.find?_some hq
      have hpm := List.mem_of_find?_eq_some hq
      have : ¬ kf.eq k k' = true := fun hkk => by
        have := hl.trans _ _ _ hp (hl.symm _ _ hkk)
        rw [hnb p hpm] at this; cases this
      simp [this]
    | none =>
      by_cases hkk : kf.eq k k' = true
      · simp [hkk]
      · simp [hkk]

theorem set_inv {kf : KF K H} (hl : Lawful kf) {s : St K V H} (hi : Inv kf s) (k : K) (v : V) :
    Inv kf (set kf s k v) := by
  unfold set
  cases hf : find kf s k with
  | some e =>
    refine ⟨?_, fun h => ?_⟩
    · show (s.base.map (upd kf k v)).Pairwise _
      rw [List.pairwise_map]
      exact hi.1.imp (fun {a b} hab => by simpa [upd_key] using hab)
    · show (if h = kf.hash k then (s.idx h).map (upd kf k v) else s.idx h).Perm
        ((s.base.map (upd kf k v)).filter fun p => kf.hash p.1 = h)
      rw [List.filter_map]
      have hfun : ((fun p : K × V => decide (kf.hash p.1 = h)) ∘ upd kf k v) = fun p => decide (kf.hash p.1 = h) := by
        funext p; simp [Function.comp, upd_key]
      rw [hfun]
      by_cases hh : h = kf.hash k
      · subst hh
        simp only [↓reduceIte]
        exact (hi.2 _).map _
      · simp only [hh, ↓reduceIte]
        have e : (s.base.filter fun p => decide (kf.hash p.1 = h)).map (upd kf k v) =
            s.base.filter fun p => decide (kf.hash p.1 = h) := by
          rw [List.map_congr_left (g := id), List.map_id]
          intro p hp
          rw [List.mem_filter] at hp
          exact upd_other hl k v p (by have := hp.2; simp at this; rw [this]; exact fun e => hh e)
        rw [e]; exact hi.2 h
  | none =>
    refine ⟨?_, fun h => ?_⟩
    · show (s.base ++ [(k, v)]).Pairwise _
      rw [List.pairwise_append]
      refine ⟨hi.1, List.pairwise_singleton _ _, ?_⟩
      intro a ha b hb
      rw [List.mem_singleton] at hb
      subst hb
      exact not_found_base hl hi hf a ha |> fun h => by
        cases hc : kf.eq a.1 k with
        | false => rfl
        | true => rw [hc] at h; cases h
    · show (if h = kf.hash k then (k, v) :: s.idx h else s.idx h).Perm
        ((s.base ++ [(k, v)]).filter fun p => kf.hash p.1 = h)
      rw [List.filter_append]
      by_cases hh : h = kf.hash k
      · simp only [hh, ↓reduceIte, List.filter_cons_of_pos, List.filter_nil, decide_true]
        have := hi.2 (kf.hash k)
        exact (this.cons (k, v)).trans (List.perm_append_singleton _ _).symm
      · simp only [hh, ↓reduceIte]
        have : ¬ kf.hash k = h := fun e => hh e.symm
        simp [this]
        exact hi.2 h

/- source: runtime/ts/runtime.ts
  override delete(k: K): boolean {
    const kf = this.#kf;
    if (kf === undefined) {
      const s = keyOf(k);
      const e = this.#byKey.get(s);
      if (e === undefined) return false;
      this.#byKey.delete(s);
      return super.delete(e.k);
    }
    const h = kf.hash(k);
    let prev: Slot<K, V> | undefined;
    for (let e = this.#byHash.get(h); e !== undefined; prev = e, e = e.next) {
      if (!kf.eq(e.k, k)) continue;
      if (prev !== undefined) prev.next = e.next;
      else if (e.next !== undefined) this.#byHash.set(h, e.next);
      else this.#byHash.delete(h);
      return super.delete(e.k);
    }
    return false;
  }
-/
/-- `delete` with a `KeyFn`: unlink the matching slot from its chain and delete its key from the
base. (The chain is cut at one slot; keys of the chain are pairwise not `eq`, so the entries
not `eq` to `k` are the others.) -/
def delete (kf : KF K H) (s : St K V H) (k : K) : St K V H :=
  match find kf s k with
  | none => s
  | some _ =>
    { base := s.base.filter fun p => !kf.eq p.1 k
      idx := fun h => if h = kf.hash k then (s.idx h).filter fun p => !kf.eq p.1 k else s.idx h }

theorem delete_lookup {kf : KF K H} (hl : Lawful kf) {s : St K V H} (hi : Inv kf s) (k k' : K) :
    lookup kf (delete kf s k) k' = if kf.eq k k' = true then none else lookup kf s k' := by
  unfold delete
  cases hf : find kf s k with
  | none =>
    simp only []
    have hnb := not_found_base hl hi hf
    by_cases hkk : kf.eq k k' = true
    · simp only [hkk, ↓reduceIte]
      unfold lookup
      have : (s.base.find? fun p => kf.eq p.1 k') = none := List.find?_eq_none.2 (fun x hx => by
        have h1 : ¬ kf.eq x.1 k' = true := fun h => by
          have := hl.trans _ _ _ h (hl.symm _ _ hkk)
          rw [hnb x hx] at this; cases this
        simpa using h1)
      rw [this]; rfl
    · simp [hkk]
  | some e =>
    show ((s.base.filter fun p => !kf.eq p.1 k).find? fun p => kf.eq p.1 k').map (·.2) = _
    rw [List.find?_filter]
    unfold lookup
    by_cases hkk : kf.eq k k' = true
    · have : (s.base.find? fun p => decide ((!kf.eq p.1 k) = true ∧ kf.eq p.1 k' = true)) = none := List.find?_eq_none.2 (fun x hx => by
        cases h1 : kf.eq x.1 k' with
        | false => simp
        | true => simp [hl.trans _ _ _ h1 (hl.symm _ _ hkk)])
      rw [this]; simp [hkk]
    · have hfun : (fun p : K × V => decide ((!kf.eq p.1 k) = true ∧ kf.eq p.1 k' = true)) = fun p => kf.eq p.1 k' := by
        funext p
        cases h1 : kf.eq p.1 k' with
        | false => simp
        | true =>
          have : kf.eq p.1 k = false := by
            cases h2 : kf.eq p.1 k with
            | false => rfl
            | true => exact absurd (hl.trans _ _ _ (hl.symm _ _ h2) h1) hkk
          simp [this]
      rw [hfun]; simp [hkk]

theorem delete_inv {kf : KF K H} (hl : Lawful kf) {s : St K V H} (hi : Inv kf s) (k : K) :
    Inv kf (delete kf s k) := by
  unfold delete
  cases hf : find kf s k with
  | none => exact hi
  | some e =>
    refine ⟨?_, fun h => ?_⟩
    · exact hi.1.sublist List.filter_sublist
    · show (if h = kf.hash k then (s.idx h).filter (fun p => !kf.eq p.1 k) else s.idx h).Perm
        ((s.base.filter fun p => !kf.eq p.1 k).filter fun p => kf.hash p.1 = h)
      by_cases hh : h = kf.hash k
      · simp only [hh, ↓reduceIte]
        have := (hi.2 (kf.hash k)).filter (fun p => !kf.eq p.1 k)
        refine this.trans ?_
        rw [List.filter_filter, List.filter_filter]
        subst hh
        have e : (fun p : K × V => decide (kf.hash p.1 = kf.hash k) && !kf.eq p.1 k) = fun p => decide (kf.hash p.1 = kf.hash k) && !kf.eq p.1 k := rfl
        apply List.Perm.of_eq
        apply List.filter_congr
        intro p _
        simp [Bool.and_comm]
      · simp only [hh, ↓reduceIte]
        refine (hi.2 h).trans ?_
        rw [List.filter_filter]
        apply List.Perm.of_eq
        symm
        apply List.filter_congr
        intro p _
        by_cases hp : kf.hash p.1 = h
        · have : kf.eq p.1 k = false := by
            cases h2 : kf.eq p.1 k with
            | false => rfl
            | true => exact absurd (hl.hash_eq _ _ h2) (by rw [hp]; exact fun e => hh e)
          simp [this]
        · simp [hp]

/-- A new, empty `ValueMap`. -/
def empty : St K V H := { base := [], idx := fun _ => [] }

theorem empty_inv (kf : KF K H) : Inv kf (empty : St K V H) :=
  ⟨List.Pairwise.nil, fun h => by simp [empty]⟩

/-! ## No `KeyFn`: the index is `keyOf` -/

/-- Without a `KeyFn` the same operations run on `#byKey` (`keyOf(k)` to its slot): the model is
the hash index with `keyOf` as the hash and equality of `keyOf`s as `eq` (a chain of at most one
slot). `ko` is `keyOf`, a function of the key. -/
def koKF (ko : K → String) : KF K String := ⟨ko, fun a b => decide (ko a = ko b)⟩

theorem koKF_lawful (ko : K → String) : Lawful (koKF ko) where
  refl a := by simp [koKF]
  symm a b h := by simp [koKF] at h ⊢; exact h.symm
  trans a b c h1 h2 := by simp [koKF] at h1 h2 ⊢; exact h1.trans h2
  hash_eq a b h := by simpa [koKF] using h

/-! ## `adopt`: from `keyOf` to a `KeyFn` -/

/- source: runtime/ts/runtime.ts
  adopt(kf: KeyFn<K>): void {
    if (this.#kf !== undefined) return;
    this.#kf = kf;
    if (this.#byKey.size === 0) return;
    for (const e of this.#byKey.values()) {
      if (this.#find(e.k) !== undefined) {
        throw new TypeError(`leanto: a map holds two keys that Lean's == calls equal (${keyOf(e.k)}): one has properties its type does not have; build maps of such keys with generated code, or with keys of exactly their type's fields`);
      }
      const h = kf.hash(e.k);
      this.#byHash.set(h, { k: e.k, v: e.v, next: this.#byHash.get(h) });
    }
    this.#byKey.clear();
  }
-/
/-- The loop of `adopt` over the slots `es` of `#byKey`: throws (`none`) if the new `KeyFn` calls a
slot's key equal to an earlier one's. -/
def adoptLoop (kf : KF K H) : List (K × V) → St K V H → Option (St K V H)
  | [], s => some s
  | e :: es, s =>
    match find kf s e.1 with
    | some _ => none
    | none => adoptLoop kf es
        { base := s.base, idx := fun h => if h = kf.hash e.1 then e :: s.idx h else s.idx h }

theorem adoptLoop_spec {kf : KF K H} (hl : Lawful kf) : ∀ (es done : List (K × V)) (s s' : St K V H),
    (∀ h, (s.idx h).Perm (done.filter fun p => kf.hash p.1 = h)) →
    done.Pairwise (fun a b => kf.eq a.1 b.1 = false) →
    adoptLoop kf es s = some s' →
    (∀ h, (s'.idx h).Perm ((done ++ es).filter fun p => kf.hash p.1 = h)) ∧
    (done ++ es).Pairwise (fun a b => kf.eq a.1 b.1 = false) ∧ s'.base = s.base := by
  intro es
  induction es with
  | nil =>
    intro done s s' hp hw h
    simp only [adoptLoop, Option.some.injEq] at h
    subst h
    simpa using ⟨hp, hw⟩
  | cons e es ih =>
    intro done s s' hp hw h
    simp only [adoptLoop] at h
    cases hf : find kf s e.1 with
    | some _ => rw [hf] at h; cases h
    | none =>
      rw [hf] at h
      have hnone : ∀ x ∈ done, kf.eq x.1 e.1 = false := by
        intro x hx
        have hi : Inv kf (⟨done, s.idx⟩ : St K V H) := ⟨hw, hp⟩
        exact not_found_base hl hi (k := e.1) hf x hx
      have hw' : (done ++ [e]).Pairwise (fun a b => kf.eq a.1 b.1 = false) := by
        rw [List.pairwise_append]
        refine ⟨hw, List.pairwise_singleton _ _, ?_⟩
        intro a ha b hb
        rw [List.mem_singleton] at hb; subst hb; exact hnone a ha
      have hp' : ∀ h, (((⟨s.base, fun h => if h = kf.hash e.1 then e :: s.idx h else s.idx h⟩ : St K V H)).idx h).Perm
          ((done ++ [e]).filter fun p => kf.hash p.1 = h) := by
        intro h'
        show (if h' = kf.hash e.1 then e :: s.idx h' else s.idx h').Perm _
        rw [List.filter_append]
        by_cases hh : h' = kf.hash e.1
        · simp only [hh, ↓reduceIte, List.filter_cons_of_pos, List.filter_nil, decide_true]
          rw [← hh] at *
          exact ((hp h').cons e).trans (List.perm_append_singleton _ _).symm
        · simp only [hh, ↓reduceIte]
          have : ¬ kf.hash e.1 = h' := fun e' => hh e'.symm
          simp [this]
          exact hp h'
      obtain ⟨r1, r2, r3⟩ := ih (done ++ [e]) _ s' hp' hw' h
      refine ⟨fun h' => ?_, ?_, r3⟩
      · have := r1 h'; simpa [List.append_assoc] using this
      · simpa [List.append_assoc] using r2

/-- If `adopt` does not throw, the map satisfies the invariant of the new `KeyFn`: its entries are
those of the old map (`es` is a permutation of `base`), now indexed by `kf.hash`, and no two stored
keys are `kf.eq` (otherwise it throws). -/
theorem adopt_inv {kf : KF K H} (hl : Lawful kf) {base es : List (K × V)} (hp : es.Perm base)
    {s' : St K V H} (h : adoptLoop kf es ⟨base, fun _ => []⟩ = some s') : Inv kf s' := by
  obtain ⟨r1, r2, r3⟩ := adoptLoop_spec hl es [] ⟨base, fun _ => []⟩ s' (by simp) List.Pairwise.nil h
  simp only [List.nil_append] at r1 r2
  refine ⟨?_, fun h' => ?_⟩
  · rw [r3]
    exact hp.pairwise r2 (fun {a b} h => by
      cases hb : kf.eq b.1 a.1 with
      | false => rfl
      | true => rw [hl.symm _ _ hb] at h; cases h)
  · rw [r3]; exact (r1 h').trans (hp.filter _)

end Correctness.Runtime.TSValueMap
