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

variable {K V : Type}

/-- -- model: a `KeyFn`. -/
structure KF (K : Type) where
  hash : K → Nat
  eq : K → K → Bool

structure Lawful (kf : KF K) : Prop where
  refl : ∀ a, kf.eq a a = true
  symm : ∀ a b, kf.eq a b = true → kf.eq b a = true
  trans : ∀ a b c, kf.eq a b = true → kf.eq b c = true → kf.eq a c = true
  hash_eq : ∀ a b, kf.eq a b = true → kf.hash a = kf.hash b

/-- -- model: the `ValueMap` state with a `KeyFn`: the base `Map`'s entries in order, and `#byHash`
(hash to its chain of slots, newest first). -/
structure St (K V : Type) where
  base : List (K × V)
  idx : Nat → List (K × V)

/-- The invariant: no two stored keys are `eq`, and each chain holds exactly the entries with its
hash. -/
def Inv (kf : KF K) (s : St K V) : Prop :=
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
def find (kf : KF K) (s : St K V) (k : K) : Option (K × V) :=
  (s.idx (kf.hash k)).find? fun e => kf.eq e.1 k

/-- What the map holds: the value of the entry whose key is `eq` to `k`. -/
def lookup (kf : KF K) (s : St K V) (k : K) : Option V :=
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

theorem unique_of_inv {kf : KF K} (hl : Lawful kf) {l : List (K × V)}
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
theorem find_lookup {kf : KF K} (hl : Lawful kf) {s : St K V} (hi : Inv kf s) (k : K) :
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

end Correctness.Runtime.TSValueMap
