import Correctness.Eval.KeyBEq

/-!
# The Ruby runtime's `PMap`: every version keeps its map

Generated Ruby's `HashMap`/`HashSet` is a `PMap` (runtime/rb/lib/leanto/runtime.rb):
the newest version of a line of updates holds the entries in a mutable `Hash`; an
update changes that `Hash` in place, hands it to the new version, and leaves the old
version a note of how to undo the change. Reading an old version rebuilds its entries
(`own`) from the newest by the notes.

This file models a heap of `Hash` objects and `PMap` versions and proves the property
generated code relies on, **persistence**: an update, or a read that rebuilds a version,
leaves every version reading as the same map (`den`, up to lookups: `HEq`). A restored
key is re-appended, so an old version's insertion order can differ; the order of
iteration is not claimed (the links leave order-dependent operations out).

The model is sequential: `Mutex#synchronize` runs its block, and a lock-free read of the
newest version reads its `Hash` (`@data.equal?(d)` holds when no other thread updates).
-/

namespace Correctness.Runtime.RubyPMap

variable {K V : Type} [DecidableEq K]

/-! ## `Hash` -/

/-- A Ruby `Hash`'s entries, in insertion order (its keys are distinct). -/
abbrev RH (K V : Type) := List (K × V)

-- model: `Hash#fetch(k, d)`, `#[]`, `#key?` find the entry of key `k` (Ruby docs, Hash,
-- "Hash Keys": keys compare by `eql?`, here the key type's equality).
def hGet : RH K V → K → Option V
  | [], _ => none
  | (a, b) :: h, k => if a = k then some b else hGet h k

def hKey (h : RH K V) (k : K) : Bool := (hGet h k).isSome

-- model: `h[k] = v` replaces the value of a present key in place, else adds the entry
-- at the end (Ruby docs, Hash#[]=: "entry order" is insertion order).
def hSet : RH K V → K → V → RH K V
  | [], k, v => [(k, v)]
  | (a, b) :: h, k, v => if a = k then (a, v) :: h else (a, b) :: hSet h k v

-- model: `h.delete(k)` removes the entry of `k` (Ruby docs, Hash#delete).
def hDel : RH K V → K → RH K V
  | [], _ => []
  | (a, b) :: h, k => if a = k then hDel h k else (a, b) :: hDel h k

-- model: `h.except(*ks)` is a new Hash without the entries of `ks` (Hash#except);
-- `h.merge!(s.to_h)` sets each pair of `s` in order (Hash#merge!, Array#to_h: a later
-- pair of a repeated key wins, which setting in order also gives).
def hExcept (h : RH K V) (ks : List K) : RH K V := ks.foldl hDel h
def hMerge (h : RH K V) (s : List (K × V)) : RH K V := s.foldl (fun h p => hSet h p.1 p.2) h

/-- Two `Hash`es with the same lookups. -/
def HEq (a b : RH K V) : Prop := ∀ k, hGet a k = hGet b k

/-! ## The heap -/

/-- An undo note, `[k, had, x]`: the key, whether it was present, and its value then
(`nil` when absent). -/
abbrev Note (K V : Type) := K × Bool × V

/-- A `PMap` version's instance variables (`@lock` is the sequential model's no-op). -/
structure Ver (K V : Type) where
  data : Option Nat
  succ : Option Nat
  notes : List (Note K V)
  run : Nat
  frozen : Bool

/-- `Hash` objects and `PMap` versions by object id. -/
structure Heap (K V : Type) where
  hs : Nat → RH K V
  vs : Nat → Option (Ver K V)
  nh : Nat
  nv : Nat

/-- Restore one note: `had ? d[k] = x : d.delete(k)`. -/
def restore (d : RH K V) : Note K V → RH K V
  | (k, true, x) => hSet d k x
  | (k, false, _) => hDel d k

/-- `u.reverse_each { |k, had, x| … }`. -/
def undo (u : List (Note K V)) (d : RH K V) : RH K V := u.reverse.foldl restore d

/-- What version `v` reads as: its `Hash`, or its successor's map with its notes undone
(`fuel` bounds the walk; `Inv` makes `H.nv` enough). -/
def den (H : Heap K V) : Nat → Nat → Option (RH K V)
  | 0, _ => none
  | n + 1, v => match H.vs v with
    | none => none
    | some ver => match ver.data, ver.succ with
      | some d, _ => some (H.hs d)
      | none, some s => (den H n s).map (undo ver.notes)
      | none, none => none

/-- Version `v` reads as `h`. -/
def Den (H : Heap K V) (v : Nat) (h : RH K V) : Prop := ∃ n, den H n v = some h

/-! ## Lookups -/

theorem hGet_hSet (h : RH K V) (k : K) (v : V) (k' : K) :
    hGet (hSet h k v) k' = if k' = k then some v else hGet h k' := by
  induction h with
  | nil =>
    by_cases h' : k' = k
    · subst h'; simp [hSet, hGet]
    · simp [hSet, hGet, h', Ne.symm h']
  | cons p h ih =>
    obtain ⟨a, b⟩ := p
    by_cases ha : a = k
    · subst ha
      by_cases h' : k' = a
      · subst h'; simp [hSet, hGet]
      · simp [hSet, hGet, h', Ne.symm h']
    · simp only [hSet, ha, ↓reduceIte, hGet, ih]
      by_cases h' : k' = a
      · subst h'; simp [ha]
      · simp [Ne.symm h']

theorem hGet_hDel (h : RH K V) (k k' : K) :
    hGet (hDel h k) k' = if k' = k then none else hGet h k' := by
  induction h with
  | nil => simp [hDel, hGet]
  | cons p h ih =>
    obtain ⟨a, b⟩ := p
    by_cases ha : a = k
    · subst ha; simp only [hDel, ↓reduceIte, ih, hGet]
      by_cases h' : k' = a
      · simp [h']
      · simp [h', Ne.symm h']
    · simp only [hDel, ha, ↓reduceIte, hGet, ih]
      by_cases h' : k' = a
      · subst h'; simp [ha]
      · simp [Ne.symm h']

theorem HEq.refl (a : RH K V) : HEq a a := fun _ => rfl
theorem HEq.symm {a b : RH K V} (h : HEq a b) : HEq b a := fun k => (h k).symm
theorem HEq.trans {a b c : RH K V} (h1 : HEq a b) (h2 : HEq b c) : HEq a c := fun k => (h1 k).trans (h2 k)

theorem HEq.hSet {a b : RH K V} (h : HEq a b) (k : K) (v : V) : HEq (hSet a k v) (hSet b k v) := by
  intro k'; rw [hGet_hSet, hGet_hSet, h k']

theorem HEq.hDel {a b : RH K V} (h : HEq a b) (k : K) : HEq (hDel a k) (hDel b k) := by
  intro k'; rw [hGet_hDel, hGet_hDel, h k']

theorem HEq.restore {a b : RH K V} (h : HEq a b) (n : Note K V) :
    HEq (RubyPMap.restore a n) (RubyPMap.restore b n) := by
  obtain ⟨k, had, x⟩ := n
  cases had
  · exact h.hDel k
  · exact h.hSet k x

theorem HEq.foldl_restore (ns : List (Note K V)) : ∀ {a b : RH K V}, HEq a b →
    HEq (ns.foldl RubyPMap.restore a) (ns.foldl RubyPMap.restore b) := by
  induction ns with
  | nil => intro a b h; exact h
  | cons n ns ih => intro a b h; exact ih (h.restore n)

theorem HEq.undo {a b : RH K V} (h : HEq a b) (u : List (Note K V)) :
    HEq (RubyPMap.undo u a) (RubyPMap.undo u b) :=
  HEq.foldl_restore _ h

/-! ## A `Hash`'s keys are distinct -/

/-- The entries of a Ruby `Hash` have distinct keys. -/
def ND (h : RH K V) : Prop := (h.map Prod.fst).Nodup

theorem hGet_none_not_mem {h : RH K V} {k : K} (hg : hGet h k = none) : k ∉ h.map Prod.fst := by
  induction h with
  | nil => simp
  | cons p h ih =>
    obtain ⟨a, b⟩ := p
    simp only [hGet] at hg
    split at hg
    · simp at hg
    · rename_i ha; simp only [List.map_cons, List.mem_cons, not_or]; exact ⟨fun e => ha e.symm, ih hg⟩

theorem keys_hSet (h : RH K V) (k : K) (x : V) :
    (hSet h k x).map Prod.fst = if hKey h k then h.map Prod.fst else h.map Prod.fst ++ [k] := by
  induction h with
  | nil => simp [hSet, hKey, hGet]
  | cons p h ih =>
    obtain ⟨a, b⟩ := p
    by_cases ha : a = k
    · subst ha; simp [hSet, hKey, hGet]
    · simp only [hSet, ha, ↓reduceIte, List.map_cons, ih]
      unfold hKey at ih ⊢; simp only [hGet, ha, ↓reduceIte]
      split <;> simp

theorem ND.hSet {h : RH K V} (hn : ND h) (k : K) (x : V) : ND (RubyPMap.hSet h k x) := by
  unfold ND at hn ⊢
  rw [keys_hSet]
  split
  · exact hn
  · rename_i hk
    refine List.nodup_append.mpr ⟨hn, by simp, ?_⟩
    have : hGet h k = none := by unfold hKey at hk; simpa using hk
    intro a ha b hb; simp at hb; subst hb; intro e; subst e; exact hGet_none_not_mem this ha

theorem keys_hDel_sub (h : RH K V) (k : K) : List.Sublist ((hDel h k).map Prod.fst) (h.map Prod.fst) := by
  induction h with
  | nil => simp [hDel]
  | cons p h ih =>
    obtain ⟨a, b⟩ := p
    by_cases ha : a = k
    · simp only [hDel, ha, ↓reduceIte, List.map_cons]; exact ih.cons _
    · simp only [hDel, ha, ↓reduceIte, List.map_cons]; exact ih.cons_cons _

theorem ND.hDel {h : RH K V} (hn : ND h) (k : K) : ND (RubyPMap.hDel h k) :=
  List.Nodup.sublist (keys_hDel_sub h k) hn

theorem ND.restore {h : RH K V} (hn : ND h) (n : Note K V) : ND (RubyPMap.restore h n) := by
  obtain ⟨k, had, x⟩ := n
  cases had
  · exact hn.hDel k
  · exact hn.hSet k x

theorem ND.foldl_restore (ns : List (Note K V)) : ∀ {h : RH K V}, ND h → ND (ns.foldl RubyPMap.restore h) := by
  induction ns with
  | nil => intro h hn; exact hn
  | cons n ns ih => intro h hn; exact ih (hn.restore n)

theorem ND.undo {h : RH K V} (hn : ND h) (u : List (Note K V)) : ND (RubyPMap.undo u h) :=
  ND.foldl_restore _ hn

theorem ND.hMerge {h : RH K V} (hn : ND h) (s : List (K × V)) : ND (RubyPMap.hMerge h s) := by
  induction s generalizing h with
  | nil => exact hn
  | cons p s ih => exact ih (hn.hSet p.1 p.2)

theorem ND.hExcept {h : RH K V} (hn : ND h) (ks : List K) : ND (RubyPMap.hExcept h ks) := by
  induction ks generalizing h with
  | nil => exact hn
  | cons k ks ih => exact ih (hn.hDel k)

theorem undo_append (a b : List (Note K V)) (d : RH K V) : undo (a ++ b) d = undo a (undo b d) := by
  simp [undo, List.reverse_append, List.foldl_append]

theorem undo_nil (d : RH K V) : undo [] d = d := rfl

theorem undo_one (n : Note K V) (d : RH K V) : undo [n] d = restore d n := rfl

/-! ## Fuel -/

theorem den_succ (H : Heap K V) : ∀ (n v : Nat) (h : RH K V), den H n v = some h → den H (n + 1) v = some h
  | 0, _, _, h0 => by simp [den] at h0
  | n + 1, v, h, h1 => by
    unfold den at h1 ⊢
    cases hv : H.vs v with
    | none => simp [hv] at h1
    | some ver =>
      simp only [hv] at h1 ⊢
      cases hd : ver.data with
      | some d => simpa [hd] using h1
      | none =>
        cases hs : ver.succ with
        | none => simp [hd, hs] at h1
        | some s =>
          simp only [hd, hs] at h1 ⊢
          obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp h1
          rw [den_succ H n s g hg]; rfl

theorem den_mono (H : Heap K V) {n m : Nat} (hnm : n ≤ m) {v : Nat} {h : RH K V}
    (h1 : den H n v = some h) : den H m v = some h := by
  induction hnm with
  | refl => exact h1
  | step _ ih => exact den_succ H _ _ _ ih

/-- `Den` is a function of the version. -/
theorem Den.unique {H : Heap K V} {v : Nat} {a b : RH K V} (ha : Den H v a) (hb : Den H v b) : a = b := by
  obtain ⟨n, hn⟩ := ha
  obtain ⟨m, hm⟩ := hb
  have h1 := den_mono H (Nat.le_max_left n m) hn
  have h2 := den_mono H (Nat.le_max_right n m) hm
  rw [h1] at h2; exact Option.some.inj h2

/-! ## The frame: versions an operation leaves alone read the same -/

/-- If an operation keeps every version outside `S` and the `Hash` each of those holds,
and each version in `S` reads as before (up to lookups), every version does. -/
theorem frame {H H' : Heap K V} (S : Nat → Prop)
    (hv : ∀ w ver, ¬ S w → H.vs w = some ver → H'.vs w = some ver)
    (hh : ∀ w ver d, ¬ S w → H.vs w = some ver → ver.data = some d → H'.hs d = H.hs d)
    (hS : ∀ w h, S w → Den H w h → ∃ h', Den H' w h' ∧ HEq h' h) :
    ∀ (n w : Nat) (h : RH K V), den H n w = some h → ∃ h', Den H' w h' ∧ HEq h' h := by
  intro n
  induction n with
  | zero => intro w h h0; simp [den] at h0
  | succ n ih =>
    intro w h h1
    by_cases hw : S w
    · exact hS w h hw ⟨_, h1⟩
    unfold den at h1
    cases hvw : H.vs w with
    | none => simp [hvw] at h1
    | some ver =>
      simp only [hvw] at h1
      have hv' := hv w ver hw hvw
      cases hd : ver.data with
      | some d =>
        simp only [hd, Option.some.injEq] at h1
        subst h1
        refine ⟨H'.hs d, ⟨1, ?_⟩, ?_⟩
        · simp [den, hv', hd]
        · rw [hh w ver d hw hvw hd]; exact HEq.refl _
      | none =>
        cases hs : ver.succ with
        | none => simp [hd, hs] at h1
        | some s =>
          simp only [hd, hs] at h1
          obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp h1
          obtain ⟨g', ⟨m, hm⟩, hgg⟩ := ih s g hg
          refine ⟨undo ver.notes g', ⟨m + 1, ?_⟩, hgg.undo _⟩
          simp [den, hv', hd, hs, hm]

/-! ## Allocation, and `own` -/

/-- A new `Hash` object. -/
def allocH (H : Heap K V) (h : RH K V) : Nat × Heap K V :=
  (H.nh, { H with hs := fun i => if i = H.nh then h else H.hs i, nh := H.nh + 1 })

/-- A new `PMap` version. -/
def allocV (H : Heap K V) (ver : Ver K V) : Nat × Heap K V :=
  (H.nv, { H with vs := fun i => if i = H.nv then some ver else H.vs i, nv := H.nv + 1 })

/-- Set version `v`'s instance variables. -/
def setV (H : Heap K V) (v : Nat) (ver : Ver K V) : Heap K V :=
  { H with vs := fun i => if i = v then some ver else H.vs i }

/-- Change `Hash` `d` in place. -/
def setH (H : Heap K V) (d : Nat) (h : RH K V) : Heap K V :=
  { H with hs := fun i => if i = d then h else H.hs i }

/- source: runtime/rb/lib/leanto/runtime.rb
      def initialize(data, lock = Mutex.new, run = 0)
        @data = data
        @succ = nil
        # what to restore, last first, to get this version from `@succ`: a
        # key, whether it was present, and its value then
        @notes = nil
        @lock = lock
        # the notes left since this line's last copy (newest version only)
        @run = run
      end
-/
/-- `PMap.new(d, lock, run)`: a version holding `Hash` `d`. -/
def pnew (H : Heap K V) (d run : Nat) : Nat × Heap K V := allocV H ⟨some d, none, [], run, false⟩

/- source: runtime/rb/lib/leanto/runtime.rb
      def own
        return @data unless @data.nil?

        undos = []
        v = self
        while v.data.nil?
          undos << v.notes
          v = v.succ
        end
        d = v.data.dup
        undos.reverse_each do |u|
          u.reverse_each { |k, had, x| had ? d[k] = x : d.delete(k) }
        end
        @data = d
        @succ = nil
        @notes = nil
        @run = 0
        d
      end
-/
/-- `own`'s loop: the notes from `v` toward the newest version, and the `Hash` it holds
(`fuel` bounds the walk: Ruby's loop ends when the line does). -/
def walk (H : Heap K V) : Nat → Nat → Option (List (List (Note K V)) × Nat)
  | 0, _ => none
  | n + 1, v => match H.vs v with
    | none => none
    | some ver => match ver.data, ver.succ with
      | some d, _ => some ([], d)
      | none, some s => (walk H n s).map fun r => (ver.notes :: r.1, r.2)
      | none, none => none

/-- `d = v.data.dup`, then `undos.reverse_each { |u| u.reverse_each … }`. -/
def rebuild (us : List (List (Note K V))) (base : RH K V) : RH K V :=
  us.reverse.foldl (fun d u => undo u d) base

theorem ND.rebuild {h : RH K V} (hn : ND h) (us : List (List (Note K V))) : ND (RubyPMap.rebuild us h) := by
  unfold RubyPMap.rebuild
  generalize us.reverse = l
  induction l generalizing h with
  | nil => exact hn
  | cons u l ih => exact ih (hn.undo u)


-- model: `h.dup` is a new Hash of the same entries (Hash#dup).
/-- `own` on version `v`: its `Hash`, rebuilt (on a copy) when it holds none. -/
def own (n v : Nat) (H : Heap K V) : Option (Nat × Heap K V) :=
  match H.vs v with
  | none => none
  | some ver => match ver.data with
    | some d => some (d, H)
    | none => match walk H n v with
      | none => none
      | some (us, b) =>
        let r := allocH H (rebuild us (H.hs b))
        some (r.1, setV r.2 v { ver with data := some r.1, succ := none, notes := [], run := 0 })

/-! ## The heap's invariant -/

/-- Versions and `Hash`es past the counters are unallocated, a version's `Hash` is
allocated, a frozen version holds its `Hash`, and no two versions hold the same `Hash`. -/
structure Inv (H : Heap K V) : Prop where
  fresh : ∀ w, H.nv ≤ w → H.vs w = none
  data_lt : ∀ w ver d, H.vs w = some ver → ver.data = some d → d < H.nh
  excl : ∀ w w' ver ver' d, H.vs w = some ver → H.vs w' = some ver' → ver.data = some d →
    ver'.data = some d → w = w'
  frozen_data : ∀ w ver, H.vs w = some ver → ver.frozen = true → ver.data ≠ none
  nodup : ∀ x, ND (H.hs x)

theorem walk_den (H : Heap K V) : ∀ (n v : Nat) (us : List (List (Note K V))) (b : Nat),
    walk H n v = some (us, b) → den H n v = some (rebuild us (H.hs b))
  | 0, _, _, _, h => by simp [walk] at h
  | n + 1, v, us, b, h => by
    unfold walk at h; unfold den
    cases hv : H.vs v with
    | none => simp [hv] at h
    | some ver =>
      simp only [hv] at h ⊢
      cases hd : ver.data with
      | some d => simp only [hd, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
      | none =>
        cases hs : ver.succ with
        | none => simp [hd, hs] at h
        | some s =>
          simp only [hd, hs] at h ⊢
          obtain ⟨⟨us', b'⟩, hw, he⟩ := Option.map_eq_some_iff.mp h
          simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
          rw [walk_den H n s us' b' hw]
          simp [rebuild, List.foldl_append]

theorem den_walk (H : Heap K V) : ∀ (n v : Nat) (h : RH K V),
    den H n v = some h → ∃ us b, walk H n v = some (us, b)
  | 0, _, _, h => by simp [den] at h
  | n + 1, v, g, h => by
    unfold den at h; unfold walk
    cases hv : H.vs v with
    | none => simp [hv] at h
    | some ver =>
      simp only [hv] at h ⊢
      cases hd : ver.data with
      | some d => exact ⟨[], d, by simp⟩
      | none =>
        cases hs : ver.succ with
        | none => simp [hd, hs] at h
        | some s =>
          simp only [hd, hs] at h ⊢
          obtain ⟨g', hg, -⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨us, b, hw⟩ := den_walk H n s g' hg
          exact ⟨_, _, by rw [hw]; rfl⟩

/-- **`own`**: it returns the `Hash` version `v` reads as, held by `v` alone; every
version reads as it did; the invariant holds. -/
theorem own_spec {H : Heap K V} (hI : Inv H) {n v d : Nat} {H' : Heap K V} {h : RH K V}
    (hD : Den H v h) (ho : own n v H = some (d, H')) :
    H'.hs d = h ∧ Inv H' ∧
    (∃ ver, H'.vs v = some ver ∧ ver.data = some d ∧ ∀ ver0, H.vs v = some ver0 → ver.frozen = ver0.frozen) ∧
    (∀ w g, Den H w g → ∃ g', Den H' w g' ∧ HEq g' g) ∧
    H'.nv = H.nv ∧ (∀ w ver, w ≠ v → H.vs w = some ver → H'.vs w = some ver) := by
  unfold own at ho
  cases hv : H.vs v with
  | none => simp [hv] at ho
  | some ver =>
    simp only [hv] at ho
    cases hd : ver.data with
    | some d0 =>
      simp only [hd, Option.some.injEq, Prod.mk.injEq] at ho
      obtain ⟨rfl, rfl⟩ := ho
      refine ⟨?_, hI, ⟨ver, hv, hd, fun ver0 h0 => by cases h0; rfl⟩,
        fun w g hg => ⟨g, hg, HEq.refl _⟩, rfl, fun w ver' _ h => h⟩
      exact Den.unique ⟨1, by simp [den, hv, hd]⟩ hD
    | none =>
      simp only [hd] at ho
      cases hw : walk H n v with
      | none => simp [hw] at ho
      | some r =>
        obtain ⟨us, b⟩ := r
        simp only [hw, Option.some.injEq, Prod.mk.injEq] at ho
        obtain ⟨rfl, rfl⟩ := ho
        have hden := walk_den H n v us b hw
        have hh : rebuild us (H.hs b) = h := Den.unique ⟨n, hden⟩ hD
        refine ⟨by simp [setV, allocH, hh], ?_,
          ⟨{ ver with data := some (allocH H (rebuild us (H.hs b))).1, succ := none, notes := [], run := 0 },
            by simp [setV], rfl, fun ver0 h0 => by cases h0; rfl⟩, ?_, rfl, ?_⟩
        · constructor
          · intro w hw'
            simp only [setV, allocH] at hw' ⊢
            have := hI.fresh w hw'
            have hvlt : v < H.nv := Nat.lt_of_not_le fun hc => by rw [hI.fresh v hc] at hv; simp at hv
            simp [show w ≠ v by omega, this]
          · intro w ver' d' hw' hd'
            simp only [setV, allocH] at hw' ⊢
            split at hw'
            · simp only [Option.some.injEq] at hw'; subst hw'; simp at hd'; omega
            · have := hI.data_lt w ver' d' hw' hd'; omega
          · intro w w' a a' d' ha ha' hda hda'
            simp only [setV, allocH] at ha ha'
            split at ha <;> split at ha'
            · omega
            · simp only [Option.some.injEq] at ha; subst ha; simp at hda; subst hda
              have := hI.data_lt _ _ _ ha' hda'; omega
            · simp only [Option.some.injEq] at ha'; subst ha'; simp at hda'; subst hda'
              have := hI.data_lt _ _ _ ha hda; omega
            · exact hI.excl _ _ _ _ _ ha ha' hda hda'
          · intro w ver' hw' hf
            simp only [setV, allocH] at hw'
            split at hw'
            · simp only [Option.some.injEq] at hw'; subst hw'; simp
            · exact hI.frozen_data w ver' hw' hf
          · intro x
            simp only [setV, allocH]
            split
            · exact (hI.nodup b).rebuild us
            · exact hI.nodup x
        · intro w g ⟨m, hm⟩
          refine frame (H' := setV (allocH H (rebuild us (H.hs b))).2 v _) (fun w => w = v) ?_ ?_ ?_ m w g hm
          · intro w ver' hne h1; simp [setV, allocH, hne, h1]
          · intro w ver' d' _ h1 h2
            have := hI.data_lt w ver' d' h1 h2
            simp [setV, allocH, show d' ≠ H.nh by omega]
          · rintro w g rfl hg
            refine ⟨rebuild us (H.hs b), ⟨1, by simp [den, setV, allocH]⟩, ?_⟩
            rw [hh, Den.unique hg hD]; exact HEq.refl _
        · intro w ver' hne h1; simp [setV, allocH, hne, h1]

/-! ## Allocation keeps every version's map -/

theorem den_data {H : Heap K V} {v d : Nat} {ver : Ver K V} (hv : H.vs v = some ver)
    (hd : ver.data = some d) : Den H v (H.hs d) := ⟨1, by simp [den, hv, hd]⟩

theorem Den.of_data {H : Heap K V} {v d : Nat} {ver : Ver K V} {h : RH K V} (hv : H.vs v = some ver)
    (hd : ver.data = some d) (hD : Den H v h) : h = H.hs d := Den.unique hD (den_data hv hd)

omit [DecidableEq K] in
theorem allocH_inv {H : Heap K V} (hI : Inv H) {h : RH K V} (hn : ND h) : Inv (allocH H h).2 :=
  ⟨hI.fresh, fun w ver d hw hd => by have := hI.data_lt w ver d hw hd; simp [allocH]; omega, hI.excl,
    hI.frozen_data, fun x => by
      simp only [allocH]
      by_cases hx : x = H.nh
      · simp only [hx, ↓reduceIte]; exact hn
      · simp only [hx, ↓reduceIte]; exact hI.nodup x⟩

theorem allocH_keeps {H : Heap K V} (hI : Inv H) (h : RH K V) :
    ∀ w g, Den H w g → ∃ g', Den (allocH H h).2 w g' ∧ HEq g' g := by
  intro w g ⟨m, hm⟩
  refine frame (fun _ => False) (fun w ver _ h1 => by simp [allocH, h1]) ?_ (fun _ _ f => f.elim) m w g hm
  intro w ver d _ h1 h2
  have := hI.data_lt w ver d h1 h2
  simp [allocH, show d ≠ H.nh by omega]

omit [DecidableEq K] in
/-- A new version holding a `Hash` no version holds. -/
theorem pnew_inv {H : Heap K V} (hI : Inv H) {d : Nat} (run : Nat) (hd : d < H.nh)
    (hfree : ∀ w ver, H.vs w = some ver → ver.data ≠ some d) : Inv (pnew H d run).2 := by
  constructor
  · intro w hw; simp only [pnew, allocV] at hw ⊢; simp [show w ≠ H.nv by omega, hI.fresh w (by omega)]
  · intro w ver d' hw hd'
    simp only [pnew, allocV] at hw ⊢
    split at hw
    · simp only [Option.some.injEq] at hw; subst hw; simp at hd'; omega
    · exact hI.data_lt w ver d' hw hd'
  · intro w w' a a' d' ha ha' hda hda'
    simp only [pnew, allocV] at ha ha'
    split at ha <;> split at ha'
    · omega
    · simp only [Option.some.injEq] at ha; subst ha; simp at hda; subst hda; exact absurd hda' (hfree _ _ ha')
    · simp only [Option.some.injEq] at ha'; subst ha'; simp at hda'; subst hda'; exact absurd hda (hfree _ _ ha)
    · exact hI.excl _ _ _ _ _ ha ha' hda hda'
  · intro w ver hw hf
    simp only [pnew, allocV] at hw
    split at hw
    · simp only [Option.some.injEq] at hw; subst hw; simp at hf
    · exact hI.frozen_data w ver hw hf
  · exact hI.nodup

theorem pnew_keeps {H : Heap K V} (hI : Inv H) (d run : Nat) :
    ∀ w g, Den H w g → ∃ g', Den (pnew H d run).2 w g' ∧ HEq g' g := by
  intro w g ⟨m, hm⟩
  refine frame (H := H) (H' := (pnew H d run).2) (fun _ => False) ?_ (fun _ _ _ _ _ _ => rfl)
    (fun _ _ f => f.elim) m w g hm
  intro w ver _ h1
  have : w ≠ H.nv := fun e => by rw [e, hI.fresh _ (Nat.le_refl _)] at h1; simp at h1
  simp [pnew, allocV, this, h1]

theorem pnew_den (H : Heap K V) (d run : Nat) : Den (pnew H d run).2 (pnew H d run).1 (H.hs d) :=
  ⟨1, by simp [den, pnew, allocV]⟩

theorem keeps_trans {H1 H2 H3 : Heap K V}
    (a : ∀ w g, Den H1 w g → ∃ g', Den H2 w g' ∧ HEq g' g)
    (b : ∀ w g, Den H2 w g → ∃ g', Den H3 w g' ∧ HEq g' g) :
    ∀ w g, Den H1 w g → ∃ g', Den H3 w g' ∧ HEq g' g := by
  intro w g h
  obtain ⟨g1, h1, e1⟩ := a w g h
  obtain ⟨g2, h2, e2⟩ := b w g1 h1
  exact ⟨g2, h2, e2.trans e1⟩

/-- A fresh `Hash` from `allocH`, made a version's by `pnew`. -/
theorem new_version {H : Heap K V} (hI : Inv H) {h : RH K V} (hn : ND h) (run : Nat) :
    let r := allocH H h
    Inv (pnew r.2 r.1 run).2 ∧ Den (pnew r.2 r.1 run).2 (pnew r.2 r.1 run).1 h ∧
      ∀ w g, Den H w g → ∃ g', Den (pnew r.2 r.1 run).2 w g' ∧ HEq g' g := by
  intro r
  have hI1 := allocH_inv hI hn
  refine ⟨pnew_inv hI1 run (by simp [r, allocH]) ?_, ?_, keeps_trans (allocH_keeps hI h) (pnew_keeps hI1 _ _)⟩
  · intro w ver hw hd
    have := hI.data_lt w ver _ hw hd
    simp [r, allocH] at this
  · have := pnew_den r.2 r.1 run; simpa [r, allocH] using this

/-! ## A change in place, with its undo notes -/

/-- Version `v` (record `ver1`, holding `Hash` `d`) hands `d`, changed to `c`, to a new
version and keeps the notes `ns`. -/
def mutate (H : Heap K V) (v : Nat) (ver1 : Ver K V) (d : Nat) (c : RH K V) (ns : List (Note K V))
    (run : Nat) : Nat × Heap K V :=
  let r := pnew (setH H d c) d run
  (r.1, setV r.2 v { ver1 with data := none, succ := some r.1, notes := ns, run := 0 })

theorem mutate_spec {H : Heap K V} (hI : Inv H) {v d : Nat} {ver1 : Ver K V}
    (hv : H.vs v = some ver1) (hd : ver1.data = some d) (hf : ver1.frozen = false) {c : RH K V} (hc : ND c)
    (ns : List (Note K V))
    (hu : HEq (undo ns c) (H.hs d)) (run : Nat) :
    let r := mutate H v ver1 d c ns run
    Inv r.2 ∧ Den r.2 r.1 c ∧ ∀ w g, Den H w g → ∃ g', Den r.2 w g' ∧ HEq g' g := by
  intro r
  have hdlt := hI.data_lt v ver1 d hv hd
  have hvlt : v < H.nv := Nat.lt_of_not_le fun hc => by rw [hI.fresh v hc] at hv; simp at hv
  have hnv : H.nv ≠ v := by omega
  refine ⟨?_, ⟨1, ?_⟩, ?_⟩
  · constructor
    · intro w hw
      simp only [r, mutate, setV, pnew, allocV, setH] at hw ⊢
      simp [show w ≠ v by omega, show w ≠ H.nv by omega, hI.fresh w (by omega)]
    · intro w ver d' hw hd'
      simp only [r, mutate, setV, pnew, allocV, setH] at hw ⊢
      by_cases h1 : w = v
      · simp only [h1, ↓reduceIte, Option.some.injEq] at hw; subst hw; simp at hd'
      · by_cases h2 : w = H.nv
        · subst h2; simp only [hnv, ↓reduceIte, Option.some.injEq] at hw; subst hw; simp at hd'; omega
        · simp only [h1, h2, ↓reduceIte] at hw; exact hI.data_lt w ver d' hw hd'
    · intro w w' a a' d' ha ha' hda hda'
      simp only [r, mutate, setV, pnew, allocV, setH] at ha ha'
      by_cases h1 : w = v
      · simp only [h1, ↓reduceIte, Option.some.injEq] at ha; subst ha; simp at hda
      by_cases h1' : w' = v
      · simp only [h1', ↓reduceIte, Option.some.injEq] at ha'; subst ha'; simp at hda'
      simp only [h1, h1', ↓reduceIte] at ha ha'
      by_cases h2 : w = H.nv <;> by_cases h2' : w' = H.nv
      · omega
      · simp only [h2, ↓reduceIte, Option.some.injEq] at ha; subst ha; simp at hda; subst hda
        simp only [h2', ↓reduceIte] at ha'
        exact absurd (hI.excl _ _ _ _ _ ha' hv hda' hd) h1'
      · simp only [h2', ↓reduceIte, Option.some.injEq] at ha'; subst ha'; simp at hda'; subst hda'
        simp only [h2, ↓reduceIte] at ha
        exact absurd (hI.excl _ _ _ _ _ ha hv hda hd) h1
      · simp only [h2, h2', ↓reduceIte] at ha ha'; exact hI.excl _ _ _ _ _ ha ha' hda hda'
    · intro w ver hw hfw
      simp only [r, mutate, setV, pnew, allocV, setH] at hw
      by_cases h1 : w = v
      · simp only [h1, ↓reduceIte, Option.some.injEq] at hw; subst hw; simp [hf] at hfw
      · by_cases h2 : w = H.nv
        · subst h2; simp only [hnv, ↓reduceIte, Option.some.injEq] at hw; subst hw; simp at hfw
        · simp only [h1, h2, ↓reduceIte] at hw; exact hI.frozen_data w ver hw hfw
    · intro x
      simp only [r, mutate, setV, pnew, allocV, setH]
      split
      · exact hc
      · exact hI.nodup x
  · simp [r, mutate, den, setV, pnew, allocV, setH, hnv]
  · intro w g ⟨m, hm⟩
    refine frame (fun w => w = v) ?_ ?_ ?_ m w g hm
    · intro w ver hne h1
      have : w ≠ H.nv := fun e => by rw [e, hI.fresh _ (Nat.le_refl _)] at h1; simp at h1
      simp [r, mutate, setV, pnew, allocV, setH, hne, this, h1]
    · intro w ver d' hne h1 h2
      have : d' ≠ d := fun e => hne (hI.excl _ _ _ _ _ h1 hv (e ▸ h2) hd)
      simp [r, mutate, setV, pnew, allocV, setH, this]
    · intro w g hw hg
      rw [hw] at hg ⊢
      rw [Den.of_data hv hd hg]
      refine ⟨undo ns c, ⟨2, ?_⟩, hu⟩
      simp [r, mutate, den, setV, pnew, allocV, setH, hnv]

/-! ## `insert!` -/

/-- The undo note of setting `k`: `d.key?(k) ? [k, true, d[k]] : [k, false, nil]`. -/
def noteOf (vnil : V) (h : RH K V) (k : K) : Note K V :=
  if hKey h k then (k, true, (hGet h k).getD vnil) else (k, false, vnil)

/-- **Setting a key, then restoring its note, gives back the map.** -/
theorem restore_set (vnil : V) (h : RH K V) (k : K) (x : V) :
    HEq (restore (hSet h k x) (noteOf vnil h k)) h := by
  intro k'
  unfold noteOf hKey
  cases hg : hGet h k with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, restore, hGet_hDel, hGet_hSet]
    by_cases h' : k' = k
    · subst h'; simp [hg]
    · simp [h']
  | some y =>
    simp only [Option.isSome_some, ↓reduceIte, Option.getD_some, restore, hGet_hSet]
    by_cases h' : k' = k
    · subst h'; simp [hg]
    · simp [h']

/- source: runtime/rb/lib/leanto/runtime.rb
      def insert!(k, v)
        return PMap.update(@data, [[k, v]]) if frozen?

        @lock.synchronize do
          d = own
          return PMap.new(d.merge(k => v)) if @run > (2 * d.size) + 16

          @data = nil
          note = d.key?(k) ? [k, true, d[k]] : [k, false, nil]
          d[k] = v
          out = PMap.new(d, @lock, @run + 1)
          @succ = out
          @notes = [note]
          @run = 0
          out
        end
      end
-/
-- model: `d.merge(k => v)` is a new Hash of `d`'s entries with `k` set (Hash#merge);
-- `frozen?` is whether the version was frozen (Object#frozen?).
/-- `insert!` on version `v` (`fuel` for `own`). -/
def insertP (vnil : V) (n v : Nat) (k : K) (x : V) (H : Heap K V) : Option (Nat × Heap K V) :=
  match H.vs v with
  | none => none
  | some ver =>
    if ver.frozen then
      match ver.data with
      | none => none
      | some d => let r := allocH H (hMerge (hExcept (H.hs d) []) [(k, x)]); some (pnew r.2 r.1 0)
    else match own n v H with
      | none => none
      | some (d, H1) => match H1.vs v with
        | none => none
        | some ver1 =>
          if ver1.run > 2 * (H1.hs d).length + 16 then
            let r := allocH H1 (hSet (H1.hs d) k x); some (pnew r.2 r.1 0)
          else some (mutate H1 v ver1 d (hSet (H1.hs d) k x) [noteOf vnil (H1.hs d) k] (ver1.run + 1))

/-- **`insert!`**: the new version reads as the map with `k` set; every version reads as
it did; the invariant holds. -/
theorem insertP_spec (vnil : V) {H : Heap K V} (hI : Inv H) {n v : Nat} {k : K} {x : V}
    {h : RH K V} {out : Nat} {H' : Heap K V}
    (hD : Den H v h) (hins : insertP vnil n v k x H = some (out, H')) :
    Inv H' ∧ (∃ g, Den H' out g ∧ HEq g (hSet h k x)) ∧
      ∀ w g, Den H w g → ∃ g', Den H' w g' ∧ HEq g' g := by
  unfold insertP at hins
  cases hv : H.vs v with
  | none => simp [hv] at hins
  | some ver =>
    simp only [hv] at hins
    split at hins
    · cases hd : ver.data with
      | none => simp [hd] at hins
      | some d =>
        simp only [hd, Option.some.injEq] at hins
        obtain ⟨hI', hD', hk⟩ := new_version hI (((hI.nodup d).hExcept []).hMerge [(k, x)]) 0
        have e1 := congrArg Prod.fst hins; have e2 := congrArg Prod.snd hins
        simp only at e1 e2; subst e1 e2
        refine ⟨hI', ⟨_, hD', ?_⟩, hk⟩
        rw [Den.of_data hv hd hD]; exact HEq.refl _
    · cases ho : own n v H with
      | none => simp [ho] at hins
      | some r =>
        obtain ⟨d, H1⟩ := r
        obtain ⟨hh1, hI1, ⟨ver1', hv1', hd1', hfr⟩, hk1, -, -⟩ := own_spec hI hD ho
        simp only [ho] at hins
        cases hv1 : H1.vs v with
        | none => simp [hv1] at hins
        | some ver1 =>
          simp only [hv1] at hins
          rw [hv1'] at hv1; cases hv1
          split at hins
          · simp only [Option.some.injEq] at hins
            obtain ⟨hI', hD', hk⟩ := new_version hI1 ((hI1.nodup d).hSet k x) 0
            have e1 := congrArg Prod.fst hins; have e2 := congrArg Prod.snd hins
            simp only at e1 e2; subst e1 e2
            refine ⟨hI', ⟨_, hD', by rw [hh1]; exact HEq.refl _⟩, keeps_trans hk1 hk⟩
          · simp only [Option.some.injEq] at hins
            have hf : ver1'.frozen = false := by rw [hfr ver hv]; simpa using ‹¬ver.frozen = true›
            obtain ⟨hI', hD', hk⟩ := mutate_spec hI1 hv1' hd1' hf ((hI1.nodup d).hSet k x)
              [noteOf vnil (H1.hs d) k] (by rw [undo_one]; exact restore_set vnil _ k x) (ver1'.run + 1)
            have e3 := congrArg Prod.fst hins; have e4 := congrArg Prod.snd hins
            simp only at e3 e4; subst e3 e4
            exact ⟨hI', ⟨_, hD', by rw [hh1]; exact HEq.refl _⟩, keeps_trans hk1 hk⟩

/-! ## `update!` -/

theorem hExcept_cons (h : RH K V) (k : K) (ks : List K) : hExcept h (k :: ks) = hExcept (hDel h k) ks := rfl

theorem HEq.hExcept {a b : RH K V} (h : HEq a b) (ks : List K) : HEq (hExcept a ks) (hExcept b ks) := by
  induction ks generalizing a b with
  | nil => exact h
  | cons k ks ih => exact ih (h.hDel k)

theorem HEq.hMerge {a b : RH K V} (h : HEq a b) (sets : List (K × V)) : HEq (hMerge a sets) (hMerge b sets) := by
  induction sets generalizing a b with
  | nil => exact h
  | cons p sets ih => exact ih (h.hSet p.1 p.2)

/-- `dels.each { |k| undo << [k, true, d.delete(k)] if d.key?(k) }`
(`Hash#delete` returns the deleted value). -/
def delLoop (vnil : V) : RH K V → List (Note K V) → List K → RH K V × List (Note K V)
  | d, acc, [] => (d, acc)
  | d, acc, k :: ks =>
    if hKey d k then delLoop vnil (hDel d k) (acc ++ [(k, true, (hGet d k).getD vnil)]) ks
    else delLoop vnil d acc ks

/-- `sets.each do |k, v| undo << (d.key?(k) ? … : …); d[k] = v end`. -/
def setLoop (vnil : V) : RH K V → List (Note K V) → List (K × V) → RH K V × List (Note K V)
  | d, acc, [] => (d, acc)
  | d, acc, (k, x) :: s => setLoop vnil (hSet d k x) (acc ++ [noteOf vnil d k]) s

theorem delLoop_spec (vnil : V) : ∀ (ks : List K) (d : RH K V) (acc : List (Note K V)),
    ∃ ns, (delLoop vnil d acc ks).2 = acc ++ ns ∧ HEq (undo ns (delLoop vnil d acc ks).1) d ∧
      HEq (delLoop vnil d acc ks).1 (hExcept d ks)
  | [], d, acc => ⟨[], by simp [delLoop], HEq.refl _, HEq.refl _⟩
  | k :: ks, d, acc => by
    unfold delLoop
    split
    · rename_i hk
      obtain ⟨ns, h1, h2, h3⟩ := delLoop_spec vnil ks (hDel d k) (acc ++ [(k, true, (hGet d k).getD vnil)])
      refine ⟨(k, true, (hGet d k).getD vnil) :: ns, by simp [h1], ?_, h3⟩
      rw [show (k, true, (hGet d k).getD vnil) :: ns = [(k, true, (hGet d k).getD vnil)] ++ ns from rfl,
        undo_append]
      refine (h2.undo _).trans ?_
      rw [undo_one]
      intro k'
      simp only [restore, hGet_hSet, hGet_hDel]
      by_cases h' : k' = k
      · subst h'; unfold hKey at hk
        cases hg : hGet d k' with
        | none => simp [hg] at hk
        | some y => simp
      · simp [h']
    · rename_i hk
      obtain ⟨ns, h1, h2, h3⟩ := delLoop_spec vnil ks d acc
      refine ⟨ns, h1, h2, h3.trans ?_⟩
      rw [hExcept_cons]
      refine HEq.hExcept (fun k' => ?_) ks
      rw [hGet_hDel]
      by_cases h' : k' = k
      · subst h'; unfold hKey at hk; simp only [↓reduceIte]
        cases hg : hGet d k' with
        | none => rfl
        | some y => simp [hg] at hk
      · simp [h']

theorem delLoop_nd (vnil : V) : ∀ (ks : List K) (d : RH K V) (acc : List (Note K V)),
    ND d → ND (delLoop vnil d acc ks).1
  | [], _, _, hn => hn
  | k :: ks, d, acc, hn => by
    unfold delLoop
    split
    · exact delLoop_nd vnil ks _ _ (hn.hDel k)
    · exact delLoop_nd vnil ks _ _ hn

theorem setLoop_spec (vnil : V) : ∀ (s : List (K × V)) (d : RH K V) (acc : List (Note K V)),
    ∃ ns, (setLoop vnil d acc s).2 = acc ++ ns ∧ HEq (undo ns (setLoop vnil d acc s).1) d ∧
      (setLoop vnil d acc s).1 = hMerge d s
  | [], d, acc => ⟨[], by simp [setLoop], HEq.refl _, rfl⟩
  | (k, x) :: s, d, acc => by
    obtain ⟨ns, h1, h2, h3⟩ := setLoop_spec vnil s (hSet d k x) (acc ++ [noteOf vnil d k])
    refine ⟨noteOf vnil d k :: ns, by simp [setLoop, h1], ?_, by simp [setLoop, h3, hMerge]⟩
    simp only [setLoop]
    rw [show noteOf vnil d k :: ns = [noteOf vnil d k] ++ ns from rfl, undo_append]
    exact (h2.undo _).trans (by rw [undo_one]; exact restore_set vnil d k x)

/- source: runtime/rb/lib/leanto/runtime.rb
      def update!(sets, dels)
        return PMap.update(@data, sets, dels) if frozen?

        @lock.synchronize do
          d = own
          # Cut the line once its notes outnumber 2n + 16: this version
          # keeps its entries and the update gets a copy (amortized O(1)),
          # so a kept older version holds O(n), not every later update.
          return PMap.new(d.except(*dels).merge!(sets.to_h)) if @run > (2 * d.size) + 16

          # detached before it changes: a lock-free read of this version
          # that overlaps reads again under the lock
          @data = nil
          undo = []
          dels.each { |k| undo << [k, true, d.delete(k)] if d.key?(k) }
          sets.each do |k, v|
            undo << (d.key?(k) ? [k, true, d[k]] : [k, false, nil])
            d[k] = v
          end
          out = PMap.new(d, @lock, @run + undo.size)
          @succ = out
          @notes = undo
          @run = 0
          out
        end
      end
-/
-- model: `PMap.update(@data, …)` on a frozen version is the Hash path of `PMap.update`
-- (quoted below `update!`'s callers): a new version of a changed copy.
/-- `update!` on version `v` (`fuel` for `own`). -/
def updateP (vnil : V) (n v : Nat) (sets : List (K × V)) (dels : List K) (H : Heap K V) :
    Option (Nat × Heap K V) :=
  match H.vs v with
  | none => none
  | some ver =>
    if ver.frozen then
      match ver.data with
      | none => none
      | some d => let r := allocH H (hMerge (hExcept (H.hs d) dels) sets); some (pnew r.2 r.1 0)
    else match own n v H with
      | none => none
      | some (d, H1) => match H1.vs v with
        | none => none
        | some ver1 =>
          if ver1.run > 2 * (H1.hs d).length + 16 then
            let r := allocH H1 (hMerge (hExcept (H1.hs d) dels) sets); some (pnew r.2 r.1 0)
          else
            let r1 := delLoop vnil (H1.hs d) [] dels
            let r2 := setLoop vnil r1.1 r1.2 sets
            some (mutate H1 v ver1 d r2.1 r2.2 (ver1.run + r2.2.length))

/-- **`update!`**: the new version reads as the map without `dels` and with `sets` set;
every version reads as it did; the invariant holds. -/
theorem updateP_spec (vnil : V) {H : Heap K V} (hI : Inv H) {n v : Nat} {sets : List (K × V)}
    {dels : List K} {h : RH K V} {out : Nat} {H' : Heap K V}
    (hD : Den H v h) (hup : updateP vnil n v sets dels H = some (out, H')) :
    Inv H' ∧ (∃ g, Den H' out g ∧ HEq g (hMerge (hExcept h dels) sets)) ∧
      ∀ w g, Den H w g → ∃ g', Den H' w g' ∧ HEq g' g := by
  unfold updateP at hup
  cases hv : H.vs v with
  | none => simp [hv] at hup
  | some ver =>
    simp only [hv] at hup
    split at hup
    · cases hd : ver.data with
      | none => simp [hd] at hup
      | some d =>
        simp only [hd, Option.some.injEq] at hup
        obtain ⟨hI', hD', hk⟩ := new_version hI (((hI.nodup d).hExcept dels).hMerge sets) 0
        have e1 := congrArg Prod.fst hup; have e2 := congrArg Prod.snd hup
        simp only at e1 e2; subst e1 e2
        refine ⟨hI', ⟨_, hD', ?_⟩, hk⟩
        rw [Den.of_data hv hd hD]; exact HEq.refl _
    · cases ho : own n v H with
      | none => simp [ho] at hup
      | some r =>
        obtain ⟨d, H1⟩ := r
        obtain ⟨hh1, hI1, ⟨ver1', hv1', hd1', hfr⟩, hk1, -, -⟩ := own_spec hI hD ho
        simp only [ho] at hup
        cases hv1 : H1.vs v with
        | none => simp [hv1] at hup
        | some ver1 =>
          simp only [hv1] at hup
          rw [hv1'] at hv1; cases hv1
          split at hup
          · simp only [Option.some.injEq] at hup
            obtain ⟨hI', hD', hk⟩ := new_version hI1 (((hI1.nodup d).hExcept dels).hMerge sets) 0
            have e1 := congrArg Prod.fst hup; have e2 := congrArg Prod.snd hup
            simp only at e1 e2; subst e1 e2
            refine ⟨hI', ⟨_, hD', by rw [hh1]; exact HEq.refl _⟩, keeps_trans hk1 hk⟩
          · simp only [Option.some.injEq] at hup
            obtain ⟨ns1, e1, u1, x1⟩ := delLoop_spec vnil dels (H1.hs d) []
            obtain ⟨ns2, e2, u2, x2⟩ := setLoop_spec vnil sets (delLoop vnil (H1.hs d) [] dels).1
              (delLoop vnil (H1.hs d) [] dels).2
            have hu : HEq (undo (setLoop vnil (delLoop vnil (H1.hs d) [] dels).1
                (delLoop vnil (H1.hs d) [] dels).2 sets).2
                (setLoop vnil (delLoop vnil (H1.hs d) [] dels).1 (delLoop vnil (H1.hs d) [] dels).2 sets).1)
                (H1.hs d) := by
              rw [e2, undo_append]
              exact (u2.undo _).trans (by rw [e1, List.nil_append]; exact u1)
            have hf : ver1'.frozen = false := by rw [hfr ver hv]; simpa using ‹¬ver.frozen = true›
            have hc : ND (setLoop vnil (delLoop vnil (H1.hs d) [] dels).1 (delLoop vnil (H1.hs d) [] dels).2 sets).1 := by
              rw [x2]; exact (delLoop_nd vnil dels (H1.hs d) [] (hI1.nodup d)).hMerge sets
            obtain ⟨hI', hD', hk⟩ := mutate_spec hI1 hv1' hd1' hf hc _ hu
              (ver1'.run + (setLoop vnil (delLoop vnil (H1.hs d) [] dels).1
                (delLoop vnil (H1.hs d) [] dels).2 sets).2.length)
            have e3 := congrArg Prod.fst hup; have e4 := congrArg Prod.snd hup
            simp only at e3 e4; subst e3 e4
            refine ⟨hI', ⟨_, hD', ?_⟩, keeps_trans hk1 hk⟩
            rw [x2, ← hh1]
            exact x1.hMerge sets

/-! ## Fuel and termination -/

omit [DecidableEq K] in
theorem walk_succ (H : Heap K V) : ∀ (n v : Nat) r, walk H n v = some r → walk H (n + 1) v = some r
  | 0, _, _, h => by simp [walk] at h
  | n + 1, v, r, h => by
    unfold walk at h ⊢
    cases hv : H.vs v with
    | none => simp [hv] at h
    | some ver =>
      simp only [hv] at h ⊢
      cases hd : ver.data with
      | some d => simpa [hd] using h
      | none =>
        cases hs : ver.succ with
        | none => simp [hd, hs] at h
        | some s =>
          simp only [hd, hs] at h ⊢
          obtain ⟨r', hr, rfl⟩ := Option.map_eq_some_iff.mp h
          rw [walk_succ H n s r' hr]; rfl

theorem own_mono {H : Heap K V} {n m v : Nat} (hnm : n ≤ m) {r} (h : own n v H = some r) : own m v H = some r := by
  unfold own at h ⊢
  cases hv : H.vs v with
  | none => simp [hv] at h
  | some ver =>
    simp only [hv] at h ⊢
    cases hd : ver.data with
    | some d => simpa [hd] using h
    | none =>
      simp only [hd] at h ⊢
      cases hw : walk H n v with
      | none => simp [hw] at h
      | some r' =>
        have : walk H m v = some r' := by
          induction hnm with
          | refl => exact hw
          | step _ ih => exact walk_succ H _ _ _ ih
        rw [this]; simpa [hw] using h

/-- `own` ends on a version that reads as a map. -/
theorem own_total {H : Heap K V} {v : Nat} {h : RH K V} (hD : Den H v h) : ∃ n r, own n v H = some r := by
  obtain ⟨n, hn⟩ := hD
  refine ⟨n, ?_⟩
  unfold own
  cases hv : H.vs v with
  | none => cases n <;> simp [den, hv] at hn
  | some ver =>
    simp only
    cases hd : ver.data with
    | some d => exact ⟨_, rfl⟩
    | none =>
      obtain ⟨us, b, hw⟩ := den_walk H n v h hn
      simp [hw]

/-! ## The runtime's map functions

A map value is a frozen `Hash` (`map_empty`) or a `PMap` version. -/

-- model: a frozen Hash cannot change (Object#freeze: changing it raises FrozenError), so it
-- is its entries.
inductive RMap (K V : Type) where
  | hash (e : RH K V)
  | pmap (v : Nat)

/-- What a map value reads as. -/
def MDen (H : Heap K V) : RMap K V → RH K V → Prop
  | .hash e, h => h = e ∧ ND e
  | .pmap v, h => Den H v h

/-- Every map value reads as before, up to lookups. -/
def Keeps (H H' : Heap K V) : Prop := ∀ w g, Den H w g → ∃ g', Den H' w g' ∧ HEq g' g

theorem Keeps.refl (H : Heap K V) : Keeps H H := fun _ g hg => ⟨g, hg, HEq.refl _⟩

theorem Keeps.trans {H1 H2 H3 : Heap K V} (a : Keeps H1 H2) (b : Keeps H2 H3) : Keeps H1 H3 :=
  keeps_trans a b

theorem Keeps.mden {H H' : Heap K V} (hk : Keeps H H') : ∀ (m : RMap K V) g, MDen H m g →
    ∃ g', MDen H' m g' ∧ HEq g' g
  | .hash e, g, h => ⟨e, ⟨rfl, h.2⟩, by rw [h.1]; exact HEq.refl _⟩
  | .pmap v, g, h => hk v g h

/- source: runtime/rb/lib/leanto/runtime.rb
      def get_d(k, default)
-/
/- source: runtime/rb/lib/leanto/runtime.rb
      def fetch(k, default = NONE)
-/
/- source: runtime/rb/lib/leanto/runtime.rb
      def lookup(k)
-/
/-- The lock-free read of the newest version's `Hash`, else `own`'s (`get_d`, `fetch` by
`lookup`, `key?`, `read`). -/
def pread (n v : Nat) (H : Heap K V) : Option (RH K V × Heap K V) :=
  match H.vs v with
  | none => none
  | some ver => match ver.data with
    | some d => some (H.hs d, H)
    | none => (own n v H).map fun r => (r.2.hs r.1, r.2)

theorem pread_spec {H : Heap K V} (hI : Inv H) {n v : Nat} {h c : RH K V} {H' : Heap K V}
    (hD : Den H v h) (hr : pread n v H = some (c, H')) : c = h ∧ Inv H' ∧ Keeps H H' := by
  unfold pread at hr
  cases hv : H.vs v with
  | none => simp [hv] at hr
  | some ver =>
    simp only [hv] at hr
    cases hd : ver.data with
    | some d =>
      simp only [hd, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact ⟨(Den.of_data hv hd hD).symm, hI, Keeps.refl _⟩
    | none =>
      simp only [hd] at hr
      obtain ⟨⟨d, H1⟩, ho, he⟩ := Option.map_eq_some_iff.mp hr
      simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
      obtain ⟨hh, hI1, -, hk, -, -⟩ := own_spec hI hD ho
      exact ⟨hh, hI1, hk⟩

theorem pread_total {H : Heap K V} {v : Nat} {h : RH K V} (hD : Den H v h) :
    ∃ n r, pread n v H = some r := by
  obtain ⟨n, r, ho⟩ := own_total hD
  refine ⟨n, ?_⟩
  unfold pread
  cases hv : H.vs v with
  | none => obtain ⟨m, hm⟩ := hD; cases m <;> simp [den, hv] at hm
  | some ver =>
    simp only
    cases hd : ver.data with
    | some d => exact ⟨_, rfl⟩
    | none => simp [ho]

/-- A read of a map value: a frozen `Hash`'s entries, or a version's. -/
def rbRead (n : Nat) (m : RMap K V) (H : Heap K V) : Option (RH K V × Heap K V) :=
  match m with
  | .hash e => some (e, H)
  | .pmap v => pread n v H

theorem rbRead_spec {H : Heap K V} (hI : Inv H) {n : Nat} {m : RMap K V} {h c : RH K V} {H' : Heap K V}
    (hD : MDen H m h) (hr : rbRead n m H = some (c, H')) : c = h ∧ Inv H' ∧ Keeps H H' := by
  cases m with
  | hash e =>
    simp only [rbRead, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨hD.1.symm, hI, Keeps.refl _⟩
  | pmap v => exact pread_spec hI hD hr

theorem rbRead_total {H : Heap K V} {m : RMap K V} {h : RH K V} (hD : MDen H m h) :
    ∃ n r, rbRead n m H = some r := by
  cases m with
  | hash e => exact ⟨0, _, rfl⟩
  | pmap v => exact pread_total hD

theorem pread_mono {H : Heap K V} {n m v : Nat} (hnm : n ≤ m) {r} (h : pread n v H = some r) :
    pread m v H = some r := by
  unfold pread at h ⊢
  cases hv : H.vs v with
  | none => simp [hv] at h
  | some ver =>
    simp only [hv] at h ⊢
    cases hd : ver.data with
    | some d => simpa [hd] using h
    | none =>
      simp only [hd] at h ⊢
      obtain ⟨r', ho, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [own_mono hnm ho]; rfl

theorem rbRead_mono {H : Heap K V} {n m : Nat} (hnm : n ≤ m) {x : RMap K V} {r}
    (h : rbRead n x H = some r) : rbRead m x H = some r := by
  cases x with
  | hash e => exact h
  | pmap v => exact pread_mono hnm h

/- source: runtime/rb/lib/leanto/runtime.rb
    def map_empty = {}.freeze
-/
def rbMapEmpty : RMap K V := .hash []

/- source: runtime/rb/lib/leanto/runtime.rb
      def self.update(m, sets, dels = [])
-/
/- source: runtime/rb/lib/leanto/runtime.rb
      def self.insert(m, k, v)
-/
/-- `PMap.update(m, sets, dels)`. -/
def rbUpdate (vnil : V) (n : Nat) (m : RMap K V) (sets : List (K × V)) (dels : List K) (H : Heap K V) :
    Option (RMap K V × Heap K V) :=
  match m with
  | .hash e => let r := allocH H (hMerge (hExcept e dels) sets); let r2 := pnew r.2 r.1 0; some (.pmap r2.1, r2.2)
  | .pmap v => (updateP vnil n v sets dels H).map fun r => (.pmap r.1, r.2)

/- source: runtime/rb/lib/leanto/runtime.rb
    def map_insert(m, k, v) = PMap.insert(m, k, v)
-/
/-- `map_insert(m, k, v)`: `PMap.insert`, which is `update(m, [[k, v]])` on a Hash. -/
def rbMapInsert (vnil : V) (n : Nat) (m : RMap K V) (k : K) (x : V) (H : Heap K V) :
    Option (RMap K V × Heap K V) :=
  match m with
  | .hash e => rbUpdate vnil n (.hash e) [(k, x)] [] H
  | .pmap v => (insertP vnil n v k x H).map fun r => (.pmap r.1, r.2)

/- source: runtime/rb/lib/leanto/runtime.rb
    def map_get_d(m, k, d) = m.is_a?(PMap) ? m.get_d(k, d) : m.fetch(k, d)
-/
-- model: `Hash#fetch(k, d)` is the value of `k`, else `d` (Ruby docs, Hash#fetch).
def rbMapGetD (n : Nat) (m : RMap K V) (k : K) (dflt : V) (H : Heap K V) : Option (V × Heap K V) :=
  (rbRead n m H).map fun r => ((hGet r.1 k).getD dflt, r.2)

/- source: runtime/rb/lib/leanto/runtime.rb
    def map_get(m, k) = (v = m.fetch(k, ABSENT)).equal?(ABSENT) ? NONE : Some.new(v)
-/
/-- `map_get`: the value of `k`, if any (`m.fetch(k, ABSENT)`, then `Some`/`NONE`). -/
def rbMapGet (n : Nat) (m : RMap K V) (k : K) (H : Heap K V) : Option (Option V × Heap K V) :=
  (rbRead n m H).map fun r => (hGet r.1 k, r.2)

/- source: runtime/rb/lib/leanto/runtime.rb
    def map_contains(m, k) = m.key?(k)
-/
def rbMapContains (n : Nat) (m : RMap K V) (k : K) (H : Heap K V) : Option (Bool × Heap K V) :=
  (rbRead n m H).map fun r => (hKey r.1 k, r.2)

/- source: runtime/rb/lib/leanto/runtime.rb
    def map_erase(m, k) = m.key?(k) ? PMap.update(m, [], [k]) : m
-/
def rbMapErase (vnil : V) (n : Nat) (m : RMap K V) (k : K) (H : Heap K V) : Option (RMap K V × Heap K V) :=
  match rbRead n m H with
  | none => none
  | some (c, H1) => if hKey c k then rbUpdate vnil n m [] [k] H1 else some (m, H1)

/- source: runtime/rb/lib/leanto/runtime.rb
      def size = read(&:size)
-/
/- source: runtime/rb/lib/leanto/runtime.rb
      def empty? = size.zero?
-/
/- source: runtime/rb/lib/leanto/runtime.rb
      def to_h = frozen? ? @data : read(&:dup).freeze
-/
/- source: runtime/rb/lib/leanto/runtime.rb
      def to_a = to_h.to_a.freeze
-/
/- source: runtime/rb/lib/leanto/runtime.rb
    def map_union(a, b) = b.empty? ? a : PMap.update(a, b.to_a)
-/
-- model: `Hash#empty?` (and `PMap#empty?`, by `size`) is whether there are no entries;
-- `to_a` lists the entries (Hash#to_a), and a frozen version's `to_h` is its `Hash`.
def rbMapUnion (vnil : V) (n : Nat) (a b : RMap K V) (H : Heap K V) : Option (RMap K V × Heap K V) :=
  match rbRead n b H with
  | none => none
  | some (cb, H1) =>
    if cb.isEmpty then some (a, H1)
    else match rbRead n b H1 with
      | none => none
      | some (cb', H2) => rbUpdate vnil n a cb' [] H2

/-! ## The map functions' specifications -/

theorem den_nd {H : Heap K V} (hI : Inv H) : ∀ (n v : Nat) (h : RH K V), den H n v = some h → ND h
  | 0, _, _, h0 => by simp [den] at h0
  | n + 1, v, h, h1 => by
    unfold den at h1
    cases hv : H.vs v with
    | none => simp [hv] at h1
    | some ver =>
      simp only [hv] at h1
      cases hd : ver.data with
      | some d => simp only [hd, Option.some.injEq] at h1; subst h1; exact hI.nodup d
      | none =>
        cases hs : ver.succ with
        | none => simp [hd, hs] at h1
        | some s =>
          simp only [hd, hs] at h1
          obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp h1
          exact (den_nd hI n s g hg).undo _

theorem MDen.nd {H : Heap K V} (hI : Inv H) {m : RMap K V} {h : RH K V} (hD : MDen H m h) : ND h := by
  cases m with
  | hash e => rw [hD.1]; exact hD.2
  | pmap v => obtain ⟨n, hn⟩ := hD; exact den_nd hI n v h hn

theorem hGet_hMerge (a : RH K V) {s : RH K V} (hs : ND s) (k : K) :
    hGet (hMerge a s) k = (hGet s k).or (hGet a k) := by
  induction s generalizing a with
  | nil => rfl
  | cons p s ih =>
    obtain ⟨k1, x1⟩ := p
    have hs' : ND s := (List.nodup_cons.mp hs).2
    have hk1 : k1 ∉ s.map Prod.fst := (List.nodup_cons.mp hs).1
    show hGet (hMerge (hSet a k1 x1) s) k = _
    rw [ih _ hs', hGet_hSet]
    by_cases h' : k = k1
    · subst h'
      have : hGet s k = none := by
        clear ih hs hs'
        induction s with
        | nil => rfl
        | cons q s ih2 =>
          obtain ⟨a2, b2⟩ := q
          simp only [List.map_cons, List.mem_cons, not_or] at hk1
          simp only [hGet, show a2 ≠ k from fun e => hk1.1 e.symm, ↓reduceIte]
          exact ih2 hk1.2
      simp [this, hGet]
    · simp [h', hGet, Ne.symm h']

theorem hGet_hExcept_nil (a : RH K V) : hExcept a [] = a := rfl

/-- `PMap.update`: the new map is `h` without `dels`, with `sets` set. -/
theorem rbUpdate_spec (vnil : V) {H : Heap K V} (hI : Inv H) {n : Nat} {m m' : RMap K V}
    {sets : List (K × V)} {dels : List K} {h : RH K V} {H' : Heap K V}
    (hD : MDen H m h) (hu : rbUpdate vnil n m sets dels H = some (m', H')) :
    Inv H' ∧ (∃ g, MDen H' m' g ∧ HEq g (hMerge (hExcept h dels) sets)) ∧ Keeps H H' := by
  cases m with
  | hash e =>
    simp only [rbUpdate, Option.some.injEq, Prod.mk.injEq] at hu
    obtain ⟨rfl, rfl⟩ := hu
    obtain ⟨hI', hD', hk⟩ := new_version hI ((hD.2.hExcept dels).hMerge sets) 0
    refine ⟨hI', ⟨_, hD', ?_⟩, hk⟩
    rw [hD.1]; exact HEq.refl _
  | pmap v =>
    simp only [rbUpdate] at hu
    obtain ⟨⟨out, H2⟩, hu', he⟩ := Option.map_eq_some_iff.mp hu
    simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
    exact updateP_spec vnil hI hD hu'

theorem rbUpdate_total (vnil : V) {H : Heap K V} (hI : Inv H) {m : RMap K V} {h : RH K V}
    (hD : MDen H m h) (sets : List (K × V)) (dels : List K) : ∃ n r, rbUpdate vnil n m sets dels H = some r := by
  cases m with
  | hash e => exact ⟨0, _, rfl⟩
  | pmap v =>
    obtain ⟨n, ⟨d, H1⟩, ho⟩ := own_total hD
    obtain ⟨-, -, ⟨ver1, hv1, -, -⟩, -, -, -⟩ := own_spec hI hD ho
    refine ⟨n, ?_⟩
    simp only [rbUpdate, updateP]
    cases hv : H.vs v with
    | none => obtain ⟨m, hm⟩ := hD; cases m <;> simp [den, hv] at hm
    | some ver =>
      simp only
      split
      · rename_i hf
        cases hd : ver.data with
        | none => exact absurd hd (hI.frozen_data v ver hv hf)
        | some d => simp
      · simp only [ho, hv1]; split <;> simp

theorem rbUpdate_mono (vnil : V) {H : Heap K V} {n n' : Nat} (hnn : n ≤ n') {m : RMap K V}
    {sets : List (K × V)} {dels : List K} {r} (h : rbUpdate vnil n m sets dels H = some r) :
    rbUpdate vnil n' m sets dels H = some r := by
  cases m with
  | hash e => exact h
  | pmap v =>
    simp only [rbUpdate, updateP] at h ⊢
    cases hv : H.vs v with
    | none => simp [hv] at h
    | some ver =>
      simp only [hv] at h ⊢
      split
      · simpa [*] using h
      · rename_i hf
        simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
        cases ho : own n v H with
        | none => simp [ho] at h
        | some r' => rw [own_mono hnn ho]; simpa [ho] using h

/-- `map_insert`: the new map is `h` with `k` set. -/
theorem rbMapInsert_spec (vnil : V) {H : Heap K V} (hI : Inv H) {n : Nat} {m m' : RMap K V}
    {k : K} {x : V} {h : RH K V} {H' : Heap K V}
    (hD : MDen H m h) (hu : rbMapInsert vnil n m k x H = some (m', H')) :
    Inv H' ∧ (∃ g, MDen H' m' g ∧ HEq g (hSet h k x)) ∧ Keeps H H' := by
  cases m with
  | hash e => exact rbUpdate_spec vnil hI hD (show rbUpdate vnil n (.hash e) [(k, x)] [] H = _ from hu)
  | pmap v =>
    simp only [rbMapInsert] at hu
    obtain ⟨⟨out, H2⟩, hu', he⟩ := Option.map_eq_some_iff.mp hu
    simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
    exact insertP_spec vnil hI hD hu'

theorem rbMapInsert_total (vnil : V) {H : Heap K V} (hI : Inv H) {m : RMap K V} {h : RH K V}
    (hD : MDen H m h) (k : K) (x : V) : ∃ n r, rbMapInsert vnil n m k x H = some r := by
  cases m with
  | hash e => exact ⟨0, _, rfl⟩
  | pmap v =>
    obtain ⟨n, ⟨d, H1⟩, ho⟩ := own_total hD
    obtain ⟨-, -, ⟨ver1, hv1, -, -⟩, -, -, -⟩ := own_spec hI hD ho
    refine ⟨n, ?_⟩
    simp only [rbMapInsert, insertP]
    cases hv : H.vs v with
    | none => obtain ⟨m, hm⟩ := hD; cases m <;> simp [den, hv] at hm
    | some ver =>
      simp only
      split
      · rename_i hf
        cases hd : ver.data with
        | none => exact absurd hd (hI.frozen_data v ver hv hf)
        | some d => simp
      · simp only [ho, hv1]; split <;> simp

/-- A read's value is the map's. -/
theorem rbMapGetD_spec {H : Heap K V} (hI : Inv H) {n : Nat} {m : RMap K V} {k : K} {dflt y : V}
    {h : RH K V} {H' : Heap K V} (hD : MDen H m h) (hr : rbMapGetD n m k dflt H = some (y, H')) :
    y = (hGet h k).getD dflt ∧ Inv H' ∧ Keeps H H' := by
  obtain ⟨⟨c, H1⟩, hr', he⟩ := Option.map_eq_some_iff.mp hr
  simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
  obtain ⟨rfl, hI', hk⟩ := rbRead_spec hI hD hr'
  exact ⟨rfl, hI', hk⟩

theorem rbMapGet_spec {H : Heap K V} (hI : Inv H) {n : Nat} {m : RMap K V} {k : K} {y : Option V}
    {h : RH K V} {H' : Heap K V} (hD : MDen H m h) (hr : rbMapGet n m k H = some (y, H')) :
    y = hGet h k ∧ Inv H' ∧ Keeps H H' := by
  obtain ⟨⟨c, H1⟩, hr', he⟩ := Option.map_eq_some_iff.mp hr
  simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
  obtain ⟨rfl, hI', hk⟩ := rbRead_spec hI hD hr'
  exact ⟨rfl, hI', hk⟩

theorem rbMapContains_spec {H : Heap K V} (hI : Inv H) {n : Nat} {m : RMap K V} {k : K} {y : Bool}
    {h : RH K V} {H' : Heap K V} (hD : MDen H m h) (hr : rbMapContains n m k H = some (y, H')) :
    y = (hGet h k).isSome ∧ Inv H' ∧ Keeps H H' := by
  obtain ⟨⟨c, H1⟩, hr', he⟩ := Option.map_eq_some_iff.mp hr
  simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
  obtain ⟨rfl, hI', hk⟩ := rbRead_spec hI hD hr'
  exact ⟨rfl, hI', hk⟩

/-- `map_erase`: the new map is `h` without `k`. -/
theorem rbMapErase_spec (vnil : V) {H : Heap K V} (hI : Inv H) {n : Nat} {m m' : RMap K V} {k : K}
    {h : RH K V} {H' : Heap K V} (hD : MDen H m h) (hu : rbMapErase vnil n m k H = some (m', H')) :
    Inv H' ∧ (∃ g, MDen H' m' g ∧ HEq g (hDel h k)) ∧ Keeps H H' := by
  unfold rbMapErase at hu
  cases hr : rbRead n m H with
  | none => simp [hr] at hu
  | some r =>
    obtain ⟨c, H1⟩ := r
    obtain ⟨rfl, hI1, hk1⟩ := rbRead_spec hI hD hr
    simp only [hr] at hu
    obtain ⟨g1, hD1, he1⟩ := hk1.mden m c hD
    split at hu
    · obtain ⟨hI', ⟨g, hg, he⟩, hk⟩ := rbUpdate_spec vnil hI1 hD1 hu
      exact ⟨hI', ⟨g, hg, he.trans ((he1.hExcept [k]).hMerge [])⟩, hk1.trans hk⟩
    · rename_i hk
      simp only [Option.some.injEq, Prod.mk.injEq] at hu; obtain ⟨rfl, rfl⟩ := hu
      refine ⟨hI1, ⟨g1, hD1, he1.trans fun k' => ?_⟩, hk1⟩
      rw [hGet_hDel]
      by_cases h' : k' = k
      · subst h'; unfold hKey at hk; simp only [↓reduceIte]
        cases hg : hGet c k' with
        | none => rfl
        | some y => simp [hg] at hk
      · simp [h']

theorem rbRead_keeps_m {H : Heap K V} (hI : Inv H) {n : Nat} {m : RMap K V} {h : RH K V} {r}
    (hD : MDen H m h) (hr : rbRead n m H = some r) : Inv r.2 ∧ ∃ g, MDen r.2 m g ∧ HEq g h := by
  obtain ⟨c, H1⟩ := r
  obtain ⟨rfl, hI1, hk1⟩ := rbRead_spec hI hD hr
  exact ⟨hI1, hk1.mden m c hD⟩

theorem rbMapErase_total (vnil : V) {H : Heap K V} (hI : Inv H) {m : RMap K V} {h : RH K V}
    (hD : MDen H m h) (k : K) : ∃ n r, rbMapErase vnil n m k H = some r := by
  obtain ⟨n1, ⟨c, H1⟩, hr⟩ := rbRead_total hD
  obtain ⟨hI1, g1, hD1, -⟩ := rbRead_keeps_m hI hD hr
  obtain ⟨n2, r2, hu⟩ := rbUpdate_total vnil hI1 hD1 [] [k]
  refine ⟨max n1 n2, ?_⟩
  unfold rbMapErase
  rw [rbRead_mono (Nat.le_max_left _ _) hr]
  simp only
  split
  · exact ⟨_, rbUpdate_mono vnil (Nat.le_max_right _ _) hu⟩
  · exact ⟨_, rfl⟩

/-- `map_union(a, b)`: a key of `b` reads as in `b`, any other as in `a`. -/
theorem rbMapUnion_spec (vnil : V) {H : Heap K V} (hI : Inv H) {n : Nat} {a b m' : RMap K V}
    {ha hb : RH K V} {H' : Heap K V} (hDa : MDen H a ha) (hDb : MDen H b hb)
    (hu : rbMapUnion vnil n a b H = some (m', H')) :
    Inv H' ∧ (∃ g, MDen H' m' g ∧ ∀ k, hGet g k = (hGet hb k).or (hGet ha k)) ∧ Keeps H H' := by
  unfold rbMapUnion at hu
  cases hr : rbRead n b H with
  | none => simp [hr] at hu
  | some r =>
    obtain ⟨cb, H1⟩ := r
    obtain ⟨rfl, hI1, hk1⟩ := rbRead_spec hI hDb hr
    simp only [hr] at hu
    obtain ⟨ga, hDa1, hea⟩ := hk1.mden a ha hDa
    obtain ⟨gb, hDb1, heb⟩ := hk1.mden b cb hDb
    split at hu
    · rename_i hemp
      simp only [Option.some.injEq, Prod.mk.injEq] at hu; obtain ⟨rfl, rfl⟩ := hu
      refine ⟨hI1, ⟨ga, hDa1, fun k => ?_⟩, hk1⟩
      rw [List.isEmpty_iff.mp hemp, hea k]; rfl
    · cases hr2 : rbRead n b H1 with
      | none => simp [hr2] at hu
      | some r2 =>
        obtain ⟨cb', H2⟩ := r2
        obtain ⟨rfl, hI2, hk2⟩ := rbRead_spec hI1 hDb1 hr2
        simp only [hr2] at hu
        obtain ⟨ga2, hDa2, hea2⟩ := hk2.mden a ga hDa1
        obtain ⟨hI', ⟨g, hg, he⟩, hk⟩ := rbUpdate_spec vnil hI2 hDa2 hu
        refine ⟨hI', ⟨g, hg, fun k => ?_⟩, hk1.trans (hk2.trans hk)⟩
        rw [he k, hGet_hExcept_nil, hGet_hMerge _ (hDb1.nd hI1), heb k, hea2 k, hea k]

theorem rbMapUnion_total (vnil : V) {H : Heap K V} (hI : Inv H) {a b : RMap K V} {ha hb : RH K V}
    (hDa : MDen H a ha) (hDb : MDen H b hb) : ∃ n r, rbMapUnion vnil n a b H = some r := by
  obtain ⟨n1, ⟨cb, H1⟩, hr⟩ := rbRead_total hDb
  obtain ⟨rfl, hI1, hk1⟩ := rbRead_spec hI hDb hr
  obtain ⟨gb, hDb1, -⟩ := hk1.mden b cb hDb
  obtain ⟨ga, hDa1, -⟩ := hk1.mden a ha hDa
  obtain ⟨n2, ⟨cb', H2⟩, hr2⟩ := rbRead_total hDb1
  obtain ⟨rfl, hI2, hk2⟩ := rbRead_spec hI1 hDb1 hr2
  obtain ⟨ga2, hDa2, -⟩ := hk2.mden a ga hDa1
  obtain ⟨n3, r3, hu⟩ := rbUpdate_total vnil hI2 hDa2 cb' []
  refine ⟨max n1 (max n2 n3), ?_⟩
  unfold rbMapUnion
  rw [rbRead_mono (Nat.le_max_left _ _) hr]
  simp only
  split
  · exact ⟨_, rfl⟩
  · rw [rbRead_mono (Nat.le_trans (Nat.le_max_left n2 n3) (Nat.le_max_right _ _)) hr2]
    exact ⟨_, rbUpdate_mono vnil (Nat.le_trans (Nat.le_max_right n2 n3) (Nat.le_max_right _ _)) hu⟩

end Correctness.Runtime.RubyPMap

/-- info: 'Correctness.Runtime.RubyPMap.rbMapUnion_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Correctness.Runtime.RubyPMap.rbMapUnion_spec

/-- info: 'Correctness.Runtime.RubyPMap.rbMapErase_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Correctness.Runtime.RubyPMap.rbMapErase_spec

/-- info: 'Correctness.Runtime.RubyPMap.rbMapInsert_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Correctness.Runtime.RubyPMap.rbMapInsert_spec
