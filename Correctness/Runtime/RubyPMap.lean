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
    H'.hs d = h ∧ Inv H' ∧ (∃ ver, H'.vs v = some ver ∧ ver.data = some d) ∧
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
      refine ⟨?_, hI, ⟨ver, hv, hd⟩, fun w g hg => ⟨g, hg, HEq.refl _⟩, rfl, fun w ver' _ h => h⟩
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
            by simp [setV], rfl⟩, ?_, rfl, ?_⟩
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

end Correctness.Runtime.RubyPMap
