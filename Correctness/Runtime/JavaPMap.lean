import Correctness.Eval.KeyEq

/-!
# Java's `PMap`: every version of a map keeps its entries

`Std.HashMap` in Java is `Rt`'s persistent map, `PMap` (runtime/java/leanto/rt/PMap.java): the
newest version of a line of updates holds the entries in a `HashMap` and an update changes that
`HashMap` in place, handing it to the new version and leaving the old one a note to undo the
change; reading an old version first rebuilds its own `HashMap` (`own()`). Lean's maps are
values, so the generated code is right only if every version still reads the entries it had.

Here the versions and `HashMap`s are a heap (`Heap`: `HashMap` objects by id, versions by id),
the entries a version reads are `Content`, and `Good` is the invariant: every version reads
some entries, a `HashMap` held as a version's `data` has that one holder. Proved:
`own_spec` (`own()`), `ofFresh_spec` (`of(data)`), `putStep_spec` (the update in place and its
note), `pinsert_spec` (`insert`, both ways of the `run` test), `jinsert_spec` (`Rt.mapInsert` on
a `PMap` or a JDK map) and `jread_spec` (`get`, `containsKey`, `getOrDefault`): each keeps `Good`
and every earlier version's entries (`Keeps`), and gives the entries Lean's operation gives.
-/

namespace Correctness.Runtime.JavaPMap

open Leanto.IR.Eval

-- model: `PMap`'s methods hold its line's `StampedLock` (write lock exclusive, read lock
-- excluding writers: javadoc of `StampedLock`), so each runs as one step on the heap of versions;
-- the generated code reaches a map only through them.
/-- A `java.util.HashMap`'s entries, by key. -/
abbrev Entries := Key → Option Val

def jput (d : Entries) (k : Key) (x : Val) : Entries := fun q => if (k == q) = true then some x else d q
def jremove (d : Entries) (k : Key) : Entries := fun q => if (k == q) = true then none else d q

structure Undo where
  key : Key
  had : Bool
  value : Option Val

def restore (d : Entries) (u : Undo) : Entries :=
  if u.had then (match u.value with | some x => jput d u.key x | none => jremove d u.key) else jremove d u.key

/-- `d` after a list of notes, last first (`own()`'s inner loop). -/
def replayList (d : Entries) (u : List Undo) : Entries := u.reverse.foldl restore d

structure Ver where
  data : Option Nat
  next : Nat
  undo : List Undo
  run : Nat

structure Heap where
  hm : Nat → Entries
  ver : Nat → Ver
  htop : Nat
  vtop : Nat

def upd {α : Type} (f : Nat → α) (i : Nat) (a : α) : Nat → α := fun j => if j = i then a else f j

theorem upd_eq {α : Type} (f : Nat → α) (i : Nat) (a : α) : upd f i a i = a := by simp [upd]
theorem upd_ne {α : Type} (f : Nat → α) {i j : Nat} (a : α) (h : j ≠ i) : upd f i a j = f j := by
  simp [upd, h]

/-- The entries version `v` reads. -/
inductive Content (σ : Heap) : Nat → Entries → Prop
  | data {v h : Nat} : (σ.ver v).data = some h → Content σ v (σ.hm h)
  | link {v : Nat} {c : Entries} : (σ.ver v).data = none → Content σ (σ.ver v).next c →
      Content σ v (replayList c (σ.ver v).undo)

theorem content_det {σ : Heap} {v : Nat} {c c' : Entries} (h : Content σ v c) (h' : Content σ v c') :
    c = c' := by
  induction h generalizing c' with
  | data hd =>
    cases h' with
    | data hd' => rw [hd] at hd'; cases hd'; rfl
    | link hn _ => rw [hd] at hn; cases hn
  | link hn _ ih =>
    cases h' with
    | data hd' => rw [hn] at hd'; cases hd'
    | link _ hc' => rw [ih hc']

/-- The heap's invariant: every version below `vtop` reads some entries, a `HashMap` held as
a version's `data` has that one holder, and the ids a version names are allocated. -/
structure Good (σ : Heap) : Prop where
  content : ∀ v, v < σ.vtop → ∃ c, Content σ v c
  own : ∀ v w h, v < σ.vtop → w < σ.vtop → (σ.ver v).data = some h → (σ.ver w).data = some h → v = w
  data_lt : ∀ v h, v < σ.vtop → (σ.ver v).data = some h → h < σ.htop
  next_lt : ∀ v, v < σ.vtop → (σ.ver v).data = none → (σ.ver v).next < σ.vtop

/-- A content is read below `vtop` only through versions below `vtop`: a heap that keeps each
linked version, or at least what it reads, and what each holder of a `HashMap` reads, keeps
every version's entries. -/
theorem content_frame {σ σ' : Heap} (hg : Good σ)
    (hver : ∀ w, w < σ.vtop → (σ.ver w).data = none →
      σ'.ver w = σ.ver w ∨ ∀ c, Content σ w c → Content σ' w c)
    (hdata : ∀ w h, w < σ.vtop → (σ.ver w).data = some h → Content σ' w (σ.hm h))
    {w : Nat} {c : Entries} (hw : w < σ.vtop) (hc : Content σ w c) : Content σ' w c := by
  induction hc with
  | data hd => exact hdata _ _ hw hd
  | @link v c hn hnext ih =>
    rcases hver v hw hn with e | hall
    · have := Content.link (σ := σ') (v := v) (c := c) (by rw [e]; exact hn)
        (by rw [e]; exact ih (hg.next_lt v hw hn))
      rwa [e] at this
    · exact hall _ (Content.link hn hnext)

/-! ### `own()` -/

/- source: runtime/java/leanto/rt/PMap.java
  private HashMap<K, V> own() {
    if (data != null) return data;
    List<List<Undo<K, V>>> undos = new ArrayList<>();
    PMap<K, V> v = this;
    while (v.data == null) {
      undos.add(v.undo);
      v = v.next;
    }
    HashMap<K, V> d = new HashMap<>(v.data);
    for (int i = undos.size() - 1; i >= 0; i--) {
      List<Undo<K, V>> u = undos.get(i);
      for (int j = u.size() - 1; j >= 0; j--) {
        Undo<K, V> x = u.get(j);
        if (x.had()) d.put(x.key(), x.value());
        else d.remove(x.key());
      }
    }
    data = d;
    next = null;
    undo = null;
    run = 0;
    return d;
  }
-/


def owned (σ : Heap) (v : Nat) (c : Entries) : Heap :=
  ⟨upd σ.hm σ.htop c, upd σ.ver v ⟨some σ.htop, 0, [], 0⟩, σ.htop + 1, σ.vtop⟩

/-- `own()` on version `v`, which reads `c`: its `HashMap`, or a fresh one holding `c`. -/
def ownStep (σ : Heap) (v : Nat) (c : Entries) : Nat × Heap :=
  match (σ.ver v).data with
  | some h => (h, σ)
  | none => (σ.htop, owned σ v c)

theorem owned_pres {σ : Heap} {v : Nat} {c : Entries} (hg : Good σ) (hv : v < σ.vtop)
    (hd : (σ.ver v).data = none) (hc : Content σ v c) {w : Nat} {c' : Entries} (hw : w < σ.vtop)
    (hc' : Content σ w c') : Content (owned σ v c) w c' := by
  by_cases hwv : w = v
  · subst hwv
    rw [content_det hc' hc]
    have := Content.data (σ := owned σ w c) (v := w) (h := σ.htop) (by simp [owned, upd])
    simpa [owned, upd] using this
  · refine content_frame hg ?_ ?_ hw hc'
    · intro u _ _
      by_cases huv : u = v
      · subst huv
        right
        intro c'' hc''
        rw [content_det hc'' hc]
        have := Content.data (σ := owned σ u c) (v := u) (h := σ.htop) (by simp [owned, upd])
        simpa [owned, upd] using this
      · left; exact upd_ne _ _ huv
    · intro u h hu hdu
      have huv : u ≠ v := by rintro rfl; rw [hd] at hdu; cases hdu
      have hh : h ≠ σ.htop := Nat.ne_of_lt (hg.data_lt u h hu hdu)
      have := Content.data (σ := owned σ v c) (v := u) (h := h) (by simp [owned, upd_ne _ _ huv, hdu])
      simpa [owned, upd_ne _ _ hh] using this

theorem owned_good {σ : Heap} {v : Nat} {c : Entries} (hg : Good σ) (hv : v < σ.vtop)
    (hd : (σ.ver v).data = none) (hc : Content σ v c) : Good (owned σ v c) where
  content w hw := by
    obtain ⟨c', hc'⟩ := hg.content w hw
    exact ⟨c', owned_pres hg hv hd hc hw hc'⟩
  own u w h hu hw hdu hdw := by
    simp only [owned] at hu hw hdu hdw
    by_cases huv : u = v <;> by_cases hwv : w = v
    · rw [huv, hwv]
    · rw [huv, upd_eq] at hdu; rw [upd_ne _ _ hwv] at hdw
      cases hdu; exact absurd (hg.data_lt w _ hw hdw) (Nat.lt_irrefl _)
    · rw [hwv, upd_eq] at hdw; rw [upd_ne _ _ huv] at hdu
      cases hdw; exact absurd (hg.data_lt u _ hu hdu) (Nat.lt_irrefl _)
    · rw [upd_ne _ _ huv] at hdu; rw [upd_ne _ _ hwv] at hdw
      exact hg.own u w h hu hw hdu hdw
  data_lt u h hu hdu := by
    simp only [owned] at hu hdu ⊢
    by_cases huv : u = v
    · rw [huv, upd_eq] at hdu; cases hdu; omega
    · rw [upd_ne _ _ huv] at hdu; have := hg.data_lt u h hu hdu; omega
  next_lt u hu hn := by
    simp only [owned] at hu hn ⊢
    by_cases huv : u = v
    · rw [huv, upd_eq] at hn; cases hn
    · rw [upd_ne _ _ huv] at hn ⊢; exact hg.next_lt u hu hn

theorem own_spec {σ : Heap} {v : Nat} {c : Entries} (hg : Good σ) (hv : v < σ.vtop) (hc : Content σ v c) :
    Good (ownStep σ v c).2 ∧ ((ownStep σ v c).2.ver v).data = some (ownStep σ v c).1 ∧
    (ownStep σ v c).2.hm (ownStep σ v c).1 = c ∧ (ownStep σ v c).2.vtop = σ.vtop ∧
    (∀ w c', w < σ.vtop → Content σ w c' → Content (ownStep σ v c).2 w c') := by
  unfold ownStep
  split
  · rename_i h hd
    refine ⟨hg, hd, ?_, rfl, fun _ _ _ h => h⟩
    cases hc with
    | data hd' => rw [hd] at hd'; cases hd'; rfl
    | link hn _ => rw [hd] at hn; cases hn
  · rename_i hd
    exact ⟨owned_good hg hv hd hc, by simp [owned, upd], by simp [owned, upd], rfl,
      fun _ _ hw hc' => owned_pres hg hv hd hc hw hc'⟩


/-! ### `of(data)`: a new line holding a `HashMap` nothing else holds -/

/- source: runtime/java/leanto/rt/PMap.java
  static <K, V> PMap<K, V> of(HashMap<K, V> data) {
    return new PMap<>(data, new StampedLock());
  }
-/


def ofFresh (σ : Heap) (c : Entries) : Nat × Heap :=
  (σ.vtop, ⟨upd σ.hm σ.htop c, upd σ.ver σ.vtop ⟨some σ.htop, 0, [], 0⟩, σ.htop + 1, σ.vtop + 1⟩)

theorem ofFresh_spec {σ : Heap} {c : Entries} (hg : Good σ) :
    Good (ofFresh σ c).2 ∧ (ofFresh σ c).1 < (ofFresh σ c).2.vtop ∧ Content (ofFresh σ c).2 (ofFresh σ c).1 c ∧
    σ.vtop ≤ (ofFresh σ c).2.vtop ∧
    (∀ w c', w < σ.vtop → Content σ w c' → Content (ofFresh σ c).2 w c') := by
  have hnew : Content (ofFresh σ c).2 σ.vtop c := by
    have := Content.data (σ := (ofFresh σ c).2) (v := σ.vtop) (h := σ.htop) (by simp [ofFresh, upd])
    simpa [ofFresh, upd] using this
  have hpres : ∀ w c', w < σ.vtop → Content σ w c' → Content (ofFresh σ c).2 w c' := by
    intro w c' hw hc'
    refine content_frame hg ?_ ?_ hw hc'
    · intro u hu _; left; simp [ofFresh, upd, Nat.ne_of_lt hu]
    · intro u h hu hdu
      have hh : h ≠ σ.htop := Nat.ne_of_lt (hg.data_lt u h hu hdu)
      have := Content.data (σ := (ofFresh σ c).2) (v := u) (h := h)
        (by simp [ofFresh, upd, Nat.ne_of_lt hu, hdu])
      simpa [ofFresh, upd, hh] using this
  refine ⟨⟨?_, ?_, ?_, ?_⟩, by simp [ofFresh], hnew, by simp [ofFresh], hpres⟩
  · intro w hw
    simp only [ofFresh] at hw
    by_cases hwv : w = σ.vtop
    · exact ⟨c, hwv ▸ hnew⟩
    · obtain ⟨c', hc'⟩ := hg.content w (by omega)
      exact ⟨c', hpres w c' (by omega) hc'⟩
  · intro u w h hu hw hdu hdw
    simp only [ofFresh] at hu hw hdu hdw
    by_cases huv : u = σ.vtop <;> by_cases hwv : w = σ.vtop
    · rw [huv, hwv]
    · rw [huv, upd_eq] at hdu; rw [upd_ne _ _ hwv] at hdw
      cases hdu; exact absurd (hg.data_lt w _ (by omega) hdw) (Nat.lt_irrefl _)
    · rw [hwv, upd_eq] at hdw; rw [upd_ne _ _ huv] at hdu
      cases hdw; exact absurd (hg.data_lt u _ (by omega) hdu) (Nat.lt_irrefl _)
    · rw [upd_ne _ _ huv] at hdu; rw [upd_ne _ _ hwv] at hdw
      exact hg.own u w h (by omega) (by omega) hdu hdw
  · intro u h hu hdu
    simp only [ofFresh] at hu hdu ⊢
    by_cases huv : u = σ.vtop
    · rw [huv, upd_eq] at hdu; cases hdu; omega
    · rw [upd_ne _ _ huv] at hdu; have := hg.data_lt u h (by omega) hdu; omega
  · intro u hu hn
    simp only [ofFresh] at hu hn ⊢
    by_cases huv : u = σ.vtop
    · rw [huv, upd_eq] at hn; cases hn
    · rw [upd_ne _ _ huv] at hn ⊢; have := hg.next_lt u (by omega) hn; omega

/-! ### `insert`'s update in place, with a note to undo it -/

/- source: runtime/java/leanto/rt/PMap.java
  public static <K, V> Map<K, V> insert(Map<K, V> m, K k, V v) {
    if (!(m instanceof PMap<K, V> old)) return edit(m, (set, del) -> set.accept(k, v));
    long w = old.lock.writeLock();
    try {
      HashMap<K, V> d = old.own();
      if (old.run > 2 * d.size() + 16) {
        HashMap<K, V> c = new HashMap<>(d);
        c.put(k, v);
        return of(c);
      }
      int n = d.size();
      V was = d.put(k, v);
      // (a null value: present if the size did not change)
      boolean had = was != null || d.size() == n;
      PMap<K, V> out = new PMap<>(d, old.lock);
      out.run = old.run + 1;
      old.data = null;
      old.next = out;
      old.undo = List.of(new Undo<>(k, had, was));
      old.run = 0;
      return out;
    } finally {
      old.lock.unlockWrite(w);
    }
  }
-/


-- model: `HashMap.put(k, v)` associates `v` with `k` and returns the value `k` had, or `null`
-- (javadoc); no `null` is ever stored (the generated code never holds `null`), so `was != null`
-- iff `k` was present, and `size()` (the number of mappings, javadoc) is unchanged exactly then:
-- `had` is whether `k` was present.
def jWas (d : Entries) (k : Key) : Option Val := d k
def jHad (d : Entries) (k : Key) : Bool := (d k).isSome

theorem restore_put (C : Entries) (k : Key) (x : Val) :
    replayList (jput C k x) [⟨k, jHad C k, jWas C k⟩] = C := by
  funext q
  simp only [replayList, List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
    List.foldl_nil, restore, jHad, jWas]
  by_cases hkq : (k == q) = true
  · have e : k = q := eq_of_beq hkq
    subst e
    cases hc : C k with
    | none => simp [jremove]
    | some y => simp [jput]
  · cases hc : C k with
    | none => simp [jremove, jput, hkq]
    | some y => simp [jput, hkq]

/-- The update: version `old` (holding `HashMap` `h`, which reads `C`) hands `h` to the new
version `out`, after `d.put(k, v)`, and keeps the note `(k, had, was)`. -/
def putStep (σ : Heap) (old h : Nat) (C : Entries) (k : Key) (x : Val) : Heap :=
  ⟨upd σ.hm h (jput C k x),
   upd (upd σ.ver σ.vtop ⟨some h, 0, [], (σ.ver old).run + 1⟩) old
     ⟨none, σ.vtop, [⟨k, jHad C k, jWas C k⟩], 0⟩,
   σ.htop, σ.vtop + 1⟩

theorem putStep_spec {σ : Heap} {old h : Nat} {C : Entries} {k : Key} {x : Val} (hg : Good σ)
    (ho : old < σ.vtop) (hd : (σ.ver old).data = some h) (hC : σ.hm h = C) :
    Good (putStep σ old h C k x) ∧ σ.vtop < (putStep σ old h C k x).vtop ∧
    Content (putStep σ old h C k x) σ.vtop (jput C k x) ∧
    (∀ w c', w < σ.vtop → Content σ w c' → Content (putStep σ old h C k x) w c') := by
  have hne : old ≠ σ.vtop := Nat.ne_of_lt ho
  have hout : Content (putStep σ old h C k x) σ.vtop (jput C k x) := by
    have := Content.data (σ := putStep σ old h C k x) (v := σ.vtop) (h := h)
      (by simp [putStep, upd, Ne.symm hne])
    simpa [putStep, upd] using this
  have hold : Content (putStep σ old h C k x) old C := by
    have := Content.link (σ := putStep σ old h C k x) (v := old) (c := jput C k x)
      (by simp [putStep, upd]) (by simpa [putStep, upd] using hout)
    simpa [putStep, upd, restore_put] using this
  have hpres : ∀ w c', w < σ.vtop → Content σ w c' → Content (putStep σ old h C k x) w c' := by
    intro w c' hw hc'
    refine content_frame hg ?_ ?_ hw hc'
    · intro u hu hn
      have huo : u ≠ old := by rintro rfl; rw [hd] at hn; cases hn
      left; simp [putStep, upd, huo, Nat.ne_of_lt hu]
    · intro u h' hu hdu
      by_cases huo : u = old
      · subst huo; rw [hd] at hdu; cases hdu; rw [hC]; exact hold
      · have hh : h' ≠ h := fun e => huo (hg.own u old h hu ho (e ▸ hdu) hd)
        have := Content.data (σ := putStep σ old h C k x) (v := u) (h := h')
          (by simp [putStep, upd, huo, Nat.ne_of_lt hu, hdu])
        simpa [putStep, upd, hh] using this
  refine ⟨⟨?_, ?_, ?_, ?_⟩, by simp [putStep], hout, hpres⟩
  · intro w hw
    simp only [putStep] at hw
    by_cases hwv : w = σ.vtop
    · exact ⟨_, hwv ▸ hout⟩
    · obtain ⟨c', hc'⟩ := hg.content w (by omega)
      exact ⟨c', hpres w c' (by omega) hc'⟩
  · intro u w h' hu hw hdu hdw
    simp only [putStep] at hu hw
    have key : ∀ y, y < σ.vtop + 1 → ((putStep σ old h C k x).ver y).data = some h' →
        (y = σ.vtop ∧ h' = h) ∨ (y < σ.vtop ∧ y ≠ old ∧ (σ.ver y).data = some h') := by
      intro y hy hdy
      by_cases hyo : y = old
      · subst hyo; simp [putStep, upd] at hdy
      · by_cases hyv : y = σ.vtop
        · subst hyv; simp [putStep, upd, hne.symm] at hdy; exact Or.inl ⟨rfl, hdy.symm⟩
        · right; refine ⟨by omega, hyo, ?_⟩; simpa [putStep, upd, hyo, hyv] using hdy
    rcases key u hu hdu with ⟨rfl, rfl⟩ | ⟨hu', huo, hdu'⟩ <;>
      rcases key w hw hdw with ⟨rfl, e⟩ | ⟨hw', hwo, hdw'⟩
    · rfl
    · exact absurd (hg.own w old _ hw' ho hdw' hd) hwo
    · subst e; exact absurd (hg.own u old _ hu' ho hdu' hd) huo
    · exact hg.own u w h' hu' hw' hdu' hdw'
  · intro u h' hu hdu
    simp only [putStep] at hu ⊢
    by_cases huo : u = old
    · subst huo; simp [putStep, upd] at hdu
    · by_cases huv : u = σ.vtop
      · subst huv; simp [putStep, upd, hne.symm] at hdu; subst hdu
        exact hg.data_lt old _ ho hd
      · have : (σ.ver u).data = some h' := by simpa [putStep, upd, huo, huv] using hdu
        exact hg.data_lt u h' (by omega) this
  · intro u hu hn
    simp only [putStep] at hu ⊢
    by_cases huo : u = old
    · subst huo; simp [upd]
    · by_cases huv : u = σ.vtop
      · subst huv; simp [putStep, upd, hne.symm] at hn
      · have : (σ.ver u).data = none := by simpa [putStep, upd, huo, huv] using hn
        have := hg.next_lt u (by omega) this
        simp [upd, huo, huv]; omega


/-! ### `insert(m, k, v)`, `read`, and the maps `Rt` returns -/

/-- `insert` on version `old` (which reads `C`): `own()`, then a copy when the line is cut
(`cut`, the `run > 2n + 16` test, either way) or the update in place. -/
def pinsert (σ : Heap) (old : Nat) (C : Entries) (k : Key) (x : Val) (cut : Bool) : Nat × Heap :=
  let r := ownStep σ old C
  if cut then ofFresh r.2 (jput (r.2.hm r.1) k x) else (r.2.vtop, putStep r.2 old r.1 (r.2.hm r.1) k x)

/-- What a step of the heap must keep: the invariant, and every version's entries. -/
def Keeps (σ σ' : Heap) : Prop :=
  Good σ' ∧ σ.vtop ≤ σ'.vtop ∧ ∀ w c, w < σ.vtop → Content σ w c → Content σ' w c

theorem pinsert_spec {σ : Heap} {old : Nat} {C : Entries} {k : Key} {x : Val} (cut : Bool)
    (hg : Good σ) (ho : old < σ.vtop) (hc : Content σ old C) :
    Keeps σ (pinsert σ old C k x cut).2 ∧ (pinsert σ old C k x cut).1 < (pinsert σ old C k x cut).2.vtop ∧
    Content (pinsert σ old C k x cut).2 (pinsert σ old C k x cut).1 (jput C k x) := by
  obtain ⟨g1, hd1, hm1, ht1, hp1⟩ := own_spec hg ho hc
  unfold pinsert
  cases cut
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hm1]
    obtain ⟨g2, hlt, hout, hp2⟩ := putStep_spec (k := k) (x := x) g1 (by rw [ht1]; exact ho) hd1 hm1
    refine ⟨⟨g2, by omega, fun w c hw hc' => hp2 w c (by omega) (hp1 w c hw hc')⟩, hlt, hout⟩
  · simp only [↓reduceIte]
    rw [hm1]
    obtain ⟨g2, hlt, hout, hle, hp2⟩ := ofFresh_spec (c := jput C k x) g1
    refine ⟨⟨g2, by omega, fun w c hw hc' => hp2 w c (by omega) (hp1 w c hw hc')⟩, hlt, hout⟩

/-- A Java `Map` the runtime returns: a `PMap` version, or a JDK map (`Map.of()`). -/
inductive JMap where
  | pmap (v : Nat)
  | plain (c : Entries)

/-- The Java map `M` holds the entries `c` in heap `σ`. -/
def Holds (σ : Heap) : JMap → Entries → Prop
  | .pmap v, c => v < σ.vtop ∧ Content σ v c
  | .plain c', c => c' = c

theorem holds_keep {σ σ' : Heap} (hk : Keeps σ σ') {M : JMap} {c : Entries} (h : Holds σ M c) :
    Holds σ' M c := by
  cases M with
  | pmap v => exact ⟨by have := hk.2.1; exact Nat.lt_of_lt_of_le h.1 this, hk.2.2 v c h.1 h.2⟩
  | plain c' => exact h

theorem keeps_trans {σ σ' σ'' : Heap} (h1 : Keeps σ σ') (h2 : Keeps σ' σ'') : Keeps σ σ'' :=
  ⟨h2.1, Nat.le_trans h1.2.1 h2.2.1, fun w c hw hc => h2.2.2 w c (Nat.lt_of_lt_of_le hw h1.2.1) (h1.2.2 w c hw hc)⟩

theorem keeps_refl {σ : Heap} (hg : Good σ) : Keeps σ σ := ⟨hg, Nat.le_refl _, fun _ _ _ h => h⟩

-- model: `Map.of()` is an unmodifiable map of zero mappings; `new HashMap<>(m)` holds `m`'s
-- mappings; on a JDK map `get(k)` is the value `k` maps to or `null`, `containsKey(k)` whether it
-- maps to one, `getOrDefault(k, d)` the value or `d` (javadoc of `Map`, `HashMap`); generated
-- keys compare by `equals`, which on them is equality of the keys they encode (records, enums,
-- `BigInteger`, `String`, boxed scalars: their javadoc; `Pair` is a record).

/- source: runtime/java/leanto/rt/PMap.java
  public static <K, V> Map<K, V> edit(Map<K, V> m, Edit<K, V> f) {
    if (!(m instanceof PMap<K, V> old)) {
      HashMap<K, V> d = new HashMap<>(m);
      f.apply(d::put, d::remove);
      return of(d);
    }
    long w = old.lock.writeLock();
    try {
      HashMap<K, V> d = old.own();
      if (old.run > 2 * d.size() + 16) {
        // Cut the line once its notes outnumber 2n + 16: `old` keeps its entries and the update
        // gets a copy (amortized O(1)), so a kept older version holds O(n), not every later update.
        HashMap<K, V> c = new HashMap<>(d);
        f.apply(c::put, c::remove);
        return of(c);
      }
      List<Undo<K, V>> u = new ArrayList<>(1);
      f.apply(
          (k, v) -> {
            u.add(new Undo<>(k, d.containsKey(k), d.get(k)));
            d.put(k, v);
          },
          k -> {
            u.add(new Undo<>(k, d.containsKey(k), d.get(k)));
            d.remove(k);
          });
      PMap<K, V> out = new PMap<>(d, old.lock);
      out.run = old.run + u.size();
      old.data = null;
      old.next = out;
      old.undo = u;
      old.run = 0;
      return out;
    } finally {
      old.lock.unlockWrite(w);
    }
  }
-/
/- source: runtime/java/leanto/rt/Rt.java
  public static <K, V> Map<K, V> mapInsert(Map<K, V> m, K k, V v) {
    return PMap.insert(m, k, v);
  }
-/
/-- `Rt.mapInsert(m, k, v)` from heap `σ`: its possible results (a JDK map goes through
`edit`'s copy, then `of`). -/
inductive JInsert (σ : Heap) (k : Key) (x : Val) : JMap → JMap × Heap → Prop
  | plain {c : Entries} : JInsert σ k x (.plain c) (.pmap (ofFresh σ (jput c k x)).1, (ofFresh σ (jput c k x)).2)
  | pmap {v : Nat} {C : Entries} (cut : Bool) : Content σ v C →
      JInsert σ k x (.pmap v) (.pmap (pinsert σ v C k x cut).1, (pinsert σ v C k x cut).2)

theorem jinsert_spec {σ : Heap} {k : Key} {x : Val} {M M' : JMap} {σ' : Heap} {C : Entries}
    (hg : Good σ) (hM : Holds σ M C) (h : JInsert σ k x M (M', σ')) :
    Keeps σ σ' ∧ Holds σ' M' (jput C k x) := by
  cases h with
  | plain =>
    cases hM
    obtain ⟨g2, hlt, hout, hle, hp2⟩ := ofFresh_spec (c := jput C k x) hg
    exact ⟨⟨g2, hle, hp2⟩, hlt, hout⟩
  | pmap cut hc =>
    obtain ⟨hv, hc'⟩ := hM
    rw [content_det hc hc'] at *
    obtain ⟨hk, hlt, hout⟩ := pinsert_spec (k := k) (x := x) cut hg hv hc'
    exact ⟨hk, hlt, hout⟩

theorem jinsert_exists {σ : Heap} {k : Key} {x : Val} {M : JMap} {C : Entries}
    (hM : Holds σ M C) : ∃ r, JInsert σ k x M r := by
  cases M with
  | plain c => exact ⟨_, .plain⟩
  | pmap v => exact ⟨_, .pmap false hM.2⟩

/- source: runtime/java/leanto/rt/PMap.java
  private <R> R read(Function<HashMap<K, V>, R> f) {
    long s = lock.readLock();
    try {
      if (data != null) return f.apply(data);
    } finally {
      lock.unlockRead(s);
    }
    long w = lock.writeLock();
    try {
      return f.apply(own());
    } finally {
      lock.unlockWrite(w);
    }
  }
-/
/- source: runtime/java/leanto/rt/PMap.java
  public V get(Object k) {
    return read(d -> d.get(k));
  }
-/
/- source: runtime/java/leanto/rt/PMap.java
  public boolean containsKey(Object k) {
    return read(d -> d.containsKey(k));
  }
-/
/- source: runtime/java/leanto/rt/PMap.java
  public V getOrDefault(Object k, V dflt) {
    return read(d -> d.getOrDefault(k, dflt));
  }
-/
/-- A read (`get`, `containsKey`, `getOrDefault`) from heap `σ`: on a `PMap`, `read(f)` applies
`f` to the version's `HashMap`, after `own()` when it has none. -/
inductive JRead (σ : Heap) : JMap → Entries → Heap → Prop
  | plain {c : Entries} : JRead σ (.plain c) c σ
  | pmap {v : Nat} {C : Entries} : Content σ v C → JRead σ (.pmap v) C (ownStep σ v C).2

theorem jread_spec {σ σ' : Heap} {M : JMap} {C C' : Entries} (hg : Good σ) (hM : Holds σ M C)
    (h : JRead σ M C' σ') : Keeps σ σ' ∧ C' = C := by
  cases h with
  | plain => exact ⟨keeps_refl hg, hM⟩
  | pmap hc =>
    obtain ⟨hv, hc'⟩ := hM
    have e := content_det hc hc'
    subst e
    obtain ⟨g1, -, -, ht1, hp1⟩ := own_spec hg hv hc
    exact ⟨⟨g1, by omega, hp1⟩, rfl⟩

end Correctness.Runtime.JavaPMap
