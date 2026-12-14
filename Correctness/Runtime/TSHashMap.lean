/-!
# `runtime/ts/runtime.ts`: `PMap`'s versions keep their entries (M4, beyond arithmetic, HashMap)

`Std.HashMap` is a `PMap`: the newest version of a line of updates owns a host `Map`; an update
changes that `Map` in place and leaves the old version a note of how to undo it. The claim
that matters is Lean's: **an update returns the new map and every older version still has its
old entries**. This file proves it for the version chain, transcribing `#own` (the walk down
the chain and the replay of the notes) and `edit` (all four paths: a `PMap` being read, an
object key needing a `ValueMap`, the line cut, and the in-place update).

Model (trusted, `-- model:`). A host `Map` is a function `K → Option V` (key to its value, if
present): `set`, `delete`, `has`, `get` are ECMA-262 `Map.prototype.*` (§24.1.3) on keys that
compare by SameValueZero, which for the builtin keys `bigint`, `string`, `boolean` is equality, and for
object keys is the value equality the `ValueMap` implements. **Not proved here:** that `ValueMap`
(the `KeyFn` hash index) implements this function model; and that a host `Map` object is held by
at most one `PMap` (ownership: `new PMap(d)` takes `d` from `old`, `copyMap` copies, and
`PMap.data` hands it only to read-only callers). The model holds `Map`s as values, so it takes
that ownership as given. Also not modelled: entry order (iteration), `size` (the cut test is a
free boolean `cut`: correctness holds whichever way it falls), `kf`/`adopt` (only indexes keys).
A `PMap` is a cell of a heap; `Own h i m` says version `i` has the entries `m`, by the same two
cases as `#own`: it holds its own `Map`, or it undoes its notes on the next version's.
-/

namespace Correctness.Runtime.TSHashMap

set_option linter.unusedSectionVars false

variable {K V : Type} [DecidableEq K] [Inhabited V]

/-- -- model: a host `Map<K, V>` (ECMA-262 §24.1): key to value, if present. -/
abbrev M (K V : Type) := K → Option V

/-- -- model: `d.set(k, v)`. -/
def mset (d : M K V) (k : K) (v : V) : M K V := fun k' => if k' = k then some v else d k'

/-- -- model: `d.delete(k)`. -/
def mdel (d : M K V) (k : K) : M K V := fun k' => if k' = k then none else d k'

/-- -- model: `d.has(k)`. -/
def mhas (d : M K V) (k : K) : Bool := (d k).isSome

/-- -- model: `d.get(k)`, `undefined` (here `default`) when absent. -/
def mget (d : M K V) (k : K) : V := (d k).getD default

/-- One note: `[k, had, x]`. -/
abbrev Ent (K V : Type) := K × Bool × V

/-- The body of `for (let j = u.length - 1; j >= 0; j--)`:
`const [k, had, x] = u[j]!; if (had) data.set(k, x as V); else data.delete(k);` -/
def restore (e : Ent K V) (d : M K V) : M K V :=
  if e.2.1 then mset d e.1 e.2.2 else mdel d e.1

/-- The inner `for`: notes last first. -/
def undoApply (u : List (Ent K V)) (d : M K V) : M K V := u.foldr restore d

/-- One cell of the heap: the fields of a `PMap` (`#data`, `#next`, `#undo`, `#run`,
`#readers`). `#next` is a heap index (`0` when null). -/
structure Cell (K V : Type) where
  data : Option (M K V)
  next : Nat
  undo : List (Ent K V)
  run : Nat
  readers : Nat

/-- A heap of `PMap`s: cells `0 … top - 1` exist. -/
structure H (K V : Type) where
  c : Nat → Cell K V
  top : Nat

/-- A new cell at index `top`: `new PMap(d)` (`#next = null`, `#undo = []`, `#run = 0`,
`#readers = 0`). -/
def fresh (d : M K V) : Cell K V := ⟨some d, 0, [], 0, 0⟩

def alloc (h : H K V) (cell : Cell K V) : H K V :=
  ⟨fun j => if j = h.top then cell else h.c j, h.top + 1⟩

/-- The cell after `this.#data = data; this.#next = null; this.#undo = []; this.#run = 0`. -/
def mat (c : Cell K V) (d : M K V) : Cell K V := ⟨some d, 0, [], 0, c.readers⟩

def upd (h : H K V) (i : Nat) (cell : Cell K V) : H K V :=
  ⟨fun j => if j = i then cell else h.c j, h.top⟩

/-- Version `i` has the entries `m`. -/
inductive Own (h : H K V) : Nat → M K V → Prop
  | base {i d} : i < h.top → (h.c i).data = some d → Own h i d
  | link {i m} : i < h.top → (h.c i).data = none → Own h (h.c i).next m →
      Own h i (undoApply (h.c i).undo m)

/-- Every version has entries. -/
def WF (h : H K V) : Prop := ∀ j, j < h.top → ∃ m, Own h j m

theorem Own.lt {h : H K V} {i m} (o : Own h i m) : i < h.top := by
  cases o <;> assumption

/-- A version's entries are one thing. -/
theorem Own.det {h : H K V} {i m m'} (o : Own h i m) (o' : Own h i m') : m = m' := by
  induction o generalizing m' with
  | base hi hd =>
    cases o' with
    | base _ hd' => rw [hd] at hd'; exact Option.some.inj hd'
    | link _ hd' _ => rw [hd] at hd'; cases hd'
  | link hi hd _ ih =>
    cases o' with
    | base _ hd' => rw [hd] at hd'; cases hd'
    | link _ _ o2 => rw [ih o2]

/-- Changing cells never changes what versions have, provided each changed old cell still
has what it had. -/
theorem Own.mono {h h' : H K V} (ht : h.top ≤ h'.top)
    (hs : ∀ j, j < h.top → h'.c j ≠ h.c j → ∀ m, Own h j m → Own h' j m)
    {j m} (o : Own h j m) : Own h' j m := by
  induction o with
  | @base i d hi hd =>
    by_cases he : h'.c i = h.c i
    · exact Own.base (Nat.lt_of_lt_of_le hi ht) (by rw [he]; exact hd)
    · exact hs i hi he _ (Own.base hi hd)
  | @link i m hi hd o ih =>
    by_cases he : h'.c i = h.c i
    · have := Own.link (h := h') (i := i) (Nat.lt_of_lt_of_le hi ht) (by rw [he]; exact hd)
        (by rw [he]; exact ih)
      rw [he] at this; exact this
    · exact hs i hi he _ (Own.link hi hd o)

/-! ### `#own` -/

/- source: runtime/ts/runtime.ts
  /** This version's entries, held by it alone. */
  #own(): Map<K, V> {
    if (this.#data !== null) return this.#data;
    // (from `this`, whose data is null: its undo, then the chain's)
    const undos: Undo<K, V>[] = [this.#undo];
    let v = this.#next!;
    while (v.#data === null) {
      undos.push(v.#undo);
      v = v.#next!;
    }
    const data = copyMap(v.#data);
    for (let i = undos.length - 1; i >= 0; i--) {
      const u = undos[i]!;
      for (let j = u.length - 1; j >= 0; j--) {
        const [k, had, x] = u[j]!;
        if (had) data.set(k, x as V);
        else data.delete(k);
      }
    }
    this.#data = data;
    this.#next = null;
    this.#undo = [];
    this.#run = 0;
    return data;
  }
-/

/-- The `while` loop: `undos` so far, the vertex `v`; the model takes a fuel (the loop
terminates on a chain, which `Own` is). It returns the notes (`this`'s first) and `v`'s data. -/
def walk (h : H K V) : Nat → Nat → List (List (Ent K V)) → Option (List (List (Ent K V)) × M K V)
  | 0, _, _ => none
  | fuel + 1, v, undos =>
    match (h.c v).data with
    | some d => some (undos, d)
    | none => walk h fuel (h.c v).next (undos ++ [(h.c v).undo])

/-- `#own()` of version `i`: the entries it returns, and the heap after (`this.#data = data;
this.#next = null; this.#undo = []; this.#run = 0`). `copyMap` is the identity on the model. -/
def ownStep (h : H K V) (i fuel : Nat) : Option (M K V × H K V) :=
  match (h.c i).data with
  | some d => some (d, h)
  | none =>
    match walk h fuel (h.c i).next [(h.c i).undo] with
    | none => none
    | some (undos, base) =>
      -- `for (i = undos.length - 1; i >= 0; i--)` applies the last list first
      let data := undos.foldr undoApply base
      some (data, upd h i (mat (h.c i) data))

theorem walk_of_own {h : H K V} {v m} (o : Own h v m) :
    ∀ acc, ∃ fuel us d, walk h fuel v acc = some (acc ++ us, d) ∧ us.foldr undoApply d = m := by
  induction o with
  | @base i d hi hd => intro acc; exact ⟨1, [], d, by simp [walk, hd], rfl⟩
  | @link i m hi hd o ih =>
    intro acc
    obtain ⟨f, us, d, hw, hf⟩ := ih (acc ++ [(h.c i).undo])
    refine ⟨f + 1, (h.c i).undo :: us, d, ?_, ?_⟩
    · simp only [walk, hd]; rw [hw]; simp
    · simp only [List.foldr_cons, hf]

/-- `#own` returns the version's entries, and leaves every version's entries as they were. -/
theorem ownStep_spec {h : H K V} {i m} (o : Own h i m) :
    ∃ fuel, ∃ h1, ownStep h i fuel = some (m, h1) ∧ h1.top = h.top ∧
      (∀ j, j ≠ i → h1.c j = h.c j) ∧ (h1.c i).data = some m ∧ (h1.c i).readers = (h.c i).readers ∧
      (∀ j v, Own h j v → Own h1 j v) := by
  have key : ∀ h1 : H K V, h1.top = h.top → (∀ j, j ≠ i → h1.c j = h.c j) →
      (h1.c i).data = some m → ∀ j v, Own h j v → Own h1 j v := by
    intro h1 ht hj hd j v oj
    refine Own.mono (by omega) ?_ oj
    intro j' hj' hne w ow
    by_cases hji : j' = i
    · subst hji
      have := Own.det ow o
      subst this
      exact Own.base (by omega) hd
    · exact absurd (hj j' hji) hne
  cases o with
  | @base _ d hi hd =>
    refine ⟨1, h, ?_, rfl, fun _ _ => rfl, hd, rfl, fun _ _ x => x⟩
    simp [ownStep, hd]
  | @link _ m' hi hd o' =>
    obtain ⟨f, us, d, hw, hf⟩ := walk_of_own o' [(h.c i).undo]
    have e : ([(h.c i).undo] ++ us).foldr undoApply d = undoApply (h.c i).undo m' := by
      simp [hf]
    have hd1 : (upd h i (mat (h.c i) (undoApply (h.c i).undo m'))).c i =
        mat (h.c i) (undoApply (h.c i).undo m') := by simp [upd]
    refine ⟨f, upd h i (mat (h.c i) (undoApply (h.c i).undo m')), ?_, rfl, ?_, ?_, ?_, ?_⟩
    · simp only [ownStep, hd, hw, e]
    · intro j hj; simp [upd, hj]
    · rw [hd1]; rfl
    · rw [hd1]; rfl
    · apply key
      · rfl
      · intro j hj; simp [upd, hj]
      · rw [hd1]; rfl

/-! ### `edit` -/

/-- What `f` is handed: a `set` or a `delete`. -/
inductive Op (K V : Type) where
  | set (k : K) (v : V)
  | del (k : K)

/-- The plain callbacks `(k, v) => d.set(k, v)`, `(k) => d.delete(k)`. -/
def applyOp (d : M K V) : Op K V → M K V
  | .set k v => mset d k v
  | .del k => mdel d k

def applyOps (ops : List (Op K V)) (d : M K V) : M K V := ops.foldl applyOp d

/-- The logging callbacks: `u.push([k, d.has(k), d.get(k)]); d.set(k, v)` (or `d.delete(k)`). -/
def logOps : List (Op K V) → M K V → List (Ent K V) → M K V × List (Ent K V)
  | [], d, u => (d, u)
  | op :: ops, d, u =>
    let k := match op with | .set k _ => k | .del k => k
    logOps ops (applyOp d op) (u ++ [(k, mhas d k, mget d k)])

theorem restore_applyOp (d : M K V) (op : Op K V) :
    restore (match op with | .set k _ => k | .del k => k, mhas d (match op with | .set k _ => k | .del k => k),
      mget d (match op with | .set k _ => k | .del k => k)) (applyOp d op) = d := by
  cases op with
  | set k v =>
    funext k'
    by_cases hk : k' = k
    · subst hk; cases hd : d k' <;> simp [restore, applyOp, mset, mdel, mhas, mget, hd]
    · cases hd : d k <;> simp [restore, applyOp, mset, mdel, mhas, mget, hk, hd]
  | del k =>
    funext k'
    by_cases hk : k' = k
    · subst hk; cases hd : d k' <;> simp [restore, applyOp, mset, mdel, mhas, mget, hd]
    · cases hd : d k <;> simp [restore, applyOp, mset, mdel, mhas, mget, hk, hd]

theorem logOps_undo (ops : List (Op K V)) :
    ∀ (d : M K V) (u : List (Ent K V)) d' u', logOps ops d u = (d', u') →
      d' = applyOps ops d ∧ undoApply u' d' = undoApply u d := by
  induction ops with
  | nil => intro d u d' u' h; simp [logOps] at h; obtain ⟨rfl, rfl⟩ := h; simp [applyOps]
  | cons op ops ih =>
    intro d u d' u' h
    simp only [logOps] at h
    obtain ⟨h1, h2⟩ := ih _ _ _ _ h
    refine ⟨by simpa [applyOps] using h1, ?_⟩
    rw [h2]
    simp only [undoApply, List.foldr_append, List.foldr_cons, List.foldr_nil]
    rw [restore_applyOp]

/- source: runtime/ts/runtime.ts
    const old = m instanceof PMap && m.#readers === 0 ? m : null;
    let data = old !== null ? old.#own() : copyMap(m);
    let undo: Undo<K, V> | null = old !== null ? [] : null;
    if (kf !== undefined && data instanceof ValueMap) data.adopt(kf);
    if (objectKeys && !(data instanceof ValueMap)) {
      data = new ValueMap(data, kf);
      undo = null;
    } else if (old !== null && old.#run > 2 * data.size + 16) {
      // cut the line: `old` keeps its entries, the update gets a copy
      data = copyMap(data);
      undo = null;
    }
    const d = data;
    const u = undo;
    if (old === null || u === null) {
      f((k, v) => d.set(k, v), (k) => d.delete(k));
      return new PMap(d);
    }
    f(
      (k, v) => {
        u.push([k, d.has(k), d.get(k)]);
        d.set(k, v);
      },
      (k) => {
        u.push([k, d.has(k), d.get(k)]);
        d.delete(k);
      },
    );
    const out = new PMap(d);
    out.#run = old.#run + u.length;
    old.#data = null;
    old.#next = out;
    old.#undo = u;
    old.#run = 0;
    return out;
  }
-/

/-- `edit` on the version `i` (a `PMap`). `needConv`: `objectKeys && !(data instanceof
ValueMap)`; `cut`: `old.#run > 2 * data.size + 16`. Both are free: they only choose a path.
Returns the new heap and the new version. -/
def edit (h : H K V) (i fuel : Nat) (needConv cut : Bool) (ops : List (Op K V)) :
    Option (H K V × Nat) :=
  match ownStep h i fuel with
  | none => none
  | some (d, h1) =>
    if (h.c i).readers = 0 then
      if needConv then some (alloc h1 (fresh (applyOps ops d)), h1.top)
      else if cut then some (alloc h1 (fresh (applyOps ops d)), h1.top)
      else
        match logOps ops d [] with
        | (d', u) =>
          let out := h1.top
          let h2 := alloc h1 { fresh d' with run := (h1.c i).run + u.length }
          some (upd h2 i { h2.c i with data := none, next := out, undo := u, run := 0 }, out)
    else some (alloc h1 (fresh (applyOps ops d)), h1.top)

/-- An update returns the new map: its entries are the old ones with the updates applied. -/
theorem edit_new {h : H K V} {i m} (o : Own h i m) (needConv cut : Bool) (ops : List (Op K V)) :
    ∃ fuel h' out, edit h i fuel needConv cut ops = some (h', out) ∧
      Own h' out (applyOps ops m) ∧
      (∀ j v, Own h j v → Own h' j v) ∧ (WF h → WF h') := by
  obtain ⟨fuel, h1, hs, ht, hc, hd, hr, hpres⟩ := ownStep_spec o
  have o1 : Own h1 i m := Own.base (by have := o.lt; omega) hd
  -- a fresh version holding `d'` is a version with entries `d'`, and nothing else moves
  have fresh_ok : ∀ d' : M K V, ∃ h2 : H K V, h2 = alloc h1 (fresh d') ∧ Own h2 h1.top d' ∧
      ∀ j v, Own h1 j v → Own h2 j v := by
    intro d'
    refine ⟨_, rfl, Own.base (by simp [alloc]) (by simp [alloc, fresh]), ?_⟩
    intro j v oj
    refine Own.mono (by simp [alloc]) ?_ oj
    intro j' hj' hne
    exfalso; apply hne
    have : j' ≠ h1.top := by omega
    simp [alloc, this]
  have wf_of : ∀ h' : H K V, (∀ j v, Own h j v → Own h' j v) → (∃ out, h'.top = h.top + 1 ∧ out = h.top ∧
      ∃ d', Own h' out d') → WF h → WF h' := by
    rintro h' hp ⟨out, ht', rfl, d', hd'⟩ hwf j hj
    by_cases hjt : j < h.top
    · obtain ⟨v, ov⟩ := hwf j hjt; exact ⟨v, hp _ _ ov⟩
    · have : j = h.top := by omega
      subst this; exact ⟨d', hd'⟩
  have simple : ∀ (d' : M K V) , d' = applyOps ops m →
      ∃ h' out, (h' = alloc h1 (fresh d') ∧ out = h1.top) ∧ Own h' out d' ∧
        (∀ j v, Own h j v → Own h' j v) ∧ (WF h → WF h') := by
    intro d' hd'
    obtain ⟨h2, rfl, ho, hp⟩ := fresh_ok d'
    refine ⟨_, _, ⟨rfl, rfl⟩, ho, fun j v oj => hp _ _ (hpres _ _ oj), ?_⟩
    apply wf_of _ (fun j v oj => hp _ _ (hpres _ _ oj))
    exact ⟨h1.top, by simp [alloc, ht], by rw [ht], _, ho⟩
  refine ⟨fuel, ?_⟩
  by_cases hr0 : (h.c i).readers = 0
  · by_cases hn : needConv = true
    · obtain ⟨h', out, ⟨e1, e2⟩, r⟩ := simple (applyOps ops m) rfl
      refine ⟨h', out, ?_, r⟩
      simp [edit, hs, hr0, hn, e1, e2]
    · by_cases hcut : cut = true
      · obtain ⟨h', out, ⟨e1, e2⟩, r⟩ := simple (applyOps ops m) rfl
        refine ⟨h', out, ?_, r⟩
        simp [edit, hs, hr0, hn, hcut, e1, e2]
      · -- the in-place update
        have hi1 : i < h1.top := by have := o.lt; omega
        have hne : i ≠ h1.top := by omega
        rcases hl : logOps ops m [] with ⟨d', u⟩
        obtain ⟨hd', hu⟩ := logOps_undo ops m [] d' u hl
        have hu' : undoApply u d' = m := by rw [hu]; rfl
        obtain ⟨h', hh'⟩ : ∃ h' : H K V, h' = upd (alloc h1 { fresh d' with run := (h1.c i).run + u.length }) i
          { (alloc h1 { fresh d' with run := (h1.c i).run + u.length }).c i with
            data := none, next := h1.top, undo := u, run := 0 } := ⟨_, rfl⟩
        have ci : h'.c i = { (h1.c i) with data := none, next := h1.top, undo := u, run := 0 } := by
          simp [hh', upd, alloc, hne.symm.symm, show i ≠ h1.top from hne]
        have co : h'.c h1.top = { fresh d' with run := (h1.c i).run + u.length } := by
          simp [hh', upd, alloc, hne.symm]
        have htop : h'.top = h1.top + 1 := by simp [hh', upd, alloc]
        have oout : Own h' h1.top d' :=
          Own.base (by omega) (by rw [co]; rfl)
        have oi : Own h' i m := by
          have := Own.link (h := h') (i := i) (m := d') (by omega) (by rw [ci])
            (by rw [ci]; exact oout)
          rw [ci] at this
          simpa [hu'] using this
        have hp : ∀ j v, Own h j v → Own h' j v := by
          intro j v oj
          refine Own.mono (h := h1) (by omega) ?_ (hpres _ _ oj)
          intro j' hj' hne' w ow
          have : j' = i := by
            by_cases hji : j' = i
            · exact hji
            · exfalso; apply hne'
              simp [hh', upd, alloc, hji, show j' ≠ h1.top by omega]
          subst this
          rw [Own.det ow o1]; exact oi
        refine ⟨h', h1.top, ?_, (by rw [← hd']; exact oout), hp, ?_⟩
        · simp only [edit, hs, hr0, hn, hcut, hl]
          simp; exact hh'.symm
        · intro hwf j hj
          by_cases hjt : j < h.top
          · obtain ⟨v, ov⟩ := hwf j hjt; exact ⟨v, hp _ _ ov⟩
          · have : j = h1.top := by omega
            subst this; exact ⟨d', oout⟩
  · obtain ⟨h', out, ⟨e1, e2⟩, r⟩ := simple (applyOps ops m) rfl
    refine ⟨h', out, ?_, r⟩
    simp [edit, hs, hr0, e1, e2]

end Correctness.Runtime.TSHashMap
