import Correctness.EndToEnd.JavaModels
import Correctness.Runtime.JavaPMap

/-!
# Java's `Std.HashMap` primitives (link 4)

`map_empty` (`Rt.mapEmpty()`, `Map.of()`), `map_insert` (`Rt.mapInsert`, `PMap.insert`),
`map_get` (`Rt.mapGet`), `map_get_d` (`Rt.mapGetD`) and `map_contains` (`m.containsKey(k)`).
The evaluator's map is a `Std.HashMap.Raw Key Val`; a Java map is a `JMap` in a heap of
`PMap` versions (Correctness/Runtime/JavaPMap.lean). Each link says: from any heap that keeps
`PMap`'s invariant, where the Java map holds the evaluator's entries, the runtime's step exists,
every result of it keeps the invariant and every earlier map's entries (`Keeps`), and holds or
returns what the evaluator's operation does. On a well-formed map (`WF`, as every map the
evaluator builds from `∅` is) and a key already in the map's kind (`mapKeyIn m k = (m, k)`:
no literal key to convert). Part of Correctness/EndToEnd/JavaPrims.lean's table.
-/

namespace Correctness.EndToEnd

open Leanto.IR Leanto.IR.Eval Correctness.Eval Correctness.Runtime.JavaPMap

/-- The evaluator's map as entries. -/
def entriesOf (m : Std.HashMap.Raw Key Val) : Entries := fun q => m[q]?

/- source: runtime/java/leanto/rt/Rt.java
  public static <K, V> Map<K, V> mapEmpty() {
    return Map.of();
  }
-/
def jMapEmpty : JMap := .plain fun _ => none

/- source: runtime/java/leanto/rt/Rt.java
  public static <K, V> Optional<V> mapGet(Map<K, V> m, K k) {
    return Optional.ofNullable(m.get(k));
  }
-/
-- model: `Optional.ofNullable(x)` is empty for `null`, else holds `x` (javadoc).
def jMapGet (C : Entries) (k : Key) : Option Val := C k

/- source: runtime/java/leanto/rt/Rt.java
  public static <K, V> V mapGetD(Map<K, V> m, K k, V d) {
    return m.getOrDefault(k, d);
  }
-/
def jMapGetD (C : Entries) (k : Key) (d : Val) : Val := (C k).getD d

/-- `m.containsKey(k)`. -/
def jContainsKey (C : Entries) (k : Key) : Bool := (C k).isSome

/-! ### The statements -/

def JLMapEmpty : Prop := ∀ v, Ran .map_empty [] v →
  ∃ m, v = .map m ∧ m.WF ∧ ∀ σ, Holds σ jMapEmpty (entriesOf m)

/-- What a read of the evaluator's map `m` at `k` gives: `f` of the entries every read of a
Java map holding `m`'s entries returns. -/
def ReadsAs {α : Type} (m : Std.HashMap.Raw Key Val) (f : Entries → α) (r : α) : Prop :=
  ∀ σ M, Good σ → Holds σ M (entriesOf m) →
    (∃ C σ', JRead σ M C σ') ∧ ∀ C σ', JRead σ M C σ' → Keeps σ σ' ∧ r = f C

def JLMapInsert : Prop := ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState)
  (m : Std.HashMap.Raw Key Val) (kv : Val) (k : Key) (x r : Val),
  m.WF → kv.toKeyL p.layouts = some k → mapKeyIn m k = (m, k) →
  runM (evalPrim ap .map_insert [.map m, kv, x]) p s = .ok (r, s') →
  ∃ m', r = .map m' ∧ m'.WF ∧ ∀ σ M, Good σ → Holds σ M (entriesOf m) →
    (∃ res, JInsert σ k x M res) ∧ ∀ M' σ', JInsert σ k x M (M', σ') → Keeps σ σ' ∧ Holds σ' M' (entriesOf m')

def JLMapGet : Prop := ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState)
  (m : Std.HashMap.Raw Key Val) (kv : Val) (k : Key) (r : Val),
  m.WF → kv.toKeyL p.layouts = some k → mapKeyIn m k = (m, k) →
  runM (evalPrim ap .map_get [.map m, kv]) p s = .ok (r, s') →
  ReadsAs m (fun C => Val.opt (jMapGet C k)) r

def JLMapGetD : Prop := ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState)
  (m : Std.HashMap.Raw Key Val) (kv : Val) (k : Key) (d r : Val),
  m.WF → kv.toKeyL p.layouts = some k → mapKeyIn m k = (m, k) →
  runM (evalPrim ap .map_get_d [.map m, kv, d]) p s = .ok (r, s') →
  ReadsAs m (fun C => jMapGetD C k d) r

def JLMapContains : Prop := ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState)
  (m : Std.HashMap.Raw Key Val) (kv : Val) (k : Key) (r : Val),
  m.WF → kv.toKeyL p.layouts = some k → mapKeyIn m k = (m, k) →
  runM (evalPrim ap .map_contains [.map m, kv]) p s = .ok (r, s') →
  ReadsAs m (fun C => Val.bool (jContainsKey C k)) r

/-! ### The evaluator's runs -/

theorem keyOf_bind {β : Type} {p : Program} {s : EvalState} {kv : Val} {k : Key} (f : Key → EvalM β)
    (hk : kv.toKeyL p.layouts = some k) : runM (keyOf kv >>= f) p s = runM (f k) p s := by
  unfold keyOf
  rw [bind_assoc]
  show runM ((match kv.toKeyL p.layouts with | some key => pure key | none => _) >>= f) p s = _
  rw [hk]; rfl

theorem map_insert_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState)
    (m : Std.HashMap.Raw Key Val) (kv x : Val) (k : Key)
    (hk : kv.toKeyL p.layouts = some k) (hmk : mapKeyIn m k = (m, k)) :
    runM (evalPrimArms ap .map_insert [.map m, kv, x]) p s = .ok (.map (m.insert k x), s) := by
  unfold evalPrimArms
  dsimp only [mapOf, mapKeyOf]
  simp only [pure_bind, bind_assoc]
  rw [keyOf_bind _ hk]
  simp only [hmk]
  rfl

theorem map_get_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState)
    (m : Std.HashMap.Raw Key Val) (kv : Val) (k : Key)
    (hk : kv.toKeyL p.layouts = some k) (hmk : mapKeyIn m k = (m, k)) :
    runM (evalPrimArms ap .map_get [.map m, kv]) p s = .ok (.opt (m.get? k), s) := by
  unfold evalPrimArms
  dsimp only [mapOf, mapKeyOf]
  simp only [pure_bind, bind_assoc]
  rw [keyOf_bind _ hk]
  simp only [hmk]
  rfl

theorem map_get_d_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState)
    (m : Std.HashMap.Raw Key Val) (kv d : Val) (k : Key)
    (hk : kv.toKeyL p.layouts = some k) (hmk : mapKeyIn m k = (m, k)) :
    runM (evalPrimArms ap .map_get_d [.map m, kv, d]) p s = .ok (m.getD k d, s) := by
  unfold evalPrimArms
  dsimp only [mapOf, mapKeyOf]
  simp only [pure_bind, bind_assoc]
  rw [keyOf_bind _ hk]
  simp only [hmk]
  rfl

theorem map_contains_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState)
    (m : Std.HashMap.Raw Key Val) (kv : Val) (k : Key)
    (hk : kv.toKeyL p.layouts = some k) (hmk : mapKeyIn m k = (m, k)) :
    runM (evalPrimArms ap .map_contains [.map m, kv]) p s = .ok (.bool (m.contains k), s) := by
  unfold evalPrimArms
  dsimp only [mapOf, mapKeyOf]
  simp only [pure_bind, bind_assoc]
  rw [keyOf_bind _ hk]
  simp only [hmk]
  rfl

/-! ### The links -/

theorem readsAs_of {α : Type} {m : Std.HashMap.Raw Key Val} {f : Entries → α} {r : α}
    (hr : r = f (entriesOf m)) : ReadsAs m f r := by
  intro σ M hg hM
  refine ⟨?_, fun C σ' h => ?_⟩
  · cases M with
    | plain c => exact ⟨_, _, .plain⟩
    | pmap v => exact ⟨_, _, .pmap hM.2⟩
  · obtain ⟨hk, e⟩ := jread_spec hg hM h
    exact ⟨hk, by rw [e]; exact hr⟩

theorem jlink_map_empty : JLMapEmpty := by
  intro v h
  refine ⟨∅, (by obtain ⟨ap, p, s, s', h⟩ := h; have h := evalPrim_ok _ _ _ _ _ _ _ h; exact ((Prod.mk.inj (Except.ok.inj h)).1).symm), Std.HashMap.Raw.WF.empty, fun σ => ?_⟩
  show (fun _ => none) = entriesOf ∅
  funext q
  simp [entriesOf]

theorem jlink_map_insert : JLMapInsert := by
  intro ap p s s' m kv k x r hm hk hmk h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [map_insert_run ap p s m kv x k hk hmk] at h
  refine ⟨m.insert k x, (Prod.mk.inj (Except.ok.inj h)).1.symm, hm.insert, fun σ M hg hM => ?_⟩
  refine ⟨jinsert_exists hM, fun M' σ' hi => ?_⟩
  obtain ⟨hkp, hh⟩ := jinsert_spec hg hM hi
  refine ⟨hkp, ?_⟩
  have e : entriesOf (m.insert k x) = jput (entriesOf m) k x := by
    funext q
    simp only [entriesOf, jput, Std.HashMap.Raw.getElem?_insert hm]
  rw [e]; exact hh

theorem jlink_map_get : JLMapGet := by
  intro ap p s s' m kv k r hm hk hmk h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [map_get_run ap p s m kv k hk hmk] at h
  apply readsAs_of
  rw [← (Prod.mk.inj (Except.ok.inj h)).1]
  simp [jMapGet, entriesOf, Std.HashMap.Raw.get?_eq_getElem?]

theorem jlink_map_get_d : JLMapGetD := by
  intro ap p s s' m kv k d r hm hk hmk h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [map_get_d_run ap p s m kv d k hk hmk] at h
  apply readsAs_of
  rw [← (Prod.mk.inj (Except.ok.inj h)).1]
  simp [jMapGetD, entriesOf, Std.HashMap.Raw.getD_eq_getD_getElem? hm]

theorem jlink_map_contains : JLMapContains := by
  intro ap p s s' m kv k r hm hk hmk h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [map_contains_run ap p s m kv k hk hmk] at h
  apply readsAs_of
  rw [← (Prod.mk.inj (Except.ok.inj h)).1]
  simp [jContainsKey, entriesOf, Std.HashMap.Raw.contains_eq_isSome_getElem? hm]

end Correctness.EndToEnd
