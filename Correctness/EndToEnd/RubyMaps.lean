import Correctness.EndToEnd.RubyMisc
import Correctness.Runtime.RubyPMap
import Correctness.Eval.KeyBEq

/-!
# Ruby links: maps (`map_empty`, `map_insert`, `map_get_d`, `map_get`, `map_contains`,
`map_erase`, `map_union`)

A generated map is a frozen `Hash` or a `PMap` version (Correctness/Runtime/RubyPMap.lean,
which proves the runtime's functions on them, every version keeping its map). The IR
evaluator's map is a `Std.HashMap.Raw Key Val`. A Ruby map *represents* one (`MRep`) when:

* the `Raw` is well-formed (`WF`: the evaluator builds every map from `∅` by its
  operations, which keep it; not proved here, a hypothesis);
* the keys involved form a set `S` of one kind: `convertKeyLike` of one by another is
  the key itself (`Closed`), so the evaluator's `mapKeyIn` converts nothing;
* Ruby compares keys by `eql?`, a function `rk` of the key a Ruby value mirrors (values
  mirror the IR), and `rk` tells the keys of `S` apart (as it does for keys of one type);
* each key of `S` reads the same in both, every key of the `Raw` is in `S`, and every
  key of the Ruby map is `rk` of a key in `S`.

Each link states: from a representation, the Ruby function ends, and every run that ends
gives the IR's value, a map representing the IR's map, the heap's invariant, and every
other map still reading as before (`Keeps`).
-/

namespace Correctness.EndToEnd

open Leanto.IR Leanto.IR.Eval Leanto.EndToEnd Correctness.Eval
open Correctness.Runtime.RubyPMap

/-- The keys of `S` are of one kind: none converts another. -/
def Closed (S : Key → Prop) : Prop := ∀ t k, S t → S k → convertKeyLike t k = k

/-- The Ruby map with entries `h` represents the evaluator's map `m`, on the keys `S`. -/
structure MRep {R : Type} [DecidableEq R] (rk : Key → R) (S : Key → Prop)
    (h : RH R Val) (m : Std.HashMap.Raw Key Val) : Prop where
  wf : m.WF
  get : ∀ k, S k → hGet h (rk k) = m[k]?
  keys : ∀ k, k ∈ m → S k
  inj : ∀ a b, S a → S b → rk a = rk b → a = b
  rkeys : ∀ r, (hGet h r).isSome → ∃ k, S k ∧ rk k = r

theorem MRep.heq {R : Type} [DecidableEq R] {rk : Key → R} {S : Key → Prop} {h g : RH R Val}
    {m : Std.HashMap.Raw Key Val} (hr : MRep rk S h m) (he : Correctness.Runtime.RubyPMap.HEq g h) : MRep rk S g m :=
  ⟨hr.wf, fun k hk => by rw [he]; exact hr.get k hk, hr.keys, hr.inj,
    fun r hs => hr.rkeys r (by rw [← he r]; exact hs)⟩

theorem raw_mem_of_toList {m : Std.HashMap.Raw Key Val} (hw : m.WF) {s : Key} {v : Val}
    (h : (s, v) ∈ m.toList) : s ∈ m := by
  rw [Std.HashMap.Raw.mem_toList_iff_getElem?_eq_some hw] at h
  rw [Std.HashMap.Raw.mem_iff_contains, Std.HashMap.Raw.contains_eq_isSome_getElem? hw, h]; rfl

/-- With the keys of one kind, `mapKeyIn` converts neither the map nor the key. -/
theorem mapKeyIn_closed {m : Std.HashMap.Raw Key Val} {S : Key → Prop} (hw : m.WF)
    (hkeys : ∀ k, k ∈ m → S k) (hc : Closed S) {kk : Key} (hk : S kk) : mapKeyIn m kk = (m, kk) := by
  have hall : ∀ t, S t → (m.toList.any fun (p : Key × Val) => !(convertKeyLike t p.1 == p.1)) = false := by
    intro t ht
    rw [List.any_eq_false]
    rintro ⟨s, v⟩ hs
    have := hc t s ht (hkeys s (raw_mem_of_toList hw hs))
    simp [this]
  unfold mapKeyIn
  cases hf : m.keys.find? keySample? with
  | some t =>
    have ht : t ∈ m := (Std.HashMap.Raw.mem_keys hw).mp (List.mem_of_find?_eq_some hf)
    have hS := hkeys t ht
    simp only [hall t hS, Bool.false_eq_true, ↓reduceIte, hc t kk hS hk]
  | none =>
    simp only
    split
    · simp only [hall kk hk, Bool.false_eq_true, ↓reduceIte, hc kk kk hk hk]
    · rfl

theorem keyOf_ok {kv : Val} {kk : Key} {p : Program} {s : EvalState} (h : kv.toKeyL p.layouts = some kk) :
    runM (keyOf kv) p s = .ok (kk, s) := by
  have hr : (read : EvalM Program) p s = Except.ok (p, s) := rfl
  simp only [keyOf, runM, ReaderT.run, StateT.run, bind, ReaderT.bind, StateT.bind, hr, Except.bind, h]
  rfl

theorem mapKeyOf_ok {m : Std.HashMap.Raw Key Val} {S : Key → Prop} (hw : m.WF)
    (hkeys : ∀ k, k ∈ m → S k) (hc : Closed S) {kv : Val} {kk : Key} {p : Program} {s : EvalState}
    (hkv : kv.toKeyL p.layouts = some kk) (hk : S kk) : runM (mapKeyOf m kv) p s = .ok ((m, kk), s) := by
  unfold mapKeyOf
  have := keyOf_ok (s := s) hkv
  simp only [runM, ReaderT.run, StateT.run, bind, ReaderT.bind, StateT.bind] at this ⊢
  rw [this]; simp only [Except.bind, mapKeyIn_closed hw hkeys hc hk]; rfl

/-- The hypotheses every map link takes: the Ruby map value `mo` reads as `h`, which
represents the evaluator's `m` on the keys `S`; the key value `kv` is the key `kk`, of `S`. -/
structure MapArg {R : Type} [DecidableEq R] (rk : Key → R) (S : Key → Prop) (H : Heap R Val)
    (mo : RMap R Val) (h : RH R Val) (m : Std.HashMap.Raw Key Val) : Prop where
  inv : Inv H
  den : MDen H mo h
  rep : MRep rk S h m
  closed : Closed S

/-- The evaluator's run of a map primitive whose first two arguments are a map and a key. -/
theorem map_key_run {R : Type} [DecidableEq R] {rk : Key → R} {S : Key → Prop} {H : Heap R Val}
    {mo : RMap R Val} {h : RH R Val} {m : Std.HashMap.Raw Key Val} (ha : MapArg rk S H mo h m)
    {kv : Val} {kk : Key} {p : Program} {s : EvalState} (hkv : kv.toKeyL p.layouts = some kk) (hk : S kk)
    {β : Type} {f : Std.HashMap.Raw Key Val → Key → EvalM β} {r}
    (h1 : runM (do let mk ← mapKeyOf m kv; f mk.1 mk.2) p s = r) : runM (f m kk) p s = r := by
  have hm := mapKeyOf_ok (s := s) ha.rep.wf ha.rep.keys ha.closed hkv hk
  rw [← h1]
  simp only [runM, ReaderT.run, StateT.run, bind, ReaderT.bind, StateT.bind] at hm ⊢
  rw [hm]; rfl

/-! ## Reads -/

def RLMapGetD : Prop :=
  ∀ (R : Type) [DecidableEq R] (rk : Key → R) (S : Key → Prop) (H : Heap R Val) (mo : RMap R Val)
    (h : RH R Val) (m : Std.HashMap.Raw Key Val) (kv d : Val) (kk : Key) (p : Program),
    MapArg rk S H mo h m → kv.toKeyL p.layouts = some kk → S kk →
    ∀ v, (∃ ap s s', runM (evalPrim ap .map_get_d [.map m, kv, d]) p s = .ok (v, s')) →
    (∃ n r, rbMapGetD n mo (rk kk) d H = some r) ∧
    ∀ n y H', rbMapGetD n mo (rk kk) d H = some (y, H') → y = v ∧ Inv H' ∧ Keeps H H'

def RLMapGet : Prop :=
  ∀ (R : Type) [DecidableEq R] (rk : Key → R) (S : Key → Prop) (H : Heap R Val) (mo : RMap R Val)
    (h : RH R Val) (m : Std.HashMap.Raw Key Val) (kv : Val) (kk : Key) (p : Program),
    MapArg rk S H mo h m → kv.toKeyL p.layouts = some kk → S kk →
    ∀ v, (∃ ap s s', runM (evalPrim ap .map_get [.map m, kv]) p s = .ok (v, s')) →
    (∃ n r, rbMapGet n mo (rk kk) H = some r) ∧
    ∀ n y H', rbMapGet n mo (rk kk) H = some (y, H') → v = .opt y ∧ Inv H' ∧ Keeps H H'

def RLMapContains : Prop :=
  ∀ (R : Type) [DecidableEq R] (rk : Key → R) (S : Key → Prop) (H : Heap R Val) (mo : RMap R Val)
    (h : RH R Val) (m : Std.HashMap.Raw Key Val) (kv : Val) (kk : Key) (p : Program),
    MapArg rk S H mo h m → kv.toKeyL p.layouts = some kk → S kk →
    ∀ v, (∃ ap s s', runM (evalPrim ap .map_contains [.map m, kv]) p s = .ok (v, s')) →
    (∃ n r, rbMapContains n mo (rk kk) H = some r) ∧
    ∀ n y H', rbMapContains n mo (rk kk) H = some (y, H') → v = .bool y ∧ Inv H' ∧ Keeps H H'

theorem rlink_map_get_d : RLMapGetD := by
  intro R _ rk S H mo h m kv d kk p ha hkv hk v ⟨ap, s, s', hrun⟩
  have h1 := evalPrim_ok _ _ _ _ _ _ _ hrun
  unfold evalPrimArms at h1; dsimp only [mapOf] at h1; simp only [pure_bind] at h1
  have h2 := map_key_run (f := fun mm kk => (pure (mm.getD kk d) : EvalM Val)) ha hkv hk h1
  obtain ⟨rfl, -⟩ := runM_pure_ok' h2
  refine ⟨?_, fun n y H' hr => ?_⟩
  · obtain ⟨n, r, hr⟩ := rbRead_total ha.den
    exact ⟨n, _, by rw [rbMapGetD, hr]; rfl⟩
  · obtain ⟨rfl, hI', hk'⟩ := rbMapGetD_spec ha.inv ha.den hr
    refine ⟨?_, hI', hk'⟩
    rw [ha.rep.get kk hk, Std.HashMap.Raw.getD_eq_getD_getElem? ha.rep.wf]

theorem rlink_map_get : RLMapGet := by
  intro R _ rk S H mo h m kv kk p ha hkv hk v ⟨ap, s, s', hrun⟩
  have h1 := evalPrim_ok _ _ _ _ _ _ _ hrun
  unfold evalPrimArms at h1; dsimp only [mapOf] at h1; simp only [pure_bind] at h1
  have h2 := map_key_run (f := fun mm kk => (pure (Val.opt (mm.get? kk)) : EvalM Val)) ha hkv hk h1
  obtain ⟨rfl, -⟩ := runM_pure_ok' h2
  refine ⟨?_, fun n y H' hr => ?_⟩
  · obtain ⟨n, r, hr⟩ := rbRead_total ha.den
    exact ⟨n, _, by rw [rbMapGet, hr]; rfl⟩
  · obtain ⟨rfl, hI', hk'⟩ := rbMapGet_spec ha.inv ha.den hr
    refine ⟨?_, hI', hk'⟩
    rw [ha.rep.get kk hk, Std.HashMap.Raw.get?_eq_getElem?]

theorem rlink_map_contains : RLMapContains := by
  intro R _ rk S H mo h m kv kk p ha hkv hk v ⟨ap, s, s', hrun⟩
  have h1 := evalPrim_ok _ _ _ _ _ _ _ hrun
  unfold evalPrimArms at h1; dsimp only [mapOf] at h1; simp only [pure_bind] at h1
  have h2 := map_key_run (f := fun mm kk => (pure (Val.bool (mm.contains kk)) : EvalM Val)) ha hkv hk h1
  obtain ⟨rfl, -⟩ := runM_pure_ok' h2
  refine ⟨?_, fun n y H' hr => ?_⟩
  · obtain ⟨n, r, hr⟩ := rbRead_total ha.den
    exact ⟨n, _, by rw [rbMapContains, hr]; rfl⟩
  · obtain ⟨rfl, hI', hk'⟩ := rbMapContains_spec ha.inv ha.den hr
    refine ⟨?_, hI', hk'⟩
    rw [ha.rep.get kk hk, Std.HashMap.Raw.contains_eq_isSome_getElem? ha.rep.wf]

/-! ## Changes -/

theorem MRep.empty {R : Type} [DecidableEq R] (rk : Key → R) (S : Key → Prop)
    (hinj : ∀ a b, S a → S b → rk a = rk b → a = b) : MRep rk S [] (∅ : Std.HashMap.Raw Key Val) :=
  ⟨Std.HashMap.Raw.WF.empty, fun k _ => by simp [hGet, Std.HashMap.Raw.getElem?_empty],
    fun k hk => absurd hk Std.HashMap.Raw.not_mem_empty, hinj, fun r hr => by simp [hGet] at hr⟩

theorem MRep.insert {R : Type} [DecidableEq R] {rk : Key → R} {S : Key → Prop} {h : RH R Val}
    {m : Std.HashMap.Raw Key Val} (hr : MRep rk S h m) {kk : Key} (hk : S kk) (x : Val) :
    MRep rk S (hSet h (rk kk) x) (m.insert kk x) := by
  refine ⟨hr.wf.insert, fun k hk' => ?_, fun k hm => ?_, hr.inj, fun r hs => ?_⟩
  · rw [hGet_hSet, Std.HashMap.Raw.getElem?_insert hr.wf, hr.get k hk']
    by_cases e : k = kk
    · subst e; simp
    · have : rk k ≠ rk kk := fun e' => e (hr.inj _ _ hk' hk e')
      simp [this, Ne.symm e]
  · rcases (Std.HashMap.Raw.mem_insert hr.wf).mp hm with e | e
    · rw [beq_iff_eq] at e; subst e; exact hk
    · exact hr.keys k e
  · rw [hGet_hSet] at hs
    by_cases e : r = rk kk
    · exact ⟨kk, hk, e.symm⟩
    · simp only [e, ↓reduceIte] at hs; exact hr.rkeys r hs

theorem MRep.erase {R : Type} [DecidableEq R] {rk : Key → R} {S : Key → Prop} {h : RH R Val}
    {m : Std.HashMap.Raw Key Val} (hr : MRep rk S h m) {kk : Key} (hk : S kk) :
    MRep rk S (hDel h (rk kk)) (m.erase kk) := by
  refine ⟨hr.wf.erase, fun k hk' => ?_, fun k hm => ?_, hr.inj, fun r hs => ?_⟩
  · rw [hGet_hDel, Std.HashMap.Raw.getElem?_erase hr.wf, hr.get k hk']
    by_cases e : k = kk
    · subst e; simp
    · have : rk k ≠ rk kk := fun e' => e (hr.inj _ _ hk' hk e')
      simp [this, Ne.symm e]
  · exact hr.keys k ((Std.HashMap.Raw.mem_erase hr.wf).mp hm).2
  · rw [hGet_hDel] at hs
    by_cases e : r = rk kk
    · simp [e] at hs
    · simp only [e, ↓reduceIte] at hs; exact hr.rkeys r hs

def RLMapEmpty : Prop :=
  ∀ v, RRan .map_empty [] v → v = .map ∅ ∧
    ∀ (R : Type) [DecidableEq R] (rk : Key → R) (S : Key → Prop) (H : Heap R Val),
      (∀ a b, S a → S b → rk a = rk b → a = b) →
      MDen H (rbMapEmpty : RMap R Val) [] ∧ MRep rk S [] (∅ : Std.HashMap.Raw Key Val)

theorem rlink_map_empty : RLMapEmpty := by
  rintro v ⟨ap, p, s, s', h⟩
  have h1 := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h1; dsimp only at h1
  obtain ⟨rfl, -⟩ := runM_pure_ok' h1
  exact ⟨rfl, fun R _ rk S H hinj => ⟨⟨rfl, List.nodup_nil⟩, MRep.empty rk S hinj⟩⟩

def RLMapInsert : Prop :=
  ∀ (R : Type) [DecidableEq R] (rk : Key → R) (S : Key → Prop) (H : Heap R Val) (mo : RMap R Val)
    (h : RH R Val) (m : Std.HashMap.Raw Key Val) (kv x : Val) (kk : Key) (p : Program) (vnil : Val),
    MapArg rk S H mo h m → kv.toKeyL p.layouts = some kk → S kk →
    ∀ v, (∃ ap s s', runM (evalPrim ap .map_insert [.map m, kv, x]) p s = .ok (v, s')) →
    (∃ n r, rbMapInsert vnil n mo (rk kk) x H = some r) ∧
    ∀ n mo' H', rbMapInsert vnil n mo (rk kk) x H = some (mo', H') →
      ∃ m' g, v = .map m' ∧ MapArg rk S H' mo' g m' ∧ Keeps H H'

def RLMapErase : Prop :=
  ∀ (R : Type) [DecidableEq R] (rk : Key → R) (S : Key → Prop) (H : Heap R Val) (mo : RMap R Val)
    (h : RH R Val) (m : Std.HashMap.Raw Key Val) (kv : Val) (kk : Key) (p : Program) (vnil : Val),
    MapArg rk S H mo h m → kv.toKeyL p.layouts = some kk → S kk →
    ∀ v, (∃ ap s s', runM (evalPrim ap .map_erase [.map m, kv]) p s = .ok (v, s')) →
    (∃ n r, rbMapErase vnil n mo (rk kk) H = some r) ∧
    ∀ n mo' H', rbMapErase vnil n mo (rk kk) H = some (mo', H') →
      ∃ m' g, v = .map m' ∧ MapArg rk S H' mo' g m' ∧ Keeps H H'

theorem rlink_map_insert : RLMapInsert := by
  intro R _ rk S H mo h m kv x kk p vnil ha hkv hk v ⟨ap, s, s', hrun⟩
  have h1 := evalPrim_ok _ _ _ _ _ _ _ hrun
  unfold evalPrimArms at h1; dsimp only [mapOf] at h1; simp only [pure_bind] at h1
  have h2 := map_key_run (f := fun mm kk => (pure (Val.map (mm.insert kk x)) : EvalM Val)) ha hkv hk h1
  obtain ⟨rfl, -⟩ := runM_pure_ok' h2
  refine ⟨rbMapInsert_total vnil ha.inv ha.den (rk kk) x, fun n mo' H' hr => ?_⟩
  obtain ⟨hI', ⟨g, hg, he⟩, hk'⟩ := rbMapInsert_spec vnil ha.inv ha.den hr
  exact ⟨_, g, rfl, ⟨hI', hg, (ha.rep.insert hk x).heq he, ha.closed⟩, hk'⟩

theorem rlink_map_erase : RLMapErase := by
  intro R _ rk S H mo h m kv kk p vnil ha hkv hk v ⟨ap, s, s', hrun⟩
  have h1 := evalPrim_ok _ _ _ _ _ _ _ hrun
  unfold evalPrimArms at h1; dsimp only [mapOf] at h1; simp only [pure_bind] at h1
  have h2 := map_key_run (f := fun mm kk => (pure (Val.map (mm.erase kk)) : EvalM Val)) ha hkv hk h1
  obtain ⟨rfl, -⟩ := runM_pure_ok' h2
  refine ⟨rbMapErase_total vnil ha.inv ha.den (rk kk), fun n mo' H' hr => ?_⟩
  obtain ⟨hI', ⟨g, hg, he⟩, hk'⟩ := rbMapErase_spec vnil ha.inv ha.den hr
  exact ⟨_, g, rfl, ⟨hI', hg, (ha.rep.erase hk).heq he, ha.closed⟩, hk'⟩

/-! ## Union -/

theorem lookup_none_of_pairwise {k : Key} {v : Val} {l : List (Key × Val)}
    (h : ∀ q ∈ l, ((k, v).1 == q.1) = false) : l.lookup k = none := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    obtain ⟨a, b⟩ := q
    have h1 := h (a, b) (List.mem_cons_self ..)
    simp only [beq_eq_false_iff_ne, ne_eq] at h1
    simp only [List.lookup_cons, show (k == a) = false from beq_eq_false_iff_ne.mpr h1]
    exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)

/-- Inserting a list's pairs, under `Closed`: `insertNorm` is `insert`, and a key reads as
its pair in the list (the first; keys distinct), else as before. -/
theorem fold_insertNorm {S : Key → Prop} (hc : Closed S) : ∀ (l : List (Key × Val)),
    l.Pairwise (fun a b => (a.1 == b.1) = false) → (∀ q ∈ l, S q.1) →
    ∀ (acc : Std.HashMap.Raw Key Val), acc.WF → (∀ k, k ∈ acc → S k) →
    let r := l.foldl (fun acc q => insertNorm acc q.1 q.2) acc
    r.WF ∧ (∀ k, k ∈ r → S k) ∧ ∀ k, r[k]? = (l.lookup k).or acc[k]?
  | [], _, _, acc, hw, hS => ⟨hw, hS, fun k => by simp⟩
  | q :: l, hd, hl, acc, hw, hS => by
    obtain ⟨k1, x1⟩ := q
    have hq : S k1 := hl _ (List.mem_cons_self ..)
    have hins : insertNorm acc k1 x1 = acc.insert k1 x1 := by
      unfold insertNorm; rw [mapKeyIn_closed hw hS hc hq]
    have hd' := List.pairwise_cons.mp hd
    simp only [List.foldl_cons, hins]
    obtain ⟨hw', hS', hg⟩ := fold_insertNorm hc l hd'.2 (fun q hq' => hl q (List.mem_cons_of_mem _ hq'))
      (acc.insert k1 x1) hw.insert (fun k hk => by
        rcases (Std.HashMap.Raw.mem_insert hw).mp hk with e | e
        · rw [beq_iff_eq] at e; subst e; exact hq
        · exact hS k e)
    refine ⟨hw', hS', fun k => ?_⟩
    rw [hg k, Std.HashMap.Raw.getElem?_insert hw, List.lookup_cons]
    by_cases e : k = k1
    · subst e
      rw [lookup_none_of_pairwise hd'.1]
      simp
    · simp [beq_eq_false_iff_ne.mpr e, beq_eq_false_iff_ne.mpr (Ne.symm e)]

theorem lookup_iff_mem : ∀ (l : List (Key × Val)), l.Pairwise (fun a b => (a.1 == b.1) = false) →
    ∀ k v, l.lookup k = some v ↔ (k, v) ∈ l
  | [], _, k, v => by simp
  | (a, b) :: l, hd, k, v => by
    have hd' := List.pairwise_cons.mp hd
    rw [List.lookup_cons, List.mem_cons]
    by_cases e : k = a
    · subst e
      simp only [BEq.rfl, Option.some.injEq, Prod.mk.injEq, true_and]
      constructor
      · intro h; exact .inl h.symm
      · rintro (h | h)
        · exact h.symm
        · have := hd'.1 (k, v) h; simp at this
    · simp only [beq_eq_false_iff_ne.mpr e, Prod.mk.injEq, e, false_and, false_or]
      exact lookup_iff_mem l hd'.2 k v

/-- A well-formed map's list of pairs, looked up, is the map. -/
theorem lookup_toList {n : Std.HashMap.Raw Key Val} (hw : n.WF) (k : Key) : n.toList.lookup k = n[k]? := by
  apply Option.ext
  intro v
  rw [lookup_iff_mem _ (Std.HashMap.Raw.distinct_keys_toList hw),
    Std.HashMap.Raw.mem_toList_iff_getElem?_eq_some hw]

theorem union_run {ap : Val → List Val → EvalM Val} {p : Program} {s s' : EvalState}
    {m n : Std.HashMap.Raw Key Val} {v : Val}
    (h : runM (evalPrim ap .map_union [.map m, .map n]) p s = .ok (v, s')) :
    v = .map (n.toList.foldl (fun acc q => insertNorm acc q.1 q.2) m) := by
  have h1 := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h1; dsimp only [mapOf] at h1
  simp only [pure_bind, List.forIn_pure_yield_eq_foldl] at h1
  exact (runM_pure_ok' h1).1

def RLMapUnion : Prop :=
  ∀ (R : Type) [DecidableEq R] (rk : Key → R) (S : Key → Prop) (H : Heap R Val) (ao bo : RMap R Val)
    (ha hb : RH R Val) (m n : Std.HashMap.Raw Key Val) (vnil : Val),
    MapArg rk S H ao ha m → MDen H bo hb → MRep rk S hb n →
    ∀ v, (∃ ap p s s', runM (evalPrim ap .map_union [.map m, .map n]) p s = .ok (v, s')) →
    (∃ k r, rbMapUnion vnil k ao bo H = some r) ∧
    ∀ k mo' H', rbMapUnion vnil k ao bo H = some (mo', H') →
      ∃ m' g, v = .map m' ∧ MapArg rk S H' mo' g m' ∧ Keeps H H'

theorem rlink_map_union : RLMapUnion := by
  intro R _ rk S H ao bo ha hb m n vnil hA hDb hRb v ⟨ap, p, s, s', hrun⟩
  have hv := union_run hrun
  subst hv
  refine ⟨rbMapUnion_total vnil hA.inv hA.den hDb, fun k mo' H' hr => ?_⟩
  obtain ⟨hI', ⟨g, hg, he⟩, hk'⟩ := rbMapUnion_spec vnil hA.inv hA.den hDb hr
  obtain ⟨hw, hS, hget⟩ := fold_insertNorm hA.closed n.toList (Std.HashMap.Raw.distinct_keys_toList hRb.wf)
    (fun q hq => hRb.keys q.1 (raw_mem_of_toList hRb.wf hq)) m hA.rep.wf hA.rep.keys
  refine ⟨_, g, rfl, ⟨hI', hg, ⟨hw, fun k hk => ?_, hS, hA.rep.inj, fun r hs => ?_⟩, hA.closed⟩, hk'⟩
  · rw [he, hget k, lookup_toList hRb.wf, hRb.get k hk, hA.rep.get k hk]
  · rw [he] at hs
    cases hbr : hGet hb r with
    | some y => exact hRb.rkeys r (by rw [hbr]; rfl)
    | none => rw [hbr] at hs; exact hA.rep.rkeys r hs

end Correctness.EndToEnd

/-- info: 'Correctness.EndToEnd.rlink_map_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Correctness.EndToEnd.rlink_map_union

/-- info: 'Correctness.EndToEnd.rlink_map_insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Correctness.EndToEnd.rlink_map_insert

/-- info: 'Correctness.EndToEnd.rlink_map_get_d' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Correctness.EndToEnd.rlink_map_get_d
