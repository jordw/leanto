import Correctness.Eval.MapsOk
import Correctness.Eval.Monad
import Correctness.Eval.Combinators

/-!
# `MapsOk` of what an action returns (`Post`)

`Post m`: whatever `m` returns, from any program and state, is `Okay`. `Okay`
is `MapsOk` on a value, and on a type that holds values, `MapsOk` of every
value in it; a type with no value inside (a number, a key, a string, ...) is
`Okay` by default. The lemmas here take `Post` through the evaluator's monad
(`pure`, bind, faults) and its helpers (`listOf`, `mapOf`, `mapM`, `foldlM`, ...),
for Correctness/Eval/MapsOkArms*.lean.
-/

namespace Correctness.Eval.MapsOk

open Leanto.IR Leanto.IR.Eval Correctness.Eval

/-- What it means for a result of type `α` to hold only well-formed maps. -/
class Okay (α : Type) where
  ok : α → Prop

/-- A type with no value inside: nothing to check. -/
instance (priority := low) okayTrivial {α : Type} : Okay α := ⟨fun _ => True⟩
instance : Okay Val := ⟨MapsOk⟩
instance {α : Type} [Okay α] : Okay (List α) := ⟨fun l => ∀ x ∈ l, Okay.ok x⟩
instance {α : Type} [Okay α] : Okay (Array α) := ⟨fun a => ∀ x ∈ a.toList, Okay.ok x⟩
instance {α : Type} [Okay α] : Okay (Option α) := ⟨fun o => ∀ x, o = some x → Okay.ok x⟩
instance {α β : Type} [Okay α] [Okay β] : Okay (α × β) := ⟨fun p => Okay.ok p.1 ∧ Okay.ok p.2⟩
instance {α : Type} [Okay α] : Okay (ForInStep α) := ⟨fun s => Okay.ok s.value⟩
instance : Okay (Std.HashMap.Raw Key Val) := ⟨fun m => MapsOk (.map m)⟩
instance : Okay (Std.TreeMap.Raw Key Val Key.cmp) := ⟨fun m => MapsOk (.tmap m)⟩
instance : Okay Flow := ⟨fun
  | .next env | .cont env => ∀ p ∈ env, MapsOk p.2
  | .ret v => MapsOk v⟩

@[simp] theorem ok_val (v : Val) : Okay.ok v ↔ MapsOk v := Iff.rfl
@[simp] theorem ok_list {α : Type} [Okay α] (l : List α) : Okay.ok l ↔ ∀ x ∈ l, Okay.ok x := Iff.rfl
@[simp] theorem ok_array {α : Type} [Okay α] (a : Array α) : Okay.ok a ↔ ∀ x ∈ a.toList, Okay.ok x :=
  Iff.rfl
@[simp] theorem ok_option {α : Type} [Okay α] (o : Option α) :
    Okay.ok o ↔ ∀ x, o = some x → Okay.ok x := Iff.rfl
@[simp] theorem ok_prod {α β : Type} [Okay α] [Okay β] (p : α × β) :
    Okay.ok p ↔ Okay.ok p.1 ∧ Okay.ok p.2 := Iff.rfl
@[simp] theorem ok_forInStep {α : Type} [Okay α] (s : ForInStep α) : Okay.ok s ↔ Okay.ok s.value :=
  Iff.rfl
@[simp] theorem ok_hashMap (m : Std.HashMap.Raw Key Val) : Okay.ok m ↔ MapsOk (.map m) := Iff.rfl
@[simp] theorem ok_treeMap (m : Std.TreeMap.Raw Key Val Key.cmp) : Okay.ok m ↔ MapsOk (.tmap m) :=
  Iff.rfl
@[simp] theorem ok_flow_next (env : Env) : Okay.ok (Flow.next env) ↔ ∀ p ∈ env, MapsOk p.2 := Iff.rfl
@[simp] theorem ok_flow_cont (env : Env) : Okay.ok (Flow.cont env) ↔ ∀ p ∈ env, MapsOk p.2 := Iff.rfl
@[simp] theorem ok_flow_ret (v : Val) : Okay.ok (Flow.ret v) ↔ MapsOk v := Iff.rfl

/-- `Okay` at a type with no value inside. -/
@[simp] theorem ok_trivial {α : Type} (a : α) : @Okay.ok α okayTrivial a := trivial

/-- Whatever `m` returns is `Okay`. -/
def Post {α : Type} [Okay α] (m : EvalM α) : Prop :=
  ∀ p s a s', runM m p s = .ok (a, s') → Okay.ok a

theorem post_pure {α : Type} [Okay α] {a : α} (h : Okay.ok a) : Post (pure a : EvalM α) := by
  intro p s a' s' hr
  cases hr
  exact h

theorem post_bind {α β : Type} [Okay α] [Okay β] {m : EvalM α} {f : α → EvalM β}
    (hm : Post m) (hf : ∀ a, Okay.ok a → Post (f a)) : Post (m >>= f) := by
  intro p s b s2 hr
  unfold runM at hr
  rw [bind_run_eq] at hr
  cases h1 : (m.run p).run s with
  | error e => rw [h1] at hr; cases hr
  | ok r =>
    rw [h1] at hr
    exact hf r.1 (hm p s r.1 r.2 h1) p r.2 b s2 hr

/-- A bind whose continuation is `Post` whatever the first action returned. -/
theorem post_bind_any {α β : Type} [Okay β] {m : EvalM α} {f : α → EvalM β}
    (hf : ∀ a, Post (f a)) : Post (m >>= f) := by
  intro p s b s2 hr
  unfold runM at hr
  rw [bind_run_eq] at hr
  cases h1 : (m.run p).run s with
  | error e => rw [h1] at hr; cases hr
  | ok r => rw [h1] at hr; exact hf r.1 p r.2 b s2 hr

theorem post_tryCatch {α : Type} [Okay α] {x : EvalM α} {h : Fault → EvalM α}
    (hx : Post x) (hh : ∀ e, Post (h e)) : Post (tryCatch x h) := by
  intro p s a s' hr
  cases hc : runM x p s with
  | ok r => rw [runM_try_ok _ _ p s r hc] at hr; cases hr; exact hx p s _ _ hc
  | error e => rw [runM_try_error _ _ p s e hc] at hr; exact hh e p s a s' hr

theorem post_throw {α : Type} [Okay α] (e : Fault) : Post (throw e : EvalM α) := by
  intro p s a s' hr
  cases hr

theorem post_of_all {α : Type} [Okay α] {m : EvalM α} (h : ∀ a : α, Okay.ok a) : Post m :=
  fun _ _ a _ _ => h a

/-- An action whose result has no value inside. -/
theorem post_trivial {α : Type} {m : EvalM α} : @Post α okayTrivial m :=
  fun _ _ _ _ _ => trivial

theorem post_failWith {α : Type} [Okay α] (msg : String) : Post (failWith msg : EvalM α) := by
  intro p s a s' hr
  cases hr

theorem post_refuse {α : Type} [Okay α] (what why : String) : Post (refuse what why : EvalM α) := by
  intro p s a s' hr
  cases hr

theorem post_ite {α : Type} [Okay α] {c : Prop} [Decidable c] {t e : EvalM α}
    (ht : c → Post t) (he : ¬c → Post e) : Post (if c then t else e) := by
  split
  · exact ht ‹_›
  · exact he ‹_›

/-! ## The helpers that read a value -/

theorem post_listOf {v : Val} (h : MapsOk v) : Post (listOf v) := by
  unfold listOf; split
  · exact post_pure (by simpa using h)
  · exact post_pure (by simpa using h)
  · exact post_failWith _

theorem post_arrayOf {v : Val} (h : MapsOk v) : Post (arrayOf v) := by
  unfold arrayOf; split
  · exact post_pure (by simpa using h)
  · exact post_pure (by simpa using h)
  · exact post_failWith _

theorem post_seqOf {v : Val} (h : MapsOk v) : Post (seqOf v) := by
  unfold seqOf; split
  · exact post_pure (by simpa using h)
  · exact post_pure (by simpa using h)
  · exact post_failWith _

theorem post_optOf {v : Val} (h : MapsOk v) : Post (optOf v) := by
  unfold optOf; split
  · exact post_pure (by simpa using h)
  · exact post_failWith _

theorem post_mapOf {v : Val} (h : MapsOk v) : Post (mapOf v) := by
  unfold mapOf; split
  · exact post_pure (by simpa using h)
  · exact post_failWith _

theorem post_tmapOf {v : Val} (h : MapsOk v) : Post (tmapOf v) := by
  unfold tmapOf; split
  · exact post_pure (by simpa using h)
  · exact post_failWith _

@[simp] theorem seqVal_iff {arr : Bool} {xs : List Val} : MapsOk (seqVal arr xs) ↔ ∀ x ∈ xs, MapsOk x := by
  unfold seqVal; split <;> simp

/-! ## Membership facts for `grind` (one direction each) -/

theorem mem_zip_left {α β : Type} {a : α} {b : β} {xs : List α} {ys : List β}
    (h : (a, b) ∈ xs.zip ys) : a ∈ xs := (List.of_mem_zip h).1

theorem mem_zip_right {α β : Type} {a : α} {b : β} {xs : List α} {ys : List β}
    (h : (a, b) ∈ xs.zip ys) : b ∈ ys := (List.of_mem_zip h).2

theorem mem_of_mem_filter {α : Type} {p : α → Bool} {a : α} {xs : List α}
    (h : a ∈ xs.filter p) : a ∈ xs := (List.mem_filter.mp h).1

theorem mapsOk_getD {o : Option Val} {d : Val} (h1 : ∀ y, o = some y → MapsOk y) (h2 : MapsOk d) :
    MapsOk (o.getD d) := by
  cases o <;> simp_all

theorem mem_of_lookup {α : Type} [BEq α] {k : α} {v : Val} :
    ∀ {fs : List (α × Val)}, fs.lookup k = some v → ∃ k', (k', v) ∈ fs
  | [], h => by simp [List.lookup] at h
  | (k', w) :: rest, h => by
    simp only [List.lookup] at h
    split at h
    · cases h; exact ⟨k', by simp⟩
    · obtain ⟨k'', hk⟩ := mem_of_lookup h; exact ⟨k'', by simp [hk]⟩

theorem mem_of_mem_eraseIdx! {α : Type} [Inhabited α] {a : α} {xs : Array α} {i : Nat}
    (h : a ∈ (xs.eraseIdx! i).toList) : a ∈ xs.toList := by
  unfold Array.eraseIdx! at h
  split at h
  · simp only [Array.toList_eraseIdx] at h; exact List.mem_of_mem_eraseIdx h
  · simp only [panicWithPosWithDecl, panic, panicCore] at h
    have e : (default : Array α) = #[] := rfl
    rw [e] at h
    simp at h

/-! ## Loops over lists -/

theorem post_mapM {α β : Type} [Okay α] [Okay β] {f : α → EvalM β}
    (hf : ∀ a, Okay.ok a → Post (f a)) : ∀ (xs : List α), Okay.ok xs → Post (xs.mapM f)
  | [], _ => by simp only [List.mapM_nil]; exact post_pure (by simp)
  | x :: xs, h => by
    simp only [ok_list, List.mem_cons, forall_eq_or_imp] at h
    simp only [List.mapM_cons]
    refine post_bind (hf x h.1) (fun b hb => post_bind (post_mapM hf xs h.2) (fun bs hbs => ?_))
    exact post_pure (by simp_all)

theorem post_foldlM {α β : Type} [Okay α] [Okay β] {f : β → α → EvalM β}
    (hf : ∀ b a, Okay.ok b → Okay.ok a → Post (f b a)) :
    ∀ (xs : List α) (init : β), Okay.ok xs → Okay.ok init → Post (xs.foldlM f init)
  | [], init, _, hi => by simp only [List.foldlM_nil]; exact post_pure hi
  | x :: xs, init, h, hi => by
    simp only [ok_list, List.mem_cons, forall_eq_or_imp] at h
    simp only [List.foldlM_cons]
    exact post_bind (hf init x hi h.1) (fun b hb => post_foldlM hf xs b (by simpa using h.2) hb)

theorem post_foldrM {α β : Type} [Okay α] [Okay β] {f : α → β → EvalM β}
    (hf : ∀ a b, Okay.ok a → Okay.ok b → Post (f a b)) :
    ∀ (xs : List α) (init : β), Okay.ok xs → Okay.ok init → Post (xs.foldrM f init)
  | [], init, _, hi => by simp only [List.foldrM_nil]; exact post_pure hi
  | x :: xs, init, h, hi => by
    simp only [ok_list, List.mem_cons, forall_eq_or_imp] at h
    rw [List.foldrM_cons]
    exact post_bind (post_foldrM hf xs init (by simpa using h.2) hi) (fun b hb => hf x b h.1 hb)

theorem post_forIn_list {α β : Type} [Okay α] [Okay β] {f : α → β → EvalM (ForInStep β)}
    (hf : ∀ a b, Okay.ok a → Okay.ok b → Post (f a b)) :
    ∀ (xs : List α) (init : β), Okay.ok xs → Okay.ok init → Post (forIn xs init f)
  | [], init, _, hi => by simp only [List.forIn_nil]; exact post_pure hi
  | x :: xs, init, h, hi => by
    simp only [ok_list, List.mem_cons, forall_eq_or_imp] at h
    simp only [List.forIn_cons]
    refine post_bind (hf x init h.1 hi) (fun st hst => ?_)
    cases st with
    | done b => exact post_pure hst
    | yield b => exact post_forIn_list hf xs b (by simpa using h.2) hst

/-! ## The helpers that call a closure -/

section closures

variable {G : Val → List Val → EvalM Val}
  (hG : ∀ f xs, MapsOk f → (∀ x ∈ xs, MapsOk x) → Post (G f xs))

include hG in
/-- The index loop of `list_map_idx`. -/
theorem post_mapIdxGo {f : Val} (hf : MapsOk f) :
    ∀ (i : Nat) (xs : List Val), (∀ x ∈ xs, MapsOk x) → Post (evalPrimArms.go G f i xs)
  | _, [], _ => by simp only [evalPrimArms.go]; exact post_pure (by simp)
  | i, x :: rest, h => by
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [evalPrimArms.go]
    refine post_bind (hG f [.nat i, x] hf (by simp_all)) (fun v hv => ?_)
    refine post_bind (post_mapIdxGo hf (i + 1) rest h.2) (fun vs hvs => ?_)
    exact post_pure (by simp_all)

/-- `mergeM` returns the elements it is given (the closure only decides the order). -/
theorem post_mergeM (le : Val) :
    ∀ (N : Nat) (xs ys : List Val), xs.length + ys.length ≤ N →
      (∀ x ∈ xs, MapsOk x) → (∀ y ∈ ys, MapsOk y) → Post (mergeM G le xs ys)
  | 0, xs, ys, h, hx, hy => by
    have e1 : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    have e2 : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst e1; subst e2
    rw [mergeM]; exact post_pure (by simp)
  | N + 1, [], ys, _, _, hy => by rw [mergeM]; exact post_pure (by simpa using hy)
  | N + 1, x :: xs, [], _, hx, _ => by
    rw [mergeM]
    · exact post_pure (by simpa using hx)
    · intro hh; cases hh
  | N + 1, x :: xs, y :: ys, h, hx, hy => by
    simp only [List.length_cons] at h
    simp only [List.mem_cons, forall_eq_or_imp] at hx hy
    rw [mergeM]
    refine post_bind_any (fun v => post_bind_any (fun b => ?_))
    split
    · refine post_bind (post_mergeM le N xs (y :: ys) (by simp; omega) hx.2 (by simp_all))
        (fun r hr => post_pure (by simp_all))
    · refine post_bind (post_mergeM le N (x :: xs) ys (by simp; omega) (by simp_all) hy.2)
        (fun r hr => post_pure (by simp_all))

theorem post_mergeSortM (le : Val) :
    ∀ (N : Nat) (xs : List Val), xs.length ≤ N → (∀ x ∈ xs, MapsOk x) → Post (mergeSortM G le xs)
  | 0, xs, h, hx => by
    have e : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst e
    rw [mergeSortM]; exact post_pure (by simp)
  | N + 1, xs, h, hx => by
    rw [mergeSortM]
    split
    · exact post_pure (by simpa using hx)
    · refine post_bind (post_mergeSortM le N _ (by simp only [List.length_take]; omega)
        (fun x hm => hx x (List.mem_of_mem_take hm))) (fun l hl => ?_)
      refine post_bind (post_mergeSortM le N _ (by simp only [List.length_drop]; omega)
        (fun x hm => hx x (List.mem_of_mem_drop hm))) (fun r hr => ?_)
      exact post_mergeM le _ l r (Nat.le_refl _) (by simpa using hl) (by simpa using hr)

theorem post_mergeSortM' (le : Val) (xs : List Val) (hx : Okay.ok xs) : Post (mergeSortM G le xs) :=
  post_mergeSortM le xs.length xs (Nat.le_refl _) (by simpa using hx)

end closures

/-! ## More membership facts -/

theorem mem_of_mem_toList {α : Type} {a : α} {xs : Array α} (h : a ∈ xs.toList) : a ∈ xs :=
  Array.mem_toList_iff.mp h

theorem mem_of_mem_eraseIdx!' {α : Type} [Inhabited α] {a : α} {xs : Array α} {i : Nat}
    (h : a ∈ xs.eraseIdx! i) : a ∈ xs :=
  mem_of_mem_toList (mem_of_mem_eraseIdx! (Array.mem_toList_iff.mpr h))

theorem mapsOk_of_lookup {fs : List (String × Val)} {k : String} {v : Val}
    (h : ∀ p ∈ fs, MapsOk p.2) (hl : fs.lookup k = some v) : MapsOk v := by
  obtain ⟨k', hm⟩ := mem_of_lookup hl
  exact h _ hm

end Correctness.Eval.MapsOk
