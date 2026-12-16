import Correctness.Target.TS.ListMatch
import Correctness.Target.TS.Mono

/-!
# Link 3, TypeScript: runtime functions with an arrow written in place

`rt.listMap((x) => body, xs)` and `rt.listFoldl((a, x) => body, init, xs)` (a `hof` node of
`Leanto/Backend/TSAst.lean`) stand for the IR's `list_map` and `list_foldl` applied to a lambda
whose body is one `return`. The tree evaluator (`Sem.lean`) runs the transcribed runtime
function (`listMapT`, `listFoldlT`) with the body evaluated in the environment of the call, the
parameters bound first, as an arrow's body is (ECMA-262: the arrow's scope is the one it is
written in, and an expression body assigns nothing, so every call sees the same bindings).

The IR's closure binds its parameters *after* the captured environment (`applyValD`:
`env ++ bound`, the first binding of a name wins). The two agree when no binding of the
environment has a parameter's name: the checker gives a lambda's parameters the kind
`unbound` outside its body, and no binding is of that kind (`RepB`), so
`REnvK.lookup_unbound` gives it. What this file proves:

* `congrAt`: the tree evaluator reads its environment only by name (`evalE` on two
  environments with the same lookups is the same), so the body run with the parameters
  after the environment is the body run with them first;
* `REnvK.retarget`, `REnvK.append`: the relation of environments under the body's kinds;
* `apply_ret_inv`: an IR application of a closure whose body is one `return` runs the
  returned expression in the captured environment followed by the parameters;
* `mapCells_chain`, `foldCells_chain`: the runtime loops over a chain are `mapM`, `foldlM`;
* `post_elems`: the IR's loops that read each application's result (`decideAll`'s `boolOf`,
  `list_filter_map`'s `optOf`); `allCells_bools`, `anyCells_bools`, `findCells_bools`,
  `filterL_bools`, `filterMapL_opts`: the runtime's loops over the same results.
-/

namespace Correctness.Target.TS.K

open Leanto.IR Leanto.IR.Eval Correctness.Eval
open Leanto.Backend.TS.Ast Leanto.Backend.TS.Lower Leanto.Backend.TS.Check
open Correctness.Target.TS
open Lean (Name)

variable {ty : Types} {Γ : String → Kind} {tp : TProg} {p : Program}

/-! ## The tree evaluator reads its environment by name -/

/-- Two environments with the same bindings by name. -/
def LkEq (e1 e2 : Env) : Prop := ∀ n, e1.lookup n = e2.lookup n

theorem LkEq.cons {e1 e2 : Env} (h : LkEq e1 e2) (q : String × TVal) : LkEq (q :: e1) (q :: e2) := by
  intro n
  obtain ⟨m, v⟩ := q
  by_cases hm : m = n
  · subst hm; simp [List.lookup]
  · rw [lookup_cons_ne hm, lookup_cons_ne hm]; exact h n

/-- The bundled statement at depth `n`. -/
def CongrAt (tp : TProg) (n : Nat) : Prop :=
  (∀ e1 e2 t, LkEq e1 e2 → evalE tp n e1 t = evalE tp n e2 t) ∧
  (∀ e1 e2 ts, LkEq e1 e2 → evalEs tp n e1 ts = evalEs tp n e2 ts) ∧
  (∀ e1 e2 ps, LkEq e1 e2 → evalProps tp n e1 ps = evalProps tp n e2 ps)

theorem congrAt (tp : TProg) : ∀ n, CongrAt tp n
  | 0 => ⟨fun _ _ _ _ => by simp [evalE], fun _ _ _ _ => by simp [evalEs],
      fun _ _ _ _ => by simp [evalProps]⟩
  | n + 1 => by
    obtain ⟨hE, hEs, hP⟩ := congrAt tp n
    refine ⟨?_, ?_, ?_⟩
    · intro e1 e2 t h
      have r1 : ∀ t, evalE tp n e1 t = evalE tp n e2 t := fun t => hE e1 e2 t h
      have r2 : ∀ ts, evalEs tp n e1 ts = evalEs tp n e2 ts := fun ts => hEs e1 e2 ts h
      have r3 : ∀ ps, evalProps tp n e1 ps = evalProps tp n e2 ps := fun ps => hP e1 e2 ps h
      have r4 : ∀ q t, evalE tp n (q :: e1) t = evalE tp n (q :: e2) t :=
        fun q t => hE _ _ t (h.cons q)
      have r5 : ∀ q q' t, evalE tp n (q :: q' :: e1) t = evalE tp n (q :: q' :: e2) t :=
        fun q q' t => hE _ _ t ((h.cons q').cons q)
      cases t with
      | id x => simp only [evalE]; exact h x
      | bin op a b => cases op <;> simp only [evalE, r1]
      | hof f ps us rt body args =>
        rw [evalE.eq_def, evalE.eq_def]
        simp only
        split <;> rename_i heq <;> first
          | (cases heq; done)
          | (cases heq; first | rfl | simp only [r1, r4, r5])
          | rfl
      | _ => simp only [evalE, r1, r2, r3, r4, r5]
    · intro e1 e2 ts h
      cases ts <;> simp only [evalEs, hE _ _ _ h, hEs _ _ _ h]
    · intro e1 e2 ps h
      cases ps with
      | nil => rfl
      | cons q ps => obtain ⟨a, b⟩ := q; simp only [evalProps, hE _ _ _ h, hP _ _ _ h]

theorem evalE_congr {e1 e2 : Env} (h : LkEq e1 e2) (n : Nat) (t : TExpr) :
    evalE tp n e1 t = evalE tp n e2 t := (congrAt tp n).1 e1 e2 t h

theorem lookup_append (e l : Env) (n : String) : (e ++ l).lookup n = (e.lookup n).or (l.lookup n) := by
  induction e with
  | nil => rfl
  | cons q e ih =>
    obtain ⟨m, w⟩ := q
    by_cases hm : m = n
    · subst hm; simp [List.lookup]
    · rw [List.cons_append, lookup_cons_ne hm, lookup_cons_ne hm, ih]

/-- A name no binding has, bound last, is the same as bound first. -/
theorem LkEq.snoc {e : Env} {x : String} (hx : e.lookup x = none) (v : TVal) :
    LkEq ((x, v) :: e) (e ++ [(x, v)]) := by
  intro n
  rw [lookup_append]
  by_cases hn : x = n
  · subst hn; simp [List.lookup, hx]
  · rw [lookup_cons_ne hn, lookup_cons_ne hn]; simp [List.lookup]

/-- Two names no binding has, bound last, are the same as bound first (the second innermost). -/
theorem LkEq.snoc2 {e : Env} {a x : String} (ha : e.lookup a = none) (hx : e.lookup x = none)
    (hax : a ≠ x) (va vx : TVal) :
    LkEq ((x, vx) :: (a, va) :: e) (e ++ [(a, va), (x, vx)]) := by
  intro n
  rw [lookup_append]
  by_cases hn : x = n
  · subst hn; rw [lookup_cons_ne hax]; simp [List.lookup, hx]
  · rw [lookup_cons_ne hn]
    by_cases hna : a = n
    · subst hna; simp [List.lookup, ha]
    · rw [lookup_cons_ne hna, lookup_cons_ne hna, lookup_cons_ne hn]; simp [List.lookup]

/-! ## The relation of environments in a lambda's body -/

theorem REnvK.lookup_unbound {e : Eval.Env} {te : Env} (h : REnvK ty Γ e te) {x : String}
    (hx : Γ x = .unbound) : e.lookup x = none ∧ te.lookup x = none := by
  induction h with
  | nil => simp [List.lookup]
  | @cons n v t e te hv _ ih =>
    by_cases hn : n = x
    · subst hn; rw [hx] at hv; exact (RepB.not_unbound hv).elim
    · rw [lookup_cons_ne hn, lookup_cons_ne hn]; exact ih

/-- Kinds that differ only at names of kind `unbound` relate the same environments. -/
theorem REnvK.retarget {e : Eval.Env} {te : Env} (h : REnvK ty Γ e te) {Γ' : String → Kind}
    (hΓ : ∀ n, Γ' n ≠ Γ n → Γ n = .unbound) : REnvK ty Γ' e te := by
  induction h with
  | nil => exact REnvK.nil
  | @cons n v t e te hv _ ih =>
    by_cases hn : Γ' n = Γ n
    · exact REnvK.cons (hn ▸ hv) ih
    · rw [hΓ n hn] at hv; exact (RepB.not_unbound hv).elim

theorem REnvK.append {Γ : String → Kind} {e1 e2 : Eval.Env} {te1 te2 : Env} (h1 : REnvK ty Γ e1 te1)
    (h2 : REnvK ty Γ e2 te2) : REnvK ty Γ (e1 ++ e2) (te1 ++ te2) := by
  induction h1 with
  | nil => simpa using h2
  | cons hv _ ih => exact REnvK.cons hv ih

/-! ## The IR's application of a closure whose body is one `return` -/

theorem apply_ret_inv {d : Nat} {ps : List (String × Ty)} {ret : Ty} {b : Expr} {env : Eval.Env}
    {args : List Val} {s s' : EvalState} {w : Val}
    (h : runM (applyValD d (.fn ps ret [.return_ b] env) args) p s = .ok (w, s')) :
    ∃ d' s1 s2 w0, d' < d ∧
      runM (evalExprD d' (env ++ (ps.zip args).map fun ((n, t), v) => (n, coerce t v)) b) p s1
        = .ok (w0, s2) ∧ w = coerce ret w0 := by
  cases d with
  | zero => simp only [applyValD, depthExhausted] at h; exact (runM_failWith_ne h).elim
  | succ d1 =>
  simp only [applyValD] at h
  obtain ⟨_, s1, -, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  split at h2
  · obtain ⟨_, _, h3, -⟩ := runM_bind_inv _ _ _ _ _ _ h2
    exact (runM_failWith_ne h3).elim
  · cases d1 with
    | zero => simp only [pure_bind, runBodyD, depthExhausted] at h2; exact (runM_failWith_ne h2).elim
    | succ d2 =>
    simp only [pure_bind, runBodyD] at h2
    obtain ⟨fl, s3, h4, h5⟩ := runM_bind_inv _ _ _ _ _ _ h2
    cases d2 with
    | zero => simp only [execBlockD, depthExhausted] at h4; exact (runM_failWith_ne h4).elim
    | succ d3 =>
    simp only [execBlockD] at h4
    obtain ⟨fl1, s4, h6, h7⟩ := runM_bind_inv _ _ _ _ _ _ h4
    cases d3 with
    | zero => simp only [execStmtD, depthExhausted] at h6; exact (runM_failWith_ne h6).elim
    | succ d4 =>
    simp only [execStmtD] at h6
    obtain ⟨w0, s5, h8, h9⟩ := runM_bind_inv _ _ _ _ _ _ h6
    obtain ⟨rfl, rfl⟩ := runM_pure_ok' h9
    obtain ⟨rfl, rfl⟩ := runM_pure_ok' h7
    obtain ⟨rfl, -⟩ := runM_pure_ok' h5
    exact ⟨d4, s1, _, w0, by omega, h8, rfl⟩

/-! ## The runtime's loops over a chain -/

theorem listMapT_chain (f : TVal → Option TVal) (ts : List TVal) :
    listMapT f (chainOf ts) = (mapCells f (chainOf ts)).map chainOf := by
  cases ts <;> rfl

theorem listFoldlT_chain (f : TVal → TVal → Option TVal) (i : TVal) (ts : List TVal) :
    listFoldlT f i (chainOf ts) = foldCells f i (chainOf ts) := by
  cases ts <;> rfl

theorem mapCells_chain (f : TVal → Option TVal) :
    ∀ ts : List TVal, mapCells f (chainOf ts) = ts.mapM f
  | [] => by simp [chainOf, mapCells]
  | h :: ts => by
    simp only [chainOf, mapCells, List.mapM_cons]
    rw [mapCells_chain f ts]
    rfl

theorem foldCells_chain (f : TVal → TVal → Option TVal) :
    ∀ (ts : List TVal) (acc : TVal), foldCells f acc (chainOf ts) = ts.foldlM f acc
  | [] => by intro acc; simp [chainOf, foldCells]
  | h :: ts => by
    intro acc
    simp only [chainOf, foldCells, List.foldlM_cons]
    cases f acc h with
    | none => rfl
    | some a => exact foldCells_chain f ts a

/-! ## The IR's loops, element by element -/

theorem hof_mapM_cons {F : Expr → EvalM Val} {e : Expr} {es : List Expr} {s s' : EvalState}
    {vs : List Val} (h : runM ((e :: es).mapM F) p s = .ok (vs, s')) :
    ∃ v s1 vs', runM (F e) p s = .ok (v, s1) ∧ runM (es.mapM F) p s1 = .ok (vs', s') ∧ vs = v :: vs' := by
  rw [List.mapM_cons] at h
  obtain ⟨v, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  obtain ⟨vs', s2, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
  obtain ⟨rfl, rfl⟩ := runM_pure_ok' h4
  exact ⟨v, s1, vs', h1, h3, rfl⟩

theorem hof_mapM_nil {F : Expr → EvalM Val} {s s' : EvalState} {vs : List Val}
    (h : runM ([].mapM F) p s = .ok (vs, s')) : vs = [] := by
  obtain ⟨rfl, -⟩ := runM_pure_ok' h
  rfl

/-- The lambda argument of a primitive evaluates to its closure. -/
theorem hof_lam_run {d : Nat} {env : Eval.Env} {ps : List (String × Ty)} {ret : Ty} {body : List Stmt}
    {s s' : EvalState} {v : Val} (h : runM (evalExprD d env (.lambda ps ret body)) p s = .ok (v, s')) :
    v = .fn ps ret body env ∧ s' = s := by
  cases d with
  | zero => simp only [evalExprD, depthExhausted] at h; exact (runM_failWith_ne h).elim
  | succ d => simp only [evalExprD] at h; exact runM_pure_ok' h

/-- `list_map`'s loop: each application represented by the host function `F` at some depth
(monotone in it) gives the loop's results represented by `mapM (F m)` from some depth on. -/
theorem map_elems {d : Nat} {fn : Val} {F : Nat → TVal → Option TVal}
    (mono : ∀ n m th tw, n ≤ m → F n th = some tw → F m th = some tw)
    (step : ∀ y th s1 s2 w, Rep ty y th → runM (applyValD d fn [y]) p s1 = .ok (w, s2) →
      ∃ n tw, F n th = some tw ∧ Rep ty w tw) :
    ∀ {ys : List Val} {tys : List TVal}, RepL ty ys tys → ∀ {s s' : EvalState} {ws : List Val},
      runM (ys.mapM fun y => applyValD d fn [y]) p s = .ok (ws, s') →
      ∃ N tws, (∀ m, N ≤ m → tys.mapM (F m) = some tws) ∧ RepL ty ws tws
  | _, _, .nil, s, s', ws, h => by
    obtain ⟨rfl, -⟩ := runM_pure_ok' h
    exact ⟨0, [], fun _ _ => rfl, RepL.nil⟩
  | _, _, .cons (v := y) (t := th) hy hrest, s, s', ws, h => by
    rw [List.mapM_cons] at h
    obtain ⟨w, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
    obtain ⟨ws', s2, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
    obtain ⟨rfl, -⟩ := runM_pure_ok' h4
    obtain ⟨n, tw, hn, hw⟩ := step y th s s1 w hy h1
    obtain ⟨N, tws, hN, hws⟩ := map_elems mono step hrest h3
    refine ⟨max n N, tw :: tws, fun m hm => ?_, RepL.cons hw hws⟩
    rw [List.mapM_cons, mono n m th tw (by omega) hn, hN m (by omega)]
    rfl

/-- `list_foldl`'s loop: each step represented by `F` at some depth, with the accumulator of
kind `ka` throughout. -/
theorem fold_elems {d : Nat} {fn : Val} {ka : Kind} {F : Nat → TVal → TVal → Option TVal}
    (mono : ∀ n m a th tw, n ≤ m → F n a th = some tw → F m a th = some tw)
    (step : ∀ acc tacc y th s1 s2 w, RepK ty ka acc tacc → Rep ty y th →
      runM (applyValD d fn [acc, y]) p s1 = .ok (w, s2) →
      ∃ n tw, F n tacc th = some tw ∧ RepK ty ka w tw) :
    ∀ {ys : List Val} {tys : List TVal}, RepL ty ys tys → ∀ {acc : Val} {tacc : TVal}
      {s s' : EvalState} {v : Val}, RepK ty ka acc tacc →
      runM (ys.foldlM (fun acc y => applyValD d fn [acc, y]) acc) p s = .ok (v, s') →
      ∃ N tv, (∀ m, N ≤ m → tys.foldlM (F m) tacc = some tv) ∧ RepK ty ka v tv
  | _, _, .nil, acc, tacc, s, s', v, hacc, h => by
    obtain ⟨rfl, -⟩ := runM_pure_ok' h
    exact ⟨0, tacc, fun _ _ => rfl, hacc⟩
  | _, _, .cons (v := y) (t := th) hy hrest, acc, tacc, s, s', v, hacc, h => by
    rw [List.foldlM_cons] at h
    obtain ⟨w, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
    obtain ⟨n, tw, hn, hw⟩ := step acc tacc y th s s1 w hacc hy h1
    obtain ⟨N, tv, hN, hv⟩ := fold_elems mono step hrest hw h2
    refine ⟨max n N, tv, fun m hm => ?_, hv⟩
    rw [List.foldlM_cons, mono n m tacc th tw (by omega) hn]
    exact hN m (by omega)

/-! ## `listAll`, `listAny`, `listFind`, `listFilter`, `listFilterMap` -/

/-- `R` relates the lists element by element. -/
inductive Pw {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Pw R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} : R a b → Pw R as bs → Pw R (a :: as) (b :: bs)

/-- A loop of the IR applying a closure to each element and then reading its result (`post`:
`boolOf`, `optOf`): each application represented by `F` at some depth, each read result
related to the host value by `R`. -/
theorem post_elems {β : Type} {d : Nat} {fn : Val} {F : Nat → TVal → Option TVal}
    {post : Val → EvalM β} {R : β → TVal → Prop}
    (mono : ∀ n m th tw, n ≤ m → F n th = some tw → F m th = some tw)
    (step : ∀ y th s1 s2 w, Rep ty y th → runM (applyValD d fn [y]) p s1 = .ok (w, s2) →
      ∃ n tw, F n th = some tw ∧ Rep ty w tw)
    (hpost : ∀ w tw s1 s2 b, Rep ty w tw → runM (post w) p s1 = .ok (b, s2) → R b tw) :
    ∀ {ys : List Val} {tys : List TVal}, RepL ty ys tys → ∀ {s s' : EvalState} {bs : List β},
      runM (ys.mapM fun y => do post (← applyValD d fn [y])) p s = .ok (bs, s') →
      ∃ N tws, (∀ m, N ≤ m → tys.mapM (F m) = some tws) ∧ Pw R bs tws
  | _, _, .nil, s, s', bs, h => by
    obtain ⟨rfl, -⟩ := runM_pure_ok' h
    exact ⟨0, [], fun _ _ => rfl, .nil⟩
  | _, _, .cons (v := y) (t := th) hy hrest, s, s', bs, h => by
    rw [List.mapM_cons] at h
    obtain ⟨b, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
    obtain ⟨bs', s2, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
    obtain ⟨rfl, -⟩ := runM_pure_ok' h4
    obtain ⟨w, s3, h5, h6⟩ := runM_bind_inv _ _ _ _ _ _ h1
    obtain ⟨n, tw, hn, hw⟩ := step y th s s3 w hy h5
    obtain ⟨N, tws, hN, hws⟩ := post_elems mono step hpost hrest h3
    refine ⟨max n N, tw :: tws, fun m hm => ?_, .cons (hpost w tw _ _ b hw h6) hws⟩
    rw [List.mapM_cons, mono n m th tw (by omega) hn, hN m (by omega)]
    rfl

theorem boolOf_inv {w : Val} {s s' : EvalState} {b : Bool}
    (h : runM (boolOf w) p s = .ok (b, s')) : w = .bool b := by
  unfold boolOf at h
  split at h
  · obtain ⟨rfl, -⟩ := runM_pure_ok' h; rfl
  · exact (runM_failWith_ne h).elim

theorem optOf_inv {w : Val} {s s' : EvalState} {o : Option Val}
    (h : runM (optOf w) p s = .ok (o, s')) : w = .opt o := by
  unfold optOf at h
  split at h
  · obtain ⟨rfl, -⟩ := runM_pure_ok' h; rfl
  · exact (runM_failWith_ne h).elim

theorem Rep.bool_inv {b : Bool} {t : TVal} (h : Rep ty (.bool b) t) : t = .bool b := by
  cases h; rfl

theorem pw_bool {bs : List Bool} {tws : List TVal}
    (h : Pw (fun b tw => tw = TVal.bool b) bs tws) : tws = bs.map .bool := by
  induction h with
  | nil => rfl
  | cons h _ ih => subst h; simp [ih]

theorem allCells_bools (f : TVal → Option TVal) :
    ∀ (tys : List TVal) (bs : List Bool), tys.mapM f = some (bs.map .bool) →
      allCells f (chainOf tys) = some (bs.all id)
  | [], bs, h => by
    cases bs with
    | nil => simp [chainOf, allCells]
    | cons => simp at h
  | t :: tys, bs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨w, hw, ws, hws, he⟩ := h
    cases bs with
    | nil => simp at he
    | cons b bs =>
      simp only [List.map_cons, List.cons.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      simp only [chainOf, allCells, hw, Option.bind_eq_bind, Option.bind_some]
      cases b
      · simp
      · simp [allCells_bools f tys bs hws]

theorem anyCells_bools (f : TVal → Option TVal) :
    ∀ (tys : List TVal) (bs : List Bool), tys.mapM f = some (bs.map .bool) →
      anyCells f (chainOf tys) = some (bs.any id)
  | [], bs, h => by
    cases bs with
    | nil => simp [chainOf, anyCells]
    | cons => simp at h
  | t :: tys, bs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨w, hw, ws, hws, he⟩ := h
    cases bs with
    | nil => simp at he
    | cons b bs =>
      simp only [List.map_cons, List.cons.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      simp only [chainOf, anyCells, hw, Option.bind_eq_bind, Option.bind_some]
      cases b
      · simp [anyCells_bools f tys bs hws]
      · simp

theorem findCells_bools (f : TVal → Option TVal) :
    ∀ {ys : List Val} {tys : List TVal}, RepL ty ys tys → ∀ (bs : List Bool),
      tys.mapM f = some (bs.map .bool) →
      ∃ tv, findCells f (chainOf tys) = some tv ∧
        Rep ty (.opt ((ys.zip bs).find? (·.2) |>.map (·.1))) tv
  | _, _, .nil, bs, h => by
    cases bs with
    | nil => exact ⟨.obj (some "none") [], by simp [chainOf, findCells], by simpa using Rep.optNone⟩
    | cons => simp at h
  | _, _, .cons (v := y) (t := t) hy hrest, bs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨w, hw, ws, hws, he⟩ := h
    cases bs with
    | nil => simp at he
    | cons b bs =>
      simp only [List.map_cons, List.cons.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      simp only [chainOf, findCells, hw, Option.bind_eq_bind, Option.bind_some]
      cases b
      · simpa using findCells_bools f hrest bs hws
      · exact ⟨_, rfl, by simpa using Rep.optSome hy⟩

theorem filterL_bools (f : TVal → Option TVal) :
    ∀ {ys : List Val} {tys : List TVal}, RepL ty ys tys → ∀ (bs : List Bool),
      tys.mapM f = some (bs.map .bool) →
      ∃ tzs, filterL f tys = some tzs ∧
        RepL ty ((ys.zip bs).filter (·.2) |>.map (·.1)) tzs
  | _, _, .nil, bs, h => by
    cases bs with
    | nil => exact ⟨[], by simp [filterL], by simpa using RepL.nil⟩
    | cons => simp at h
  | _, _, .cons (v := y) (t := t) hy hrest, bs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨w, hw, ws, hws, he⟩ := h
    cases bs with
    | nil => simp at he
    | cons b bs =>
      simp only [List.map_cons, List.cons.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨tzs, hz, hr⟩ := filterL_bools f hrest bs hws
      simp only [filterL, hw, Option.bind_eq_bind, Option.bind_some]
      cases b
      · exact ⟨tzs, hz, by simpa using hr⟩
      · exact ⟨t :: tzs, by simp [hz], by simpa using RepL.cons hy hr⟩

theorem filterMapL_opts (f : TVal → Option TVal) :
    ∀ (tys : List TVal) {rs : List (Option Val)} {tws : List TVal},
      Pw (fun o tw => Rep ty (.opt o) tw) rs tws → tys.mapM f = some tws →
      ∃ tzs, filterMapL f tys = some tzs ∧ RepL ty (rs.filterMap id) tzs
  | [], _, _, hr, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    cases hr
    exact ⟨[], by simp [filterMapL], RepL.nil⟩
  | t :: tys, _, _, hr, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨w, hw, ws, hws, rfl⟩ := h
    cases hr with
    | cons hrw hrest =>
    obtain ⟨tzs, hz, hrz⟩ := filterMapL_opts f tys hrest hws
    simp only [filterMapL, hw, Option.bind_eq_bind, Option.bind_some]
    cases hrw with
    | optNone => exact ⟨tzs, hz, by simpa using hrz⟩
    | optSome hv => exact ⟨_ :: tzs, by simp only [hz]; rfl, by simpa using RepL.cons hv hrz⟩

theorem mapM_some : ∀ (l : List TVal), l.mapM some = some l
  | [] => rfl
  | x :: l => by simp [List.mapM_cons, mapM_some l]

theorem listAllT_chain (f : TVal → Option TVal) (ts : List TVal) :
    listAllT f (chainOf ts) = (allCells f (chainOf ts)).map .bool := by
  cases ts <;> rfl

theorem listAnyT_chain (f : TVal → Option TVal) (ts : List TVal) :
    listAnyT f (chainOf ts) = (anyCells f (chainOf ts)).map .bool := by
  cases ts <;> rfl

theorem listFindT_chain (f : TVal → Option TVal) (ts : List TVal) :
    listFindT f (chainOf ts) = findCells f (chainOf ts) := by
  cases ts <;> rfl

theorem listFilterT_chain (f : TVal → Option TVal) (ts : List TVal) :
    listFilterT f (chainOf ts) = (filterL f ts).map chainOf := by
  have : listFilterT f (chainOf ts) =
      (mapCells some (chainOf ts)).bind fun ys => (filterL f ys).bind fun zs => some (chainOf zs) := by
    cases ts <;> rfl
  rw [this, mapCells_chain, mapM_some, Option.bind_some]
  cases filterL f ts <;> rfl

theorem listFilterMapT_chain (f : TVal → Option TVal) (ts : List TVal) :
    listFilterMapT f (chainOf ts) = (filterMapL f ts).map chainOf := by
  have : listFilterMapT f (chainOf ts) =
      (mapCells some (chainOf ts)).bind fun ys => (filterMapL f ys).bind fun zs => some (chainOf zs) := by
    cases ts <;> rfl
  rw [this, mapCells_chain, mapM_some, Option.bind_some]
  cases filterMapL f ts <;> rfl

end Correctness.Target.TS.K
