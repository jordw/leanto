import Correctness.Passes.Rel.Congr
import Correctness.Passes.TailLoop
import Correctness.Eval.PrimEager
import Leanto.IR.TailLoopCheck

/-!
# The self tail call loop, backwards: the emitted program's loop in the plain program (link 2)

The backends print a function whose self tail calls lowering made a loop
(Leanto/TailLoop.lean) as that loop; link 1 is about the plain IR, where the
function calls itself. `gen` checks the loop against the plain declaration
(`loopDecl`, Leanto/IR/TailLoopCheck.lean) and the trees against the loop
(`withLoops`). Here: `withLoops p gs` and `p` are related as
Correctness/Passes/Rel/Congr.lean needs (`fnsOk_withLoops`), so a call of the
program the backends print that returns, returns the same in the plain one
(`withLoops_evalCall`).

The direction is the reverse of Correctness/Passes/TailLoop.lean's: a run of
the loop that returns is taken apart iteration by iteration, and each jump
(`ps := as; continue`) becomes the plain program's call `return f(as)` whose
body runs the rest of the loop (`LG`, by induction on the loop's depth). Inside
an iteration (`BC`, `SC`) the statements the pass keeps run the same in both
programs (`Rel.Inv`, the induction of Congr.lean).

What the check asks for, and why:
* `bindsOkB` and distinct parameters: the parameters stay at the back of the
  environment, under every local;
* `stepOk`: no statement assigns a parameter (an iteration's parameters are
  the ones it started with), no `continue` outside a nested loop, a parameter
  the loop does not assign (passed as itself) has been read before the self
  call (the plain call reads it again: `lookupVar` refuses a variable that
  is declared and not assigned, so the read must have succeeded already), and
  a parameter the loop assigns has a type `coerce` keeps (the call binds
  `coerce t v`, the `assign` binds `v`);
* `exits`: an iteration does not run off the end of the loop's body (the loop
  would go round again, the plain body would fail).
-/

namespace Correctness.Passes.TailLoopRel

open Leanto.IR Leanto.IR.Eval Correctness.Eval Correctness.Passes.Rel
open Correctness.Passes.TailLoopProof (execBlock_nil execBlock_cons execBlock_zero_cons runM_pure
  Loc go_keys go_append lookup_none foldl_go_append foldl_go_keys runM_bind_ok_inv
  assignVar_run foldlM_assign_run mapM_cons_run jump_env tick_state tick_shift runLoop_ret runLoop_succ
  scoped_succ coerce_idem lookup_append_out armsOf_find ctorOf_state matchRun match_eq stmt_kept
  trimF drop_locals bindsOkS_match equiv_run equiv_binds)
open Leanto.IR.TailLoopCheck

/-! ## Runs of the plain program -/

section
variable (p : Program)

/-- `Y`, run in `p` from `s` with more fuel (any `K` on top of `c`) and at any
large enough depth, ends in `r` at `s1` (with `K + m` left). -/
def PRun {α : Type} (Y : Nat → EvalM α) (s : EvalState) (r : α) (s1 : EvalState) : Prop :=
  ∃ c m D0, ∀ K D, D0 ≤ D → runM (Y D) p (shiftS s (K + c)) = .ok (r, shiftS s1 (K + m))
end

variable {q p : Program}

theorem prun_bind {α β : Type} {X : Nat → EvalM α} {G : Nat → α → EvalM β} {s s' s1 : EvalState}
    {a : α} {b : β} (h1 : PRun p X s a s') (h2 : PRun p (fun D => G D a) s' b s1) :
    PRun p (fun D => X D >>= G D) s b s1 := by
  obtain ⟨c1, m1, D1, hY⟩ := h1
  obtain ⟨c2, m2, D2, hG⟩ := h2
  refine ⟨c1 + c2, m1 + m2, max D1 D2, fun K D hD => ?_⟩
  have e1 := hY (K + c2) D (by omega)
  rw [show K + c2 + c1 = K + (c1 + c2) by omega] at e1
  rw [runM_bind_ok _ _ p _ a _ e1]
  have e2 := hG (K + m1) D (by omega)
  rw [show K + c2 + m1 = K + m1 + c2 by omega, e2, show K + m1 + m2 = K + (m1 + m2) by omega]

theorem prun_pure {α : Type} (a : α) (s : EvalState) : PRun p (fun _ => pure a) s a s :=
  ⟨0, 0, 0, fun _ _ _ => rfl⟩

/-- `Y`, `j` levels above `Z`. -/
theorem prun_depth {α : Type} {Y Z : Nat → EvalM α} {s s1 : EvalState} {r : α} (j : Nat)
    (hY : ∀ D, Y (D + j) = Z D) (h : PRun p Z s r s1) : PRun p Y s r s1 := by
  obtain ⟨c, m, D0, h⟩ := h
  refine ⟨c, m, D0 + j, fun K D hD => ?_⟩
  obtain ⟨D', rfl⟩ : ∃ D', D = D' + j := ⟨D - j, by omega⟩
  rw [hY]
  exact h K D' (by omega)

/-- From a state with `j` more units of fuel. -/
theorem prun_unshift {α : Type} {Y : Nat → EvalM α} {s s' s1 : EvalState} {r : α} {j : Nat}
    (hs : s = shiftS s' j) (h : PRun p Y s' r s1) : PRun p Y s r s1 := by
  obtain ⟨c, m, D0, h⟩ := h
  refine ⟨c, m + j, D0, fun K D hD => ?_⟩
  subst hs
  rw [shiftS_add', show j + (K + c) = (K + j) + c by omega, h (K + j) D hD,
    show K + j + m = K + (m + j) by omega]

/-- A tick of the plain program first. -/
theorem prun_tick {α : Type} {Z : Nat → EvalM α} {s s1 : EvalState} {r : α}
    (h : PRun p Z s r s1) : PRun p (fun D => tick >>= fun _ => Z D) s r s1 := by
  obtain ⟨c, m, D0, h⟩ := h
  refine ⟨c + 1, m, D0, fun K D hD => ?_⟩
  rw [show K + (c + 1) = (K + c) + 1 by omega, runM_bind_ok _ _ p _ () _ (tick_shift p s (K + c))]
  exact h K D hD

theorem prun_of_rel {α : Type} {X : EvalM α} {Y : Nat → EvalM α} {s s1 : EvalState} {v : α}
    (h : Rel q p X Y) (hr : runM X q s = .ok (v, s1)) : PRun p Y s v s1 :=
  h s v s1 hr

/-! ## What a run reads -/

theorem mapM_ok_mem {α β : Type} {f : α → EvalM β} {q : Program} :
    ∀ (as : List α) {s : EvalState} {vs : List β} {s1 : EvalState},
    runM (as.mapM f) q s = .ok (vs, s1) → ∀ a ∈ as, ∃ s' v s'', runM (f a) q s' = .ok (v, s'')
  | [], _, _, _, _, a, ha => by cases ha
  | b :: as, s, vs, s1, h, a, ha => by
    rw [mapM_cons_run] at h
    obtain ⟨v, s2, h1, h⟩ := runM_bind_ok_inv h
    obtain ⟨vs', s3, h2, _⟩ := runM_bind_ok_inv h
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨s, v, s2, h1⟩
    · exact mapM_ok_mem as h2 a ha

theorem mem_svL {x : String} : ∀ {as : List Expr}, x ∈ svL as → ∃ a ∈ as, x ∈ sv a
  | [], h => by simp [svL] at h
  | a :: as, h => by
    simp only [svL, List.mem_append] at h
    rcases h with h | h
    · exact ⟨a, by simp, h⟩
    · obtain ⟨b, hb, hx⟩ := mem_svL h
      exact ⟨b, by simp [hb], hx⟩

theorem mem_svF {x : String} : ∀ {fs : List (String × Expr)}, x ∈ svF fs → ∃ y ∈ fs, x ∈ sv y.2
  | [], h => by simp [svF] at h
  | (n, a) :: fs, h => by
    simp only [svF, List.mem_append] at h
    rcases h with h | h
    · exact ⟨(n, a), by simp, h⟩
    · obtain ⟨b, hb, hx⟩ := mem_svF h
      exact ⟨b, by simp [hb], hx⟩

/-- The first argument of a primitive is evaluated first, lazy or not. -/
theorem prim_first {q : Program} {d : Nat} {env : Env} {op : Prim} {a : Expr} {rest : List Expr}
    {s s1 : EvalState} {v : Val} (h : runM (evalExprD (d + 1) env (.prim op (a :: rest))) q s = .ok (v, s1)) :
    ∃ w s2, runM (evalExprD d env a) q s = .ok (w, s2) := by
  by_cases hz : (op = .bool_and ∨ op = .bool_or) ∧ rest.length = 1
  · obtain ⟨hop, hl⟩ := hz
    obtain ⟨b, rfl⟩ : ∃ b, rest = [b] := by
      rcases rest with _ | ⟨b, _ | ⟨c, r⟩⟩ <;> simp at hl
      exact ⟨b, rfl⟩
    rcases hop with rfl | rfl
    · have e : evalExprD (d + 1) env (.prim .bool_and [a, b]) = (do
          if (← boolOf (← evalExprD d env a)) then pure (Val.bool (← boolOf (← evalExprD d env b)))
          else pure (Val.bool false)) := rfl
      rw [e] at h
      obtain ⟨w, s2, h1, _⟩ := runM_bind_ok_inv h
      exact ⟨w, s2, h1⟩
    · have e : evalExprD (d + 1) env (.prim .bool_or [a, b]) = (do
          if (← boolOf (← evalExprD d env a)) then pure (Val.bool true)
          else pure (Val.bool (← boolOf (← evalExprD d env b)))) := rfl
      rw [e] at h
      obtain ⟨w, s2, h1, _⟩ := runM_bind_ok_inv h
      exact ⟨w, s2, h1⟩
  · have hE : Eager op ∨ (a :: rest).length ≠ 2 := by
      by_cases hop : op = .bool_and ∨ op = .bool_or
      · right; simp only [List.length_cons]; intro h2; exact hz ⟨hop, by omega⟩
      · left; exact ⟨fun e => hop (Or.inl e), fun e => hop (Or.inr e)⟩
    rw [evalExprD_prim d env op _ hE] at h
    obtain ⟨vs, s2, h1, _⟩ := runM_bind_ok_inv h
    obtain ⟨s', w, s'', hw⟩ := mapM_ok_mem (a :: rest) h1 a (by simp)
    rw [mapM_cons_run] at h1
    obtain ⟨w1, s3, h3, _⟩ := runM_bind_ok_inv h1
    exact ⟨w1, s3, h3⟩

/-- A run that returns looked up every variable its expression surely reads,
and found it bound to a value. -/
theorem sv_ok {q : Program} : ∀ (d : Nat) (env : Env) (e : Expr) (s s1 : EvalState) (v : Val),
    runM (evalExprD d env e) q s = .ok (v, s1) → ∀ x ∈ sv e, env.lookup x ≠ some .undef
  | 0, _, _, _, _, _, h => by cases h
  | d + 1, env, e, s, s1, v, h => by
    intro x hx
    cases e with
    | var y =>
      simp only [sv, List.mem_singleton] at hx
      subst hx
      have e1 : evalExprD (d + 1) env (.var x) = lookupVar env x := rfl
      rw [e1] at h
      unfold lookupVar at h
      intro hu
      rw [hu] at h
      cases h
    | lit l => simp [sv] at hx
    | call g as =>
      have e1 : evalExprD (d + 1) env (.call g as) = (do
          let vs ← as.mapM (evalExprD d env)
          let p ← read
          match p.fns[g]? with
          | some dec => callFnD d dec vs
          | none => refuse s!"call of {g.toString}" "no function of that name in the program") := rfl
      rw [e1] at h
      obtain ⟨vs, s2, h1, _⟩ := runM_bind_ok_inv h
      obtain ⟨a, ha, hxa⟩ := mem_svL (by simpa [sv] using hx)
      obtain ⟨s', w, s'', ha'⟩ := mapM_ok_mem as h1 a ha
      exact sv_ok d env a s' s'' w ha' x hxa
    | prim op as =>
      by_cases hz : op = .bool_and ∨ op = .bool_or
      · simp only [sv, if_pos hz] at hx
        cases as with
        | nil => simp [svHead] at hx
        | cons a rest =>
          simp only [svHead] at hx
          obtain ⟨w, s2, h1⟩ := prim_first h
          exact sv_ok d env a s s2 w h1 x hx
      · simp only [sv, if_neg hz] at hx
        rw [evalExprD_prim d env op as (Or.inl ⟨fun e => hz (Or.inl e), fun e => hz (Or.inr e)⟩)] at h
        obtain ⟨vs, s2, h1, _⟩ := runM_bind_ok_inv h
        obtain ⟨a, ha, hxa⟩ := mem_svL hx
        obtain ⟨s', w, s'', ha'⟩ := mapM_ok_mem as h1 a ha
        exact sv_ok d env a s' s'' w ha' x hxa
    | apply g as =>
      have e1 : evalExprD (d + 1) env (.apply g as) = (do
          let fv ← evalExprD d env g
          let vs ← as.mapM (evalExprD d env)
          applyValD d fv vs) := rfl
      rw [e1] at h
      obtain ⟨fv, s2, h1, h⟩ := runM_bind_ok_inv h
      obtain ⟨vs, s3, h2, _⟩ := runM_bind_ok_inv h
      simp only [sv, List.mem_append] at hx
      rcases hx with hx | hx
      · exact sv_ok d env g s s2 fv h1 x hx
      · obtain ⟨a, ha, hxa⟩ := mem_svL hx
        obtain ⟨s', w, s'', ha'⟩ := mapM_ok_mem as h2 a ha
        exact sv_ok d env a s' s'' w ha' x hxa
    | field e f =>
      have e1 : evalExprD (d + 1) env (.field e f) = (do fieldOf (← evalExprD d env e) f) := rfl
      rw [e1] at h
      obtain ⟨w, s2, h1, _⟩ := runM_bind_ok_inv h
      simp only [sv] at hx
      exact sv_ok d env e s s2 w h1 x hx
    | construct ty c fs =>
      have e1 : evalExprD (d + 1) env (.construct ty c fs) = (do
          let fs ← fs.mapM fun (n, e) => do pure (n, ← evalExprD d env e)
          pure (.rec_ ty c fs)) := rfl
      rw [e1] at h
      obtain ⟨vs, s2, h1, _⟩ := runM_bind_ok_inv h
      simp only [sv] at hx
      obtain ⟨y, hy, hxy⟩ := mem_svF hx
      obtain ⟨s', w, s'', hy'⟩ := mapM_ok_mem fs h1 y hy
      obtain ⟨n, a⟩ := y
      obtain ⟨w1, s3, h3, _⟩ := runM_bind_ok_inv hy'
      exact sv_ok d env a s' s3 w1 h3 x hxy
    | lambda ps ret body => simp [sv] at hx


/-! ## The parameters' environment -/

/-- Each value is what `coerce` makes of it at its parameter's type: the
environment a call binds is then the parameters zipped with the values. -/
def Fixed (params : List (String × Ty)) (vs : List Val) : Prop :=
  vs.length = params.length ∧ ∀ x ∈ params.zip vs, coerce x.1.2 x.2 = x.2

theorem fixed_nil : Fixed [] [] := ⟨rfl, fun x hx => by cases hx⟩

theorem fixed_cons {x : String × Ty} {params : List (String × Ty)} {v : Val} {vs : List Val}
    (h1 : coerce x.2 v = v) (h2 : Fixed params vs) : Fixed (x :: params) (v :: vs) := by
  refine ⟨by simp [h2.1], fun y hy => ?_⟩
  simp only [List.zip_cons_cons, List.mem_cons] at hy
  rcases hy with rfl | hy
  · exact h1
  · exact h2.2 y hy

theorem fixed_tail {x : String × Ty} {params : List (String × Ty)} {v : Val} {vs : List Val}
    (h : Fixed (x :: params) (v :: vs)) : coerce x.2 v = v ∧ Fixed params vs :=
  ⟨h.2 (x, v) (by simp), ⟨by have := h.1; simpa using this, fun y hy => h.2 y (by simp [hy])⟩⟩

/-- The environment a call binds, for values that `coerce` keeps. -/
theorem fixed_bind : ∀ (params : List (String × Ty)) (vs : List Val), Fixed params vs →
    ((params.zip vs).map fun ((n, t), v) => (n, coerce t v)) = (params.map Prod.fst).zip vs
  | [], _, _ => by simp
  | _ :: _, [], h => by have := h.1; simp at this
  | (n, t) :: params, v :: vs, h => by
    obtain ⟨h1, h2⟩ := fixed_tail h
    simp only [List.zip_cons_cons, List.map_cons]
    rw [fixed_bind params vs h2]
    simp only at h1
    rw [h1]

/-- The environment a call binds, for any values. -/
theorem bind_fixed : ∀ (params : List (String × Ty)) (args : List Val), params.length = args.length →
    ∃ vs, Fixed params vs ∧
      ((params.zip args).map fun ((n, t), v) => (n, coerce t v)) = (params.map Prod.fst).zip vs
  | [], [], _ => ⟨[], fixed_nil, rfl⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | (n, t) :: params, a :: args, h => by
    obtain ⟨vs, hf, he⟩ := bind_fixed params args (by simpa using h)
    refine ⟨coerce t a :: vs, fixed_cons (x := (n, t)) (coerce_idem t a) hf, ?_⟩
    simp only [List.zip_cons_cons, List.map_cons]
    rw [he]

/-- A parameter's binding among the parameters. -/
theorem lookup_params : ∀ (params : List (String × Ty)) (vs : List Val), Fixed params vs →
    (params.map Prod.fst).Nodup → ∀ x ∈ params,
      ∃ w, ((params.map Prod.fst).zip vs).lookup x.1 = some w ∧ coerce x.2 w = w
  | [], _, _, _, x, hx => by cases hx
  | _ :: _, [], h, _, _, _ => by have := h.1; simp at this
  | (n, t) :: params, v :: vs, h, hnd, x, hx => by
    obtain ⟨h1, h2⟩ := fixed_tail h
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨v, by simp [List.lookup], h1⟩
    · have hxn : x.1 ≠ n := fun e => hnd.1 (e ▸ List.mem_map_of_mem hx)
      obtain ⟨w, hw, hc⟩ := lookup_params params vs h2 hnd.2 x hx
      refine ⟨w, ?_, hc⟩
      have : (x.1 == n) = false := by simpa using hxn
      simp only [List.map_cons, List.zip_cons_cons, List.lookup, this]
      exact hw

theorem not_in_locals {ps : List String} {L : Env} (hL : Loc ps L) {x : String} (hx : x ∈ ps) :
    x ∉ L.map Prod.fst := by
  intro hm
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
  exact hL y hy hx

theorem loc_of_keys {ps : List String} {L L' : Env} (hL : Loc ps L) (hk : L'.map Prod.fst = L.map Prod.fst) :
    Loc ps L' := by
  intro x hx hp
  have : x.1 ∈ L.map Prod.fst := by rw [← hk]; exact List.mem_map_of_mem hx
  exact not_in_locals hL hp this

theorem loc_append {ps : List String} {L L' : Env} (h1 : Loc ps L) (h2 : Loc ps L') : Loc ps (L ++ L') := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact h1 x hx
  · exact h2 x hx

/-- The parameters a run has read: none is a variable declared and not assigned. -/
def RInv (P : Env) (R : List String) : Prop := ∀ x ∈ R, P.lookup x ≠ some .undef

theorem rinv_nil (P : Env) : RInv P [] := fun _ hx => by cases hx

theorem rinv_append {P : Env} {R R' : List String} (h : RInv P R) (h' : RInv P R') : RInv P (R ++ R') := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact h x hx
  · exact h' x hx

theorem rinv_of_env {ps : List String} {L P : Env} (hL : Loc ps L) (hP : P.map Prod.fst = ps)
    {xs : List String} (h : ∀ x ∈ xs, (L ++ P).lookup x ≠ some .undef) : RInv P xs := by
  intro x hx
  by_cases hp : x ∈ ps
  · rw [← lookup_append_out L P (not_in_locals hL hp)]
    exact h x hx
  · rw [lookup_none P (by rw [hP]; exact hp)]
    simp

/-! ## The jump's arguments -/

theorem coerce_triv {t : Ty} (h : coerceTriv t = true) (v : Val) : coerce t v = v := by
  cases t <;> simp [coerceTriv] at h <;> cases v <;> rfl

theorem argOk_kept {R : List String} {x : String × Ty} {a : Expr}
    (hk : TailLoop.keepArg (x.1, a) = true) (h : argOk R x a = true) : coerceTriv x.2 = true := by
  cases a with
  | var y =>
    have hy : y ≠ x.1 := by simpa [TailLoop.keepArg] using hk
    have hb : (y == x.1) = false := by simpa using hy
    simpa [argOk, hb] using h
  | _ => simpa [argOk] using h

theorem keepArg_false {n : String} {a : Expr} (hk : ¬ TailLoop.keepArg (n, a) = true) : a = .var n := by
  cases a with
  | var y =>
    have : y = n := by simpa [TailLoop.keepArg] using hk
    rw [this]
  | _ => simp [TailLoop.keepArg] at hk

/-- The arguments of a self call: the loop evaluates the ones it assigns, the
call evaluates them all; one passed as its own parameter reads the
parameter's binding (which the run has read already, so it is a value). -/
theorem args_rel {d : Nat} {env : Env}
    (hE : ∀ a : Expr, Rel q p (evalExprD d env a) (fun D => evalExprD D env a)) {R : List String} :
    ∀ (params : List (String × Ty)) (as : List Expr) (s s1 : EvalState) (kvs : List (String × Val)),
    params.length = as.length → argsOk params R as = true →
    (∀ x ∈ params, x.1 ∈ R → env.lookup x.1 ≠ some .undef) →
    (∀ x ∈ params, ∃ w, env.lookup x.1 = some w ∧ coerce x.2 w = w) →
    runM ((((params.map Prod.fst).zip as).filter TailLoop.keepArg).mapM
        (fun (x : String × Expr) => match x with | (n, e) => do pure (n, ← evalExprD d env e))) q s =
      .ok (kvs, s1) →
    ∃ vs : List Val, vs.length = as.length ∧
      kvs = ((((params.map Prod.fst).zip as).zip vs).filter (fun x => TailLoop.keepArg x.1)).map
        (fun x => (x.1.1, x.2)) ∧
      (∀ x ∈ ((params.map Prod.fst).zip as).zip vs, TailLoop.keepArg x.1 = false → env.lookup x.1.1 = some x.2) ∧
      Fixed params vs ∧
      PRun p (fun D => as.mapM (evalExprD D env)) s vs s1
  | [], [], s, s1, kvs, _, _, _, _, h => by
    cases h
    exact ⟨[], rfl, rfl, fun x hx => by simp at hx, fixed_nil, prun_pure _ _⟩
  | [], _ :: _, _, _, _, hl, _, _, _, _ => by simp at hl
  | _ :: _, [], _, _, _, hl, _, _, _, _ => by simp at hl
  | (n, t) :: params, a :: as, s, s1, kvs, hl, hok, hR, hW, h => by
    simp only [argsOk, List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hok
    have hok2 : argsOk params R as = true := by simpa [argsOk] using hok.2
    have hcons : ∀ D, (a :: as).mapM (evalExprD D env) = (evalExprD D env a >>= fun v =>
        as.mapM (evalExprD D env) >>= fun vs => pure (v :: vs)) := fun D => mapM_cons_run _ _ _
    by_cases hk : TailLoop.keepArg (n, a) = true
    · rw [List.map_cons, List.zip_cons_cons, List.filter_cons_of_pos hk, mapM_cons_run] at h
      obtain ⟨⟨n', v⟩, s2, h1, h⟩ := runM_bind_ok_inv h
      obtain ⟨kvs', s3, h2, h⟩ := runM_bind_ok_inv h
      cases h
      dsimp only at h1
      obtain ⟨v1, s4, h3, h4⟩ := runM_bind_ok_inv h1
      rw [runM_pure] at h4
      simp only [Except.ok.injEq, Prod.mk.injEq] at h4
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h4
      obtain ⟨vs, hvl, hkv, hdrop, hfx, hpr⟩ := args_rel hE params as s4 s1 kvs' (by simpa using hl) hok2
        (fun x hx => hR x (by simp [hx])) (fun x hx => hW x (by simp [hx])) h2
      have hct : coerce t v1 = v1 := coerce_triv (argOk_kept (x := (n, t)) hk hok.1) v1
      refine ⟨v1 :: vs, by simp [hvl], ?_, ?_, fixed_cons (x := (n, t)) hct hfx, ?_⟩
      · simp only [List.map_cons, List.zip_cons_cons, List.filter_cons, hk, ite_true, hkv]
      · intro x hx hkx
        simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hx
        rcases hx with rfl | hx
        · simp [hk] at hkx
        · exact hdrop x hx hkx
      · rw [show (fun D => (a :: as).mapM (evalExprD D env)) = fun D => (evalExprD D env a >>= fun v =>
            as.mapM (evalExprD D env) >>= fun vs => pure (v :: vs)) from funext hcons]
        exact prun_bind (prun_of_rel (hE a) h3) (prun_bind hpr (prun_pure _ _))
    · have ha := keepArg_false hk
      subst ha
      rw [List.map_cons, List.zip_cons_cons, List.filter_cons_of_neg hk] at h
      obtain ⟨vs, hvl, hkv, hdrop, hfx, hpr⟩ := args_rel hE params as s s1 kvs (by simpa using hl) hok2
        (fun x hx => hR x (by simp [hx])) (fun x hx => hW x (by simp [hx])) h
      have hRn : n ∈ R := by simpa [argOk] using hok.1
      obtain ⟨w, hw, hcw⟩ := hW (n, t) (by simp)
      have hwu : w ≠ .undef := fun e => hR (n, t) (by simp) hRn (by rw [hw, e])
      refine ⟨w :: vs, by simp [hvl], ?_, ?_, fixed_cons (x := (n, t)) hcw hfx, ?_⟩
      · simp only [List.map_cons, List.zip_cons_cons, List.filter_cons, hkv]
        simp [TailLoop.keepArg]
      · intro x hx hkx
        simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hw
        · exact hdrop x hx hkx
      · rw [show (fun D => (Expr.var n :: as).mapM (evalExprD D env)) = fun D => (evalExprD D env (.var n) >>= fun v =>
            as.mapM (evalExprD D env) >>= fun vs => pure (v :: vs)) from funext hcons]
        refine prun_bind ?_ (prun_bind hpr (prun_pure _ _))
        refine ⟨0, 0, 1, fun K D hD => ?_⟩
        obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
        show runM (lookupVar env n) p _ = _
        unfold lookupVar
        rw [hw]
        cases w <;> first | rfl | exact absurd rfl hwu

/-- A call of `dp` on values its parameters keep, whose body returns. -/
theorem call_prun {dp : FnDecl} {vs : List Val} {s s1 : EvalState} {w : Val} (hfx : Fixed dp.params vs)
    (h : PRun p (fun D => execBlockD D ((dp.params.map Prod.fst).zip vs) dp.body) s (.ret w) s1) :
    PRun p (fun D => callFnD D dp vs) s (coerce dp.ret w) s1 := by
  obtain ⟨c, m, D0, h⟩ := h
  refine ⟨c + 1, m, D0 + 2, fun K D hD => ?_⟩
  obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 + 1 := ⟨D - 2, by omega⟩
  show runM (callFnD (D' + 1 + 1) dp vs) p _ = _
  have e3 : callFnD (D' + 1 + 1) dp vs = (do
      tick
      if dp.params.length != vs.length then
        failWith s!"{dp.name} takes {dp.params.length} arguments, given {vs.length}"
      try
        let env := (dp.params.zip vs).map fun ((n, t), v) => (n, coerce t v)
        runBodyD (D' + 1) env dp.ret dp.body
      catch e =>
        throw { e with path := e.path ++ [dp.name.toString] }) := rfl
  rw [e3, show K + (c + 1) = (K + c) + 1 by omega, runM_bind_ok _ _ p _ () _ (tick_shift p s (K + c))]
  rw [if_neg (by simp [hfx.1])]
  apply runM_try_ok
  rw [fixed_bind dp.params vs hfx]
  have e4 : runBodyD (D' + 1) ((dp.params.map Prod.fst).zip vs) dp.ret dp.body = (do
      match ← execBlockD D' ((dp.params.map Prod.fst).zip vs) dp.body with
      | .ret v => pure (coerce dp.ret v)
      | .next _ => failWith "a body ended without returning"
      | .cont _ => failWith "continue outside a loop") := rfl
  rw [e4, runM_bind_ok _ _ p _ _ _ (h K D' (by omega))]
  rfl

/-- `Y` starts as `Z` does, `j` levels up, after steps that leave `s` for `sX`. -/
theorem prun_transport {α : Type} {Y Z : Nat → EvalM α} {s sX s1 : EvalState} {r : α}
    (hT : ∃ c0 m0 D1, ∀ K D, D1 ≤ D → runM (Y (D + 1)) p (shiftS s (K + c0)) = runM (Z D) p (shiftS sX (K + m0)))
    (h : PRun p Z sX r s1) : PRun p Y s r s1 := by
  obtain ⟨c, m, D0, h⟩ := h
  obtain ⟨c0, m0, D1, hT⟩ := hT
  refine ⟨c + c0, m + m0, max D0 D1 + 1, fun K D hD => ?_⟩
  obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
  rw [show K + (c + c0) = (K + c) + c0 by omega, hT (K + c) D' (by omega),
    show K + c + m0 = (K + m0) + c by omega, h (K + m0) D' (by omega),
    show K + m0 + m = K + (m + m0) by omega]

/-! ## An iteration does not fall through -/

theorem single_inv {q : Program} {k : Nat} {env : Env} {st : Stmt} {s s1 : EvalState} {fl : Flow}
    (h : runM (execBlockD k env [st]) q s = .ok (fl, s1)) :
    ∃ k', k = k' + 1 ∧ runM (execStmtD k' env st) q s = .ok (fl, s1) := by
  cases k with
  | zero => rw [execBlock_zero_cons] at h; cases h
  | succ k =>
    refine ⟨k, rfl, ?_⟩
    rw [execBlock_cons] at h
    obtain ⟨fl1, s2, h1, h⟩ := runM_bind_ok_inv h
    cases fl1 with
    | next e => change runM (execBlockD k e []) q s2 = _ at h; rw [execBlock_nil] at h; cases h; exact h1
    | ret v => cases h; exact h1
    | cont e => cases h; exact h1

theorem scoped_inv {q : Program} {k : Nat} {outer inner : Env} {b : List Stmt} {s s1 : EvalState} {fl : Flow}
    (h : runM (scopedBlockD k outer inner b) q s = .ok (fl, s1)) :
    ∃ k' fl0, k = k' + 1 ∧ runM (execBlockD k' inner b) q s = .ok (fl0, s1) ∧ fl = trimF outer fl0 := by
  cases k with
  | zero => cases h
  | succ k =>
    rw [scoped_succ] at h
    cases hr : runM (execBlockD k inner b) q s with
    | error e => rw [hr] at h; cases h
    | ok r =>
      obtain ⟨fl0, s2⟩ := r
      rw [hr] at h
      cases h
      exact ⟨k, fl0, rfl, hr, rfl⟩

theorem armsOk_find {f : Lean.Name} {params : List (String × Ty)} {R : List String} {c : String} :
    ∀ {arms : List Arm} {c' : String} {bs : List (String × String)} {b : List Stmt},
      arms.find? (fun | .mk ctor _ _ => ctor == c) = some (.mk c' bs b) →
      armsOk f params R arms = true → stepOk f params R b = true
  | [], _, _, _, h, _ => by cases h
  | .mk c0 bs0 b0 :: arms, c', bs, b, h, ha => by
    simp only [armsOk, Bool.and_eq_true] at ha
    by_cases hc : c0 = c
    · subst hc
      simp [List.find?] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ha.1
    · have hcb : (c0 == c) = false := by simpa using hc
      simp only [List.find?, hcb] at h
      exact armsOk_find h ha.2

theorem exitsA_find {c : String} :
    ∀ {arms : List Arm} {c' : String} {bs : List (String × String)} {b : List Stmt},
      arms.find? (fun | .mk ctor _ _ => ctor == c) = some (.mk c' bs b) → exitsA arms = true → exits b = true
  | [], _, _, _, h, _ => by cases h
  | .mk c0 bs0 b0 :: arms, c', bs, b, h, ha => by
    simp only [exitsA, Bool.and_eq_true] at ha
    by_cases hc : c0 = c
    · subst hc
      simp [List.find?] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ha.1
    · have hcb : (c0 == c) = false := by simpa using hc
      simp only [List.find?, hcb] at h
      exact exitsA_find h ha.2

theorem binds_state {q : Program} (c : String) (fs : List (String × Val)) :
    ∀ (bs : List (String × String)) (env env' : Env) (s s1 : EvalState),
      runM (bs.foldlM (init := env) fun env (f, l) =>
          match fs.lookup f with
          | some v => pure ((l, v) :: env)
          | none => failWith s!"a match on {c} binds {f}, which it does not have") q s = .ok (env', s1) →
      s1 = s ∧ ∃ L', env' = L' ++ env ∧ ∀ x ∈ L', ∃ y ∈ bs, x.1 = y.2
  | [], env, env', s, s1, h => by cases h; exact ⟨rfl, [], rfl, fun x hx => by cases hx⟩
  | (f, l) :: bs, env, env', s, s1, h => by
    simp only [List.foldlM_cons] at h
    cases hlk : fs.lookup f with
    | none =>
      rw [hlk] at h
      obtain ⟨_, _, h1, _⟩ := runM_bind_ok_inv h
      cases h1
    | some w =>
      rw [hlk] at h
      obtain ⟨e1, s2, h1, h⟩ := runM_bind_ok_inv h
      cases h1
      obtain ⟨hs, L', rfl, hL'⟩ := binds_state c fs bs _ env' s s1 h
      refine ⟨hs, L' ++ [(l, w)], by simp, fun x hx => ?_⟩
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨y, hy, hxy⟩ := hL' x hx
        exact ⟨y, by simp [hy], hxy⟩
      · simp at hx
        subst hx
        exact ⟨(f, l), by simp, rfl⟩

/-- The pass's output of a block whose every path exits does not go on. -/
theorem exits_no_next {q : Program} : ∀ (k : Nat) (b : List Stmt) (env e : Env) (s s1 : EvalState),
    exits b = true → runM (execBlockD k env b) q s = .ok (.next e, s1) → False
  | _, [], _, _, _, _, hx, _ => by simp [exits] at hx
  | 0, _ :: _, _, _, _, _, _, h => by rw [execBlock_zero_cons] at h; cases h
  | k + 1, st :: rest, env, e, s, s1, hx, h => by
    rw [execBlock_cons] at h
    obtain ⟨fl1, s2, h1, h⟩ := runM_bind_ok_inv h
    cases rest with
    | cons st2 rest =>
      have hx' : exits (st2 :: rest) = true := by simpa [exits] using hx
      cases fl1 with
      | next e1 => exact exits_no_next k (st2 :: rest) e1 e s2 s1 hx' h
      | ret v => cases h
      | cont e1 => cases h
    | nil =>
      have hx' : exitsS st = true := by simpa [exits] using hx
      cases fl1 with
      | ret v => cases h
      | cont e1 => cases h
      | next e1 =>
        cases k with
        | zero => cases h1
        | succ k =>
        cases st with
        | return_ x =>
          have e2 : execStmtD (k + 1) env (.return_ x) = (do pure (.ret (← evalExprD k env x))) := rfl
          rw [e2] at h1
          obtain ⟨_, _, _, h1⟩ := runM_bind_ok_inv h1
          cases h1
        | continue_ => cases h1
        | unreachable_ => cases h1
        | loop b =>
          have e2 : execStmtD (k + 1) env (.loop b) = runLoopD k env b := rfl
          rw [e2] at h1
          obtain ⟨v, hv⟩ := runLoop_ret k env b s s2 _ h1
          cases hv
        | if_ c t f =>
          simp only [exitsS, Bool.and_eq_true] at hx'
          have e2 : execStmtD (k + 1) env (.if_ c t f) = (do
              tick
              match ← evalExprD k env c with
              | .bool true => scopedBlockD k env env t
              | .bool false => scopedBlockD k env env f
              | v => failWith s!"an if on {v.describe}") := rfl
          rw [e2] at h1
          obtain ⟨_, _, _, h1⟩ := runM_bind_ok_inv h1
          obtain ⟨cv, _, _, h1⟩ := runM_bind_ok_inv h1
          cases cv with
          | bool bv =>
            cases bv with
            | true =>
              obtain ⟨k', fl0, rfl, h0, hfl⟩ := scoped_inv h1
              cases fl0 with
              | next e0 => exact exits_no_next k' t env e0 _ _ hx'.1 h0
              | ret _ => cases hfl
              | cont _ => cases hfl
            | false =>
              obtain ⟨k', fl0, rfl, h0, hfl⟩ := scoped_inv h1
              cases fl0 with
              | next e0 => exact exits_no_next k' f env e0 _ _ hx'.2 h0
              | ret _ => cases hfl
              | cont _ => cases hfl
          | _ => cases h1
        | match_ sc ty arms dd =>
          have hxa : exitsA arms = true ∧ dd.all exits = true := by
            cases dd <;> simp_all [exitsS, Option.all]
          rw [match_eq] at h1
          unfold matchRun at h1
          obtain ⟨_, _, _, h1⟩ := runM_bind_ok_inv h1
          obtain ⟨sv0, _, _, h1⟩ := runM_bind_ok_inv h1
          obtain ⟨cf, _, _, h1⟩ := runM_bind_ok_inv h1
          obtain ⟨c, fs⟩ := cf
          dsimp only at h1
          revert h1
          cases hf : arms.find? (fun | .mk ctor _ _ => ctor == c) with
          | some arm =>
            intro h1
            obtain ⟨c', bs, body⟩ := arm
            dsimp only at h1
            obtain ⟨env', _, _, h1⟩ := runM_bind_ok_inv h1
            obtain ⟨k', fl0, rfl, h0, hfl⟩ := scoped_inv h1
            cases fl0 with
            | next e0 => exact exits_no_next k' body env' e0 _ _ (exitsA_find hf hxa.1) h0
            | ret _ => cases hfl
            | cont _ => cases hfl
          | none =>
            intro h1
            cases dd with
            | none => cases h1
            | some b =>
              obtain ⟨k', fl0, rfl, h0, hfl⟩ := scoped_inv h1
              cases fl0 with
              | next e0 => exact exits_no_next k' b env e0 _ _ (by simpa [Option.all] using hxa.2) h0
              | ret _ => cases hfl
              | cont _ => cases hfl
        | _ => simp [exitsS] at hx'

/-! ## Statements the pass keeps -/

theorem go_append_in (n : String) (v : Val) : ∀ L P : Env, n ∈ L.map Prod.fst →
    assignVar.go n v (L ++ P) = assignVar.go n v L ++ P
  | [], _, h => by cases h
  | (k, w) :: L, P, h => by
    rw [List.cons_append]
    by_cases hk : (k == n) = true
    · simp only [assignVar.go, hk, ite_true, List.cons_append]
    · have hn : n ∈ L.map Prod.fst := by
        simp only [List.map_cons, List.mem_cons] at h
        rcases h with h | h
        · exact absurd (by simp [h]) hk
        · exact h
      simp only [assignVar.go, hk, Bool.false_eq_true, ite_false, List.cons_append]
      rw [go_append_in n v L P hn]

/-- Assignments to locals only: the parameters stay as they are. -/
theorem assign_locals {q : Program} {ps : List String} {P : Env} (hP : P.map Prod.fst = ps) :
    ∀ (kvs : List (String × Val)) (L env' : Env) (s s1 : EvalState), (∀ x ∈ kvs, x.1 ∉ ps) →
    runM (kvs.foldlM (fun env (x : String × Val) => match x with | (n, v) => assignVar env n v) (L ++ P)) q s =
      .ok (env', s1) →
    ∃ L', env' = L' ++ P ∧ L'.map Prod.fst = L.map Prod.fst
  | [], L, env', s, s1, _, h => by cases h; exact ⟨L, rfl, rfl⟩
  | (n, v) :: kvs, L, env', s, s1, hn, h => by
    rw [List.foldlM_cons] at h
    obtain ⟨e1, s2, h1, h⟩ := runM_bind_ok_inv h
    unfold assignVar at h1
    by_cases ha : (L ++ P).any (·.1 == n) = true
    · simp only [ha, Bool.not_true, Bool.false_eq_true, ite_false] at h1
      cases h1
      have hnL : n ∈ L.map Prod.fst := by
        obtain ⟨x, hx, hxn⟩ := List.any_eq_true.mp ha
        have hxn' : x.1 = n := by simpa using hxn
        rcases List.mem_append.mp hx with hx | hx
        · have hm : x.1 ∈ L.map Prod.fst := List.mem_map_of_mem hx
          rwa [hxn'] at hm
        · have hm : x.1 ∈ P.map Prod.fst := List.mem_map_of_mem hx
          rw [hP, hxn'] at hm
          exact absurd hm (hn (n, v) (by simp))
      rw [go_append_in n v L P hnL] at h
      obtain ⟨L', he, hk⟩ := assign_locals hP kvs (assignVar.go n v L) env' _ s1
        (fun x hx => hn x (by simp [hx])) h
      exact ⟨L', he, by rw [hk, go_keys]⟩
    · simp only [Bool.not_eq_true] at ha
      simp only [ha, Bool.not_false, ite_true] at h1
      cases h1

theorem mapM_pairs_names {q : Program} {d : Nat} {env : Env} :
    ∀ (ts : List (String × Expr)) (s s1 : EvalState) (vs : List (String × Val)),
    runM (ts.mapM (fun (x : String × Expr) => match x with | (n, e) => do pure (n, ← evalExprD d env e))) q s =
      .ok (vs, s1) → vs.map Prod.fst = ts.map Prod.fst
  | [], s, s1, vs, h => by cases h; rfl
  | (n, e) :: ts, s, s1, vs, h => by
    rw [mapM_cons_run] at h
    obtain ⟨⟨n', v⟩, s2, h1, h⟩ := runM_bind_ok_inv h
    obtain ⟨vs', s3, h2, h⟩ := runM_bind_ok_inv h
    rw [runM_pure] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    dsimp only at h1
    obtain ⟨v1, s4, h3, h4⟩ := runM_bind_ok_inv h1
    rw [runM_pure] at h4
    simp only [Except.ok.injEq, Prod.mk.injEq] at h4
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h4
    simp only [List.map_cons, mapM_pairs_names ts _ _ vs' h2]

/-- A statement the pass keeps (not an `if`, a `match` or a self call): it
does not `continue`; if it goes on, the parameters are as they were, and it
read what `readsS` says. -/
theorem kept_flow {f : Lean.Name} {params : List (String × Ty)} {R : List String} {d : Nat} {L P : Env}
    {st : Stmt} {s s1 : EvalState} {fl : Flow}
    (hP : P.map Prod.fst = params.map Prod.fst) (hL : Loc (params.map Prod.fst) L)
    (hb : bindsOkS (params.map Prod.fst) st = true) (hok : stmtOk f params R st = true)
    (hnot : ∀ c t e, st ≠ .if_ c t e) (hnotm : ∀ sc ty arms dd, st ≠ .match_ sc ty arms dd)
    (h : runM (execStmtD d (L ++ P) st) q s = .ok (fl, s1)) :
    (∀ e, fl ≠ .cont e) ∧ ∀ e, fl = .next e →
      (∃ L', e = L' ++ P ∧ Loc (params.map Prod.fst) L') ∧ ∀ x ∈ readsS st, (L ++ P).lookup x ≠ some .undef := by
  cases d with
  | zero => cases h
  | succ d =>
  cases st with
  | let_ n ty x =>
    have e : execStmtD (d + 1) (L ++ P) (.let_ n ty x) = (do
        tick
        pure (.next ((n, coerce ty (← evalExprD d (L ++ P) x)) :: (L ++ P)))) := rfl
    rw [e] at h
    obtain ⟨_, _, _, h⟩ := runM_bind_ok_inv h
    obtain ⟨v, s3, hx, h⟩ := runM_bind_ok_inv h
    cases h
    have hn : n ∉ params.map Prod.fst := by simpa [bindsOkS] using hb
    refine ⟨fun e he => (by cases he), fun e he => ?_⟩
    cases he
    refine ⟨⟨(n, coerce ty v) :: L, rfl, ?_⟩, ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hn
      · exact hL y hy
    · simp only [readsS]
      exact sv_ok d _ x _ _ _ hx
  | var_ n ty x =>
    have e : execStmtD (d + 1) (L ++ P) (.var_ n ty x) = (do
        tick
        pure (.next ((n, coerce ty (← evalExprD d (L ++ P) x)) :: (L ++ P)))) := rfl
    rw [e] at h
    obtain ⟨_, _, _, h⟩ := runM_bind_ok_inv h
    obtain ⟨v, s3, hx, h⟩ := runM_bind_ok_inv h
    cases h
    have hn : n ∉ params.map Prod.fst := by simpa [bindsOkS] using hb
    refine ⟨fun e he => (by cases he), fun e he => ?_⟩
    cases he
    refine ⟨⟨(n, coerce ty v) :: L, rfl, ?_⟩, ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hn
      · exact hL y hy
    · simp only [readsS]
      exact sv_ok d _ x _ _ _ hx
  | declare n ty =>
    have e : execStmtD (d + 1) (L ++ P) (.declare n ty) = (do
        tick
        pure (.next ((n, .undef) :: (L ++ P)))) := rfl
    rw [e] at h
    obtain ⟨_, _, _, h⟩ := runM_bind_ok_inv h
    cases h
    have hn : n ∉ params.map Prod.fst := by simpa [bindsOkS] using hb
    refine ⟨fun e he => (by cases he), fun e he => ?_⟩
    cases he
    refine ⟨⟨(n, .undef) :: L, rfl, ?_⟩, fun x hx => by simp [readsS] at hx⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hn
    · exact hL y hy
  | assign ts =>
    have e : execStmtD (d + 1) (L ++ P) (.assign ts) = (do
        tick
        let vs ← ts.mapM fun (n, e) => do pure (n, ← evalExprD d (L ++ P) e)
        let env' ← vs.foldlM (fun env (n, v) => assignVar env n v) (L ++ P)
        pure (.next env')) := rfl
    rw [e] at h
    obtain ⟨_, _, _, h⟩ := runM_bind_ok_inv h
    obtain ⟨vs, s3, hvs, h⟩ := runM_bind_ok_inv h
    obtain ⟨env', s4, hf, h⟩ := runM_bind_ok_inv h
    cases h
    refine ⟨fun e he => (by cases he), fun e he => ?_⟩
    cases he
    have hnames := mapM_pairs_names ts _ _ vs hvs
    have hts : ∀ x ∈ ts, x.1 ∉ params.map Prod.fst := by
      have hall : ts.all (fun x => !(params.map (·.1)).contains x.1) = true := by simpa only [stmtOk] using hok
      intro x hx
      have := List.all_eq_true.mp hall x hx
      simpa using this
    have hkv : ∀ x ∈ vs, x.1 ∉ params.map Prod.fst := by
      intro x hx
      have hm : x.1 ∈ ts.map Prod.fst := by rw [← hnames]; exact List.mem_map_of_mem hx
      obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hm
      rw [← hyx]
      exact hts y hy
    obtain ⟨L', he', hk⟩ := assign_locals hP vs L env' _ _ hkv hf
    refine ⟨⟨L', he', loc_of_keys hL hk⟩, fun x hx => ?_⟩
    simp only [readsS] at hx
    obtain ⟨y, hy, hxy⟩ := mem_svF hx
    obtain ⟨s', w, s'', hy'⟩ := mapM_ok_mem ts hvs y hy
    obtain ⟨n, a⟩ := y
    dsimp only at hy'
    obtain ⟨w1, s5, h5, _⟩ := runM_bind_ok_inv hy'
    exact sv_ok d _ a _ _ _ h5 x hxy
  | match_ sc ty arms dd => exact absurd rfl (hnotm sc ty arms dd)
  | if_ c t e => exact absurd rfl (hnot c t e)
  | loop b =>
    have e : execStmtD (d + 1) (L ++ P) (.loop b) = runLoopD d (L ++ P) b := rfl
    rw [e] at h
    obtain ⟨v, rfl⟩ := runLoop_ret d _ b s s1 fl h
    exact ⟨fun e he => (by cases he), fun e he => by cases he⟩
  | continue_ => simp [stmtOk] at hok
  | return_ x =>
    have e : execStmtD (d + 1) (L ++ P) (.return_ x) = (do pure (.ret (← evalExprD d (L ++ P) x))) := rfl
    rw [e] at h
    obtain ⟨v, _, _, h⟩ := runM_bind_ok_inv h
    cases h
    exact ⟨fun e he => (by cases he), fun e he => by cases he⟩
  | unreachable_ => cases h

/-- The pieces of the plain environment. -/
theorem params_keys {params : List (String × Ty)} {vs : List Val} (hfx : Fixed params vs) :
    ((params.map Prod.fst).zip vs).map Prod.fst = params.map Prod.fst :=
  List.map_fst_zip (by simp [hfx.1])

theorem params_len {params : List (String × Ty)} {vs : List Val} (hfx : Fixed params vs) :
    ((params.map Prod.fst).zip vs).length = (params.map Prod.fst).length := by
  simp [hfx.1]

/-- A run of a block that is two blocks one after the other. -/
theorem block_append_inv {q : Program} (c : List Stmt) : ∀ (a : List Stmt) (k : Nat) (env : Env)
    (s s1 : EvalState) (fl : Flow), runM (execBlockD k env (a ++ c)) q s = .ok (fl, s1) →
    (∃ e s', runM (execBlockD k env a) q s = .ok (.next e, s') ∧
      runM (execBlockD (k - a.length) e c) q s' = .ok (fl, s1)) ∨
    ((∀ e, fl ≠ .next e) ∧ runM (execBlockD k env a) q s = .ok (fl, s1))
  | [], k, env, s, s1, fl, h => Or.inl ⟨env, s, by rw [execBlock_nil]; rfl, by simpa using h⟩
  | x :: a, k, env, s, s1, fl, h => by
    cases k with
    | zero => rw [List.cons_append, execBlock_zero_cons] at h; cases h
    | succ k =>
      rw [List.cons_append, execBlock_cons] at h
      obtain ⟨fl1, s2, h1, h⟩ := runM_bind_ok_inv h
      cases fl1 with
      | next e1 =>
        rcases block_append_inv c a k e1 s2 s1 fl h with ⟨e, s', ha, hc⟩ | ⟨hne, ha⟩
        · left
          refine ⟨e, s', ?_, by simpa [Nat.add_sub_add_right] using hc⟩
          rw [execBlock_cons, runM_bind_ok _ _ q s _ s2 h1]
          exact ha
        · right
          refine ⟨hne, ?_⟩
          rw [execBlock_cons, runM_bind_ok _ _ q s _ s2 h1]
          exact ha
      | ret v =>
        rw [runM_pure] at h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        right
        refine ⟨fun e h => (by cases h), ?_⟩
        rw [execBlock_cons, runM_bind_ok _ _ q s _ s2 h1]
        rfl
      | cont e =>
        rw [runM_pure] at h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        right
        refine ⟨fun e h => (by cases h), ?_⟩
        rw [execBlock_cons, runM_bind_ok _ _ q s _ s2 h1]
        rfl

theorem relAt_guard' {α : Type} {c : Prop} [Decidable c] {msg : String} {K K' : Nat → EvalM α} {n : Nat}
    (hK : ¬c → RelAt q p K K' n) :
    RelAt q p (fun j => if c then ((failWith msg : EvalM PUnit) >>= fun _ => K j)
        else ((pure PUnit.unit : EvalM PUnit) >>= fun _ => K j))
      (fun j => if c then ((failWith msg : EvalM PUnit) >>= fun _ => K' j)
        else ((pure PUnit.unit : EvalM PUnit) >>= fun _ => K' j)) n := by
  by_cases hc : c
  · intro d hd s v s1 h
    simp only [if_pos hc] at h
    obtain ⟨_, _, h1, _⟩ := runM_bind_ok_inv h
    cases h1
  · simp only [if_neg hc]
    exact relAt_bind (relAt_pure _ n) (fun _ => hK hc)

/-! ## The simulation -/

section Sim

variable (q p : Program) (dp : FnDecl) (B' : List Stmt)

/-- What a run of the loop's statements, in an iteration that started from
the parameters `vs` (from `s`, ending in `fl` at `s1`), is in the plain
program, run as `Y`: a `return` is a `return` (of a value with the same
`coerce` at the result type); a statement that goes on goes on, with the
parameters as they were; a jump (`continue` with new parameters `vs'`) is the
plain program's self call, which returns what the rest of the loop returns,
`kk` the depth the loop goes on at. -/
def Out (kk : Nat) (vs : List Val) (Y : Nat → EvalM Flow) (s : EvalState) : Flow → EvalState → Prop
  | .ret w, s1 => ∃ w', coerce dp.ret w' = coerce dp.ret w ∧ PRun p Y s (.ret w') s1
  | .next e, s1 => PRun p Y s (.next e) s1 ∧
      ∃ L, e = L ++ (dp.params.map Prod.fst).zip vs ∧ Loc (dp.params.map Prod.fst) L
  | .cont e, s1 => ∃ L vs', e = L ++ (dp.params.map Prod.fst).zip vs' ∧ Loc (dp.params.map Prod.fst) L ∧
      Fixed dp.params vs' ∧
      ∀ w s3, runM (runLoopD kk ((dp.params.map Prod.fst).zip vs') B') q s1 = .ok (.ret w, s3) →
        ∃ w', coerce dp.ret w' = coerce dp.ret w ∧ PRun p Y s (.ret w') s3

/-- The loop, at depth `kk`, returns what the plain body returns. -/
def LG (kk : Nat) : Prop :=
  ∀ (vs : List Val) (s s1 : EvalState) (w : Val), Fixed dp.params vs →
    runM (runLoopD kk ((dp.params.map Prod.fst).zip vs) B') q s = .ok (.ret w, s1) →
    ∃ w', coerce dp.ret w' = coerce dp.ret w ∧
      PRun p (fun D => execBlockD D ((dp.params.map Prod.fst).zip vs) dp.body) s (.ret w') s1

/-- A block of the loop's body, at depth `k`. -/
def BC (kk k : Nat) : Prop :=
  ∀ (b b' : List Stmt) (L : Env) (vs : List Val) (R : List String) (s s1 : EvalState) (fl : Flow),
    TailLoop.block dp.name (dp.params.map Prod.fst) b = some b' →
    bindsOkB (dp.params.map Prod.fst) b = true → stepOk dp.name dp.params R b = true →
    Loc (dp.params.map Prod.fst) L → Fixed dp.params vs → RInv ((dp.params.map Prod.fst).zip vs) R →
    runM (execBlockD k (L ++ (dp.params.map Prod.fst).zip vs) b') q s = .ok (fl, s1) →
    Out q p dp B' kk vs (fun D => execBlockD D (L ++ (dp.params.map Prod.fst).zip vs) b) s fl s1

/-- A statement and what the pass made of it, at depth `k`. -/
def SC (kk k : Nat) : Prop :=
  ∀ (st : Stmt) (a : List Stmt) (L : Env) (vs : List Val) (R : List String) (s s1 : EvalState) (fl : Flow),
    TailLoop.stmt dp.name (dp.params.map Prod.fst) st = some a →
    bindsOkS (dp.params.map Prod.fst) st = true → stmtOk dp.name dp.params R st = true →
    Loc (dp.params.map Prod.fst) L → Fixed dp.params vs → RInv ((dp.params.map Prod.fst).zip vs) R →
    runM (execBlockD k (L ++ (dp.params.map Prod.fst).zip vs) a) q s = .ok (fl, s1) →
    Out q p dp B' kk vs (fun D => execStmtD D (L ++ (dp.params.map Prod.fst).zip vs) st) s fl s1 ∧
    (∀ e, fl = .next e → RInv ((dp.params.map Prod.fst).zip vs) (R ++ readsS st))

variable {q p dp B'}

theorem prun_seq {env e : Env} {st : Stmt} {rest : List Stmt} {s s' s1 : EvalState} {r : Flow}
    (h1 : PRun p (fun D => execStmtD D env st) s (.next e) s')
    (h2 : PRun p (fun D => execBlockD D e rest) s' r s1) :
    PRun p (fun D => execBlockD D env (st :: rest)) s r s1 := by
  refine prun_depth 1 (fun D => execBlock_cons D env st rest) (prun_bind h1 ?_)
  exact h2

theorem prun_ret_stop {env : Env} {st : Stmt} {rest : List Stmt} {s s1 : EvalState} {w : Val}
    (h : PRun p (fun D => execStmtD D env st) s (.ret w) s1) :
    PRun p (fun D => execBlockD D env (st :: rest)) s (.ret w) s1 :=
  prun_depth 1 (fun D => execBlock_cons D env st rest) (prun_bind h (prun_pure _ _))

theorem out_seq {kk : Nat} {vs : List Val} {env e : Env} {st : Stmt} {rest : List Stmt}
    {s s' s1 : EvalState} {fl : Flow}
    (h1 : PRun p (fun D => execStmtD D env st) s (.next e) s')
    (h2 : Out q p dp B' kk vs (fun D => execBlockD D e rest) s' fl s1) :
    Out q p dp B' kk vs (fun D => execBlockD D env (st :: rest)) s fl s1 := by
  cases fl with
  | ret w =>
    dsimp only [Out] at h2 ⊢
    obtain ⟨w', hco, hp⟩ := h2
    exact ⟨w', hco, prun_seq h1 hp⟩
  | next e2 =>
    dsimp only [Out] at h2 ⊢
    obtain ⟨hp, hsh⟩ := h2
    exact ⟨prun_seq h1 hp, hsh⟩
  | cont e2 =>
    dsimp only [Out] at h2 ⊢
    obtain ⟨L, vs', he, hL, hfx, hk⟩ := h2
    refine ⟨L, vs', he, hL, hfx, fun w s3 hl => ?_⟩
    obtain ⟨w', hco, hp⟩ := hk w s3 hl
    exact ⟨w', hco, prun_seq h1 hp⟩

theorem out_stop {kk : Nat} {vs : List Val} {env : Env} {st : Stmt} {rest : List Stmt}
    {s s1 : EvalState} {fl : Flow} (hne : ∀ e, fl ≠ .next e)
    (h : Out q p dp B' kk vs (fun D => execStmtD D env st) s fl s1) :
    Out q p dp B' kk vs (fun D => execBlockD D env (st :: rest)) s fl s1 := by
  cases fl with
  | ret w =>
    dsimp only [Out] at h ⊢
    obtain ⟨w', hco, hp⟩ := h
    exact ⟨w', hco, prun_ret_stop hp⟩
  | next e => exact absurd rfl (hne e)
  | cont e =>
    dsimp only [Out] at h ⊢
    obtain ⟨L, vs', he, hL, hfx, hk⟩ := h
    refine ⟨L, vs', he, hL, hfx, fun w s3 hl => ?_⟩
    obtain ⟨w', hco, hp⟩ := hk w s3 hl
    exact ⟨w', hco, prun_ret_stop hp⟩

theorem prun_scoped {env inner : Env} {bb : List Stmt} {sX s1 : EvalState} (r : Flow)
    (h : PRun p (fun D => execBlockD D inner bb) sX r s1) :
    PRun p (fun D => scopedBlockD D env inner bb) sX (trimF env r) s1 := by
  cases r <;> exact prun_depth 1 (fun D => rfl) (prun_bind h (prun_pure _ _))

/-- A branch: its block, in a scope, after steps that take the plain
statement from `s` to `sX` as they take the loop's. -/
theorem out_branch {kk : Nat} {vs : List Val} {L : Env} {inner : Env} {bb : List Stmt}
    {Y : Nat → EvalM Flow} {s sX s1 : EvalState} {fl0 : Flow} (hfx : Fixed dp.params vs)
    (hT : ∃ c0 m0 D1, ∀ K D, D1 ≤ D → runM (Y (D + 1)) p (shiftS s (K + c0)) =
      runM (scopedBlockD D (L ++ (dp.params.map Prod.fst).zip vs) inner bb) p (shiftS sX (K + m0)))
    (h : Out q p dp B' kk vs (fun D => execBlockD D inner bb) sX fl0 s1) :
    Out q p dp B' kk vs Y s (trimF (L ++ (dp.params.map Prod.fst).zip vs) fl0) s1 := by
  have hlen : (dp.params.map Prod.fst).length ≤ (L ++ (dp.params.map Prod.fst).zip vs).length := by
    rw [List.length_append, params_len hfx]; omega
  cases fl0 with
  | ret w =>
    dsimp only [Out] at h
    obtain ⟨w', hco, hp⟩ := h
    exact ⟨w', hco, prun_transport hT (prun_scoped (.ret w') hp)⟩
  | next e0 =>
    dsimp only [Out] at h
    obtain ⟨hp, L0, rfl, hL0⟩ := h
    obtain ⟨L', hL'e, hL'⟩ := drop_locals hL0 (params_keys hfx) hlen
    refine ⟨prun_transport hT (prun_scoped (.next _) hp), L', ?_, hL'⟩
    exact hL'e
  | cont e0 =>
    dsimp only [Out] at h
    obtain ⟨L0, vs', rfl, hL0, hfx', hk⟩ := h
    obtain ⟨L', hL'e, hL'⟩ := drop_locals hL0 (params_keys hfx') hlen
    refine ⟨L', vs', hL'e, hL', hfx', fun w s3 hl => ?_⟩
    obtain ⟨w', hco, hp⟩ := hk w s3 hl
    exact ⟨w', hco, prun_transport hT (prun_scoped (.ret w') hp)⟩


/-! ### The steps -/

/-- The jump: the plain program's self call, whose body runs the rest of the loop. -/
theorem jump_out {n kk k : Nat} (hInv : Rel.Inv q p n) (hk : k ≤ n) (hp : p.fns[dp.name]? = some dp)
    (hnd : (dp.params.map Prod.fst).Nodup) (hLG : LG q p dp B' kk)
    {as : List Expr} {L : Env} {vs : List Val} {R : List String} {s s1 : EvalState} {fl : Flow}
    (hl : as.length = (dp.params.map Prod.fst).length) (hok : argsOk dp.params R as = true)
    (hL : Loc (dp.params.map Prod.fst) L) (hfx : Fixed dp.params vs)
    (hR : RInv ((dp.params.map Prod.fst).zip vs) R)
    (h : runM (execBlockD k (L ++ (dp.params.map Prod.fst).zip vs)
      (TailLoop.jump (dp.params.map Prod.fst) as)) q s = .ok (fl, s1)) :
    Out q p dp B' kk vs (fun D => execStmtD D (L ++ (dp.params.map Prod.fst).zip vs)
      (.return_ (.call dp.name as))) s fl s1 := by
  have hP := params_keys hfx
  -- the loop's run: the kept arguments, then the assignment, then `continue`
  have hq : ∃ d j sT kvs sA env', d < k ∧ s = shiftS sT j ∧
      runM ((((dp.params.map Prod.fst).zip as).filter TailLoop.keepArg).mapM
        (fun (x : String × Expr) => match x with
          | (n, e) => do pure (n, ← evalExprD d (L ++ (dp.params.map Prod.fst).zip vs) e))) q sT =
        .ok (kvs, sA) ∧
      runM (kvs.foldlM (fun env (x : String × Val) => match x with | (n, v) => assignVar env n v)
        (L ++ (dp.params.map Prod.fst).zip vs)) q sA = .ok (env', s1) ∧ fl = .cont env' := by
    simp only [TailLoop.jump] at h
    by_cases he : (((dp.params.map Prod.fst).zip as).filter TailLoop.keepArg).isEmpty = true
    · rw [if_pos he, List.nil_append] at h
      obtain ⟨k1, rfl, h1⟩ := single_inv h
      cases k1 with
      | zero => cases h1
      | succ k2 =>
        have e : execStmtD (k2 + 1) (L ++ (dp.params.map Prod.fst).zip vs) .continue_ =
            pure (.cont (L ++ (dp.params.map Prod.fst).zip vs)) := rfl
        rw [e, runM_pure] at h1
        simp only [Except.ok.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        refine ⟨k2, 0, s, [], s, _, by omega, (shiftS_zero' s).symm, ?_, rfl, rfl⟩
        rw [List.isEmpty_iff.mp he]
        rfl
    · rw [if_neg he, List.singleton_append] at h
      cases k with
      | zero => rw [execBlock_zero_cons] at h; cases h
      | succ k1 =>
        rw [execBlock_cons] at h
        obtain ⟨fl1, s2, h1, h⟩ := runM_bind_ok_inv h
        cases k1 with
        | zero => cases h1
        | succ k2 =>
          have e : execStmtD (k2 + 1) (L ++ (dp.params.map Prod.fst).zip vs)
              (.assign (((dp.params.map Prod.fst).zip as).filter TailLoop.keepArg)) = (do
              tick
              let kv ← (((dp.params.map Prod.fst).zip as).filter TailLoop.keepArg).mapM fun (n, e) => do
                pure (n, ← evalExprD k2 (L ++ (dp.params.map Prod.fst).zip vs) e)
              let env' ← kv.foldlM (fun env (n, v) => assignVar env n v) (L ++ (dp.params.map Prod.fst).zip vs)
              pure (.next env')) := rfl
          rw [e] at h1
          obtain ⟨_, sT, hT1, h1⟩ := runM_bind_ok_inv h1
          obtain ⟨kvs, sA, hm, h1⟩ := runM_bind_ok_inv h1
          obtain ⟨env', sF, hf, h1⟩ := runM_bind_ok_inv h1
          rw [runM_pure] at h1
          simp only [Except.ok.injEq, Prod.mk.injEq] at h1
          obtain ⟨rfl, rfl⟩ := h1
          change runM (execBlockD (k2 + 1) env' [.continue_]) q _ = _ at h
          obtain ⟨k3, _, h2⟩ := single_inv h
          cases k3 with
          | zero => cases h2
          | succ k4 =>
            have e2 : execStmtD (k4 + 1) env' .continue_ = pure (.cont env') := rfl
            rw [e2, runM_pure] at h2
            simp only [Except.ok.injEq, Prod.mk.injEq] at h2
            obtain ⟨rfl, rfl⟩ := h2
            exact ⟨k2, 1, sT, kvs, sA, env', by omega, tick_state hT1, hm, hf, rfl⟩
  obtain ⟨d, j, sT, kvs, sA, env', hd, hs, hm, hf, rfl⟩ := hq
  -- the plain program's arguments
  have hE : ∀ a, Rel q p (evalExprD d (L ++ (dp.params.map Prod.fst).zip vs) a)
      (fun D => evalExprD D (L ++ (dp.params.map Prod.fst).zip vs) a) :=
    fun a => hInv.1.1 _ a d (by omega)
  have hRp : ∀ x ∈ dp.params, x.1 ∈ R → (L ++ (dp.params.map Prod.fst).zip vs).lookup x.1 ≠ some .undef := by
    intro x hx hxR
    rw [lookup_append_out L _ (not_in_locals hL (List.mem_map_of_mem hx))]
    exact hR x.1 hxR
  have hWp : ∀ x ∈ dp.params, ∃ w, (L ++ (dp.params.map Prod.fst).zip vs).lookup x.1 = some w ∧
      coerce x.2 w = w := by
    intro x hx
    rw [lookup_append_out L _ (not_in_locals hL (List.mem_map_of_mem hx))]
    exact lookup_params dp.params vs hfx hnd x hx
  have hl' : dp.params.length = as.length := by simp at hl; omega
  obtain ⟨vs', hvl, hkv, hdrop, hfx', hpr⟩ := args_rel hE dp.params as sT sA kvs hl' hok hRp hWp hm
  -- the loop's new parameters
  have hkeptIn : ∀ x ∈ kvs, x.1 ∈ dp.params.map Prod.fst := by
    intro x hx
    rw [hkv] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact (List.of_mem_zip (List.of_mem_zip (List.mem_filter.mp hy).1).1).1
  have hrunF := foldlM_assign_run q sA kvs (L ++ (dp.params.map Prod.fst).zip vs)
    (fun x hx => by rw [List.map_append, hP]; exact List.mem_append_right _ (hkeptIn x hx))
  rw [hrunF] at hf
  simp only [Except.ok.injEq, Prod.mk.injEq] at hf
  obtain ⟨rfl, rfl⟩ := hf
  have hLk : ∀ m ∈ L.map Prod.fst, m ∉ dp.params.map Prod.fst := fun m hm hmp => not_in_locals hL hmp hm
  have hdropP : ∀ x ∈ ((dp.params.map Prod.fst).zip as).zip vs', TailLoop.keepArg x.1 = false →
      ((dp.params.map Prod.fst).zip vs).lookup x.1.1 = some x.2 := by
    intro x hx hk
    have hin : x.1.1 ∈ dp.params.map Prod.fst := (List.of_mem_zip (List.of_mem_zip hx).1).1
    rw [← lookup_append_out L _ (not_in_locals hL hin)]
    exact hdrop x hx hk
  have hfin : kvs.foldl (fun E x => assignVar.go x.1 x.2 E) (L ++ (dp.params.map Prod.fst).zip vs) =
      L ++ (dp.params.map Prod.fst).zip vs' := by
    rw [foldl_go_append L hLk kvs _ hkeptIn, hkv,
      jump_env _ as vs' _ hP hnd (by simp; omega) hvl hdropP]
  -- the plain program's call
  dsimp only [Out]
  refine ⟨L, vs', hfin, hL, hfx', fun w s3 hloop => ?_⟩
  obtain ⟨w', hco, hbody⟩ := hLG vs' _ s3 w hfx' hloop
  refine ⟨coerce dp.ret w', by rw [coerce_idem, hco], ?_⟩
  obtain ⟨c, m, D0, hc⟩ := call_prun hfx' hbody
  refine prun_depth 1 (Z := fun D => evalExprD D (L ++ (dp.params.map Prod.fst).zip vs) (.call dp.name as) >>=
    fun v => pure (Flow.ret v)) (fun D => rfl) (prun_bind ?_ (prun_pure _ _))
  refine prun_depth 1 (Z := fun D => as.mapM (evalExprD D (L ++ (dp.params.map Prod.fst).zip vs)) >>= fun vs =>
    (read >>= fun p' => match p'.fns[dp.name]? with
      | some dec => callFnD D dec vs
      | none => refuse s!"call of {dp.name.toString}" "no function of that name in the program"))
    (fun D => rfl) (prun_bind (prun_unshift hs hpr) ?_)
  exact ⟨c, m, D0, fun K D hD => by
    rw [runM_bind_ok _ _ p _ p _ rfl]
    simp only [hp]
    exact hc K D hD⟩

theorem sc_step {n kk k : Nat} (hInv : Rel.Inv q p n) (hk : k ≤ n) (hp : p.fns[dp.name]? = some dp)
    (hnd : (dp.params.map Prod.fst).Nodup) (hLG : LG q p dp B' kk)
    (IH : ∀ j < k, BC q p dp B' kk j) : SC q p dp B' kk k := by
  intro st a L vs R s s1 fl hT hb hok hL hfx hR h
  have hP := params_keys hfx
  by_cases hif : ∃ c t e, st = .if_ c t e
  · obtain ⟨c, t, e, rfl⟩ := hif
    unfold TailLoop.stmt at hT
    split at hT
    · cases hT
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hT
    obtain ⟨t', ht, e', he, rfl⟩ := hT
    simp only [bindsOkS, Bool.and_eq_true] at hb
    simp only [stmtOk, Bool.and_eq_true] at hok
    obtain ⟨k1, rfl, h1⟩ := single_inv h
    cases k1 with
    | zero => cases h1
    | succ k2 =>
    have e1 : ∀ D b1 b2, execStmtD (D + 1) (L ++ (dp.params.map Prod.fst).zip vs) (.if_ c b1 b2) = (do
        tick
        match ← evalExprD D (L ++ (dp.params.map Prod.fst).zip vs) c with
        | .bool true => scopedBlockD D (L ++ (dp.params.map Prod.fst).zip vs) (L ++ (dp.params.map Prod.fst).zip vs) b1
        | .bool false => scopedBlockD D (L ++ (dp.params.map Prod.fst).zip vs) (L ++ (dp.params.map Prod.fst).zip vs) b2
        | v => failWith s!"an if on {v.describe}") := fun _ _ _ => rfl
    rw [e1] at h1
    obtain ⟨_, sT, hT1, h1⟩ := runM_bind_ok_inv h1
    obtain ⟨cv, sC, hc, h1⟩ := runM_bind_ok_inv h1
    have hsT := tick_state hT1
    have hRc : RInv _ (R ++ sv c) := rinv_append hR (rinv_of_env hL hP (sv_ok k2 _ c sT sC cv hc))
    obtain ⟨c1, m1, D1, hpc⟩ := prun_of_rel (hInv.1.1 _ c k2 (by omega)) hc
    cases cv with
    | bool bv =>
      cases bv with
      | true =>
        obtain ⟨k3, fl0, rfl, h0, rfl⟩ := scoped_inv h1
        have ho := IH k3 (by omega) t t' L vs (R ++ sv c) sC s1 fl0 ht hb.1 hok.1 hL hfx hRc h0
        refine ⟨out_branch hfx ⟨c1, m1, D1, fun K D hD => ?_⟩ ho, fun e0 _ => by simpa [readsS] using hRc⟩
        show runM (execStmtD (D + 1) _ (.if_ c t e)) p _ = _
        rw [e1, hsT, shiftS_add', show 1 + (K + c1) = (K + c1) + 1 by omega,
          runM_bind_ok _ _ p _ () _ (tick_shift p sT (K + c1)), runM_bind_ok _ _ p _ _ _ (hpc K D hD)]
      | false =>
        obtain ⟨k3, fl0, rfl, h0, rfl⟩ := scoped_inv h1
        have ho := IH k3 (by omega) e e' L vs (R ++ sv c) sC s1 fl0 he hb.2 hok.2 hL hfx hRc h0
        refine ⟨out_branch hfx ⟨c1, m1, D1, fun K D hD => ?_⟩ ho, fun e0 _ => by simpa [readsS] using hRc⟩
        show runM (execStmtD (D + 1) _ (.if_ c t e)) p _ = _
        rw [e1, hsT, shiftS_add', show 1 + (K + c1) = (K + c1) + 1 by omega,
          runM_bind_ok _ _ p _ () _ (tick_shift p sT (K + c1)), runM_bind_ok _ _ p _ _ _ (hpc K D hD)]
    | _ => cases h1
  by_cases hm : ∃ sc ty arms dd, st = .match_ sc ty arms dd
  · obtain ⟨sc, ty, arms, dd, rfl⟩ := hm
    have hT' : ∃ arms' dd', TailLoop.armsOf dp.name (dp.params.map Prod.fst) arms = some arms' ∧
        (∀ b, dd = some b → ∃ b', dd' = some b' ∧ TailLoop.block dp.name (dp.params.map Prod.fst) b = some b') ∧
        (dd = none → dd' = none) ∧ a = [.match_ sc ty arms' dd'] := by
      unfold TailLoop.stmt at hT
      split at hT
      · cases hT
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at hT
      obtain ⟨arms', ha, hT⟩ := hT
      cases dd with
      | none =>
        try simp only [Option.some.injEq] at hT
        refine ⟨arms', none, ha, ?_, fun _ => rfl, hT.symm⟩
        intro b h; cases h
      | some b =>
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hT
        obtain ⟨b', hb', hT⟩ := hT
        refine ⟨arms', some b', ha, ?_, fun h => (by cases h), hT.symm⟩
        intro b0 h; cases h; exact ⟨b', rfl, hb'⟩
    obtain ⟨arms', dd', ha, hdd, hdn, rfl⟩ := hT'
    obtain ⟨hba, hbd⟩ := bindsOkS_match hb
    have hokm : armsOk dp.name dp.params (R ++ sv sc) arms = true ∧
        ∀ b, dd = some b → stepOk dp.name dp.params (R ++ sv sc) b = true := by
      cases dd <;> simp_all [stmtOk]
    obtain ⟨k1, rfl, h1⟩ := single_inv h
    cases k1 with
    | zero => cases h1
    | succ k2 =>
    rw [match_eq] at h1
    unfold matchRun at h1
    obtain ⟨_, sT, hT1, hA⟩ := runM_bind_ok_inv h1
    obtain ⟨sv0, sS, hsc, hB2⟩ := runM_bind_ok_inv hA
    obtain ⟨⟨c, fs⟩, sK, hctor, hC⟩ := runM_bind_ok_inv hB2
    dsimp only at hC
    clear h1 hA hB2
    have hsK : sK = sS := ctorOf_state hctor
    subst hsK
    have hsT := tick_state hT1
    have hRc : RInv _ (R ++ sv sc) := rinv_append hR (rinv_of_env hL hP (sv_ok k2 _ sc sT _ sv0 hsc))
    obtain ⟨c1, m1, D1, hpc⟩ := prun_of_rel (hInv.1.1 _ sc k2 (by omega)) hsc
    have pre : ∀ K D, D1 ≤ D → runM (execStmtD (D + 1) (L ++ (dp.params.map Prod.fst).zip vs)
        (.match_ sc ty arms dd)) p (shiftS s (K + c1)) =
        runM (match arms.find? (fun | .mk ctor _ _ => ctor == c) with
          | some (.mk _ binds body) => do
            let env' ← binds.foldlM (init := L ++ (dp.params.map Prod.fst).zip vs) fun env (f, l) =>
              match fs.lookup f with
              | some v => pure ((l, v) :: env)
              | none => failWith s!"a match on {c} binds {f}, which it does not have"
            scopedBlockD D (L ++ (dp.params.map Prod.fst).zip vs) env' body
          | none =>
            match (generalizing := false) dd with
            | some b => scopedBlockD D (L ++ (dp.params.map Prod.fst).zip vs) (L ++ (dp.params.map Prod.fst).zip vs) b
            | none => failWith s!"no arm of the match matches {c}") p (shiftS sK (K + m1)) := by
      intro K D hD
      rw [match_eq]
      unfold matchRun
      rw [hsT, shiftS_add', show 1 + (K + c1) = (K + c1) + 1 by omega,
        runM_bind_ok _ _ p _ () _ (tick_shift p sT (K + c1)), runM_bind_ok _ _ p _ sv0 _ (hpc K D hD)]
      have hct : runM (ctorOf sv0) p (shiftS sK (K + m1)) = .ok ((c, fs), shiftS sK (K + m1)) := by
        rw [← pi_ctorOf (q := q) sv0 (shiftS sK (K + m1))]
        exact equiv_run equiv_ctorOf hctor (K + m1)
      rw [runM_bind_ok _ _ p _ _ _ hct]
      rfl
    obtain ⟨hnone, hsome⟩ := armsOf_find dp.name _ c arms arms' ha hba
    revert hC
    cases hf : arms.find? (fun | .mk ctor _ _ => ctor == c) with
    | some arm =>
      intro h1
      obtain ⟨c', bs, body⟩ := arm
      obtain ⟨body', hf', hbody, hbo, hbs⟩ := hsome c' bs body hf
      rw [hf'] at h1
      dsimp only at h1
      obtain ⟨env', sF, hfold, h2⟩ := runM_bind_ok_inv h1
      obtain ⟨hsF, Lb, rfl, hLb⟩ := binds_state c fs bs _ env' _ sF hfold
      rw [hsF] at h2 hfold
      obtain ⟨k3, fl0, rfl, h0, rfl⟩ := scoped_inv h2
      have hLb' : Loc (dp.params.map Prod.fst) Lb := by
        intro x hx
        obtain ⟨y, hy, hxy⟩ := hLb x hx
        have := List.all_eq_true.mp hbs y hy
        rw [hxy]
        simpa using this
      have ho := IH k3 (by omega) body body' (Lb ++ L) vs (R ++ sv sc) _ s1 fl0 hbody hbo
        (armsOk_find hf hokm.1) (loc_append hLb' hL) hfx hRc (by rw [List.append_assoc]; exact h0)
      rw [List.append_assoc] at ho
      refine ⟨out_branch hfx ⟨c1, m1, D1, fun K D hD => ?_⟩ ho, fun e0 _ => by simpa [readsS] using hRc⟩
      show runM (execStmtD (D + 1) _ _) p _ = _
      rw [pre K D hD, hf]
      dsimp only
      have hb2 : runM (bs.foldlM (init := L ++ (dp.params.map Prod.fst).zip vs) fun env (f, l) =>
            match fs.lookup f with
            | some v => pure ((l, v) :: env)
            | none => failWith s!"a match on {c} binds {f}, which it does not have") p (shiftS sK (K + m1)) =
          .ok (Lb ++ (L ++ (dp.params.map Prod.fst).zip vs), shiftS sK (K + m1)) := by
        exact (pi_bindFields (q := q) c fs bs _ _).symm.trans (equiv_run (equiv_binds c fs bs _) hfold (K + m1))
      rw [runM_bind_ok _ _ p _ _ _ hb2]
    | none =>
      intro h1
      rw [hnone hf] at h1
      cases dd with
      | none => rw [hdn rfl] at h1; cases h1
      | some b =>
        obtain ⟨b', hb'eq, hb'⟩ := hdd b rfl
        subst hb'eq
        dsimp only at h1
        obtain ⟨k3, fl0, rfl, h0, rfl⟩ := scoped_inv h1
        have ho := IH k3 (by omega) b b' L vs (R ++ sv sc) _ s1 fl0 hb' (by simpa [Option.all] using hbd)
          (hokm.2 b rfl) hL hfx hRc h0
        refine ⟨out_branch hfx ⟨c1, m1, D1, fun K D hD => ?_⟩ ho, fun e0 _ => by simpa [readsS] using hRc⟩
        show runM (execStmtD (D + 1) _ _) p _ = _
        rw [pre K D hD, hf]
  by_cases hr : ∃ as, st = .return_ (.call dp.name as)
  · obtain ⟨as, rfl⟩ := hr
    have hT' : as.length = (dp.params.map Prod.fst).length ∧ a = TailLoop.jump (dp.params.map Prod.fst) as := by
      unfold TailLoop.stmt at hT
      split at hT
      · cases hT
      · rw [if_neg (by simp)] at hT
        split at hT
        · cases hT
        · rename_i hl
          cases hT
          exact ⟨by simpa using hl, rfl⟩
    obtain ⟨hl, rfl⟩ := hT'
    have hok' : argsOk dp.params R as = true := by simpa [stmtOk] using hok
    exact ⟨jump_out hInv hk hp hnd hLG hl hok' hL hfx hR h, fun e _ => by simpa [readsS] using hR⟩
  · have hka := stmt_kept hT (fun c t e he => hif ⟨c, t, e, he⟩)
      (fun sc ty arms dd he => hm ⟨sc, ty, arms, dd, he⟩) (fun as he => hr ⟨as, he⟩)
    subst hka
    obtain ⟨k1, rfl, h1⟩ := single_inv h
    obtain ⟨hnc, hnx⟩ := kept_flow hP hL hb hok (fun c t e he => hif ⟨c, t, e, he⟩)
      (fun sc ty arms dd he => hm ⟨sc, ty, arms, dd, he⟩) h1
    have hpr := prun_of_rel (hInv.1.2.2.2.2.2.2.1 _ st k1 (by omega)) h1
    cases fl with
    | ret w =>
      refine ⟨?_, fun e he => by cases he⟩
      dsimp only [Out]
      exact ⟨w, rfl, hpr⟩
    | next e =>
      obtain ⟨hsh, hrd⟩ := hnx e rfl
      refine ⟨?_, fun e' _ => rinv_append hR (rinv_of_env hL hP hrd)⟩
      dsimp only [Out]
      exact ⟨hpr, hsh⟩
    | cont e => exact absurd rfl (hnc e)

/-- A block, by its statements. -/
theorem bc_list {kk K : Nat} (hS : ∀ j ≤ K, SC q p dp B' kk j) : ∀ (b : List Stmt) (k : Nat), k ≤ K →
    ∀ (b' : List Stmt) (L : Env) (vs : List Val) (R : List String) (s s1 : EvalState) (fl : Flow),
    TailLoop.block dp.name (dp.params.map Prod.fst) b = some b' →
    bindsOkB (dp.params.map Prod.fst) b = true → stepOk dp.name dp.params R b = true →
    Loc (dp.params.map Prod.fst) L → Fixed dp.params vs → RInv ((dp.params.map Prod.fst).zip vs) R →
    runM (execBlockD k (L ++ (dp.params.map Prod.fst).zip vs) b') q s = .ok (fl, s1) →
    Out q p dp B' kk vs (fun D => execBlockD D (L ++ (dp.params.map Prod.fst).zip vs) b) s fl s1
  | [], k, _, b', L, vs, R, s, s1, fl, hT, _, _, hL, _, _, h => by
    simp only [TailLoop.block, Option.some.injEq] at hT
    subst hT
    rw [execBlock_nil, runM_pure] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    dsimp only [Out]
    exact ⟨⟨0, 0, 0, fun K D _ => by show runM (execBlockD D _ []) p _ = _; rw [execBlock_nil]; rfl⟩, L, rfl, hL⟩
  | st :: rest, k, hk, b', L, vs, R, s, s1, fl, hT, hb, hok, hL, hfx, hR, h => by
    simp only [TailLoop.block, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hT
    obtain ⟨a, ha, r', hr, rfl⟩ := hT
    simp only [bindsOkB, Bool.and_eq_true] at hb
    simp only [stepOk, Bool.and_eq_true] at hok
    rcases block_append_inv r' a k _ s s1 fl h with ⟨e, s', ha1, hr1⟩ | ⟨hne, ha1⟩
    · obtain ⟨ho, hRn⟩ := hS k hk st a L vs R s s' (.next e) ha hb.1 hok.1 hL hfx hR ha1
      dsimp only [Out] at ho
      obtain ⟨hp1, L', rfl, hL'⟩ := ho
      have ho2 := bc_list hS rest (k - a.length) (by omega) r' L' vs (R ++ readsS st) s' s1 fl hr hb.2 hok.2
        hL' hfx (hRn _ rfl) hr1
      exact out_seq hp1 ho2
    · obtain ⟨ho, _⟩ := hS k hk st a L vs R s s1 fl ha hb.1 hok.1 hL hfx hR ha1
      exact out_stop hne ho

theorem claims_step {n kk : Nat} (hInv : Rel.Inv q p n) (hp : p.fns[dp.name]? = some dp)
    (hnd : (dp.params.map Prod.fst).Nodup) (hLG : LG q p dp B' kk) (k : Nat) (hk : k ≤ n)
    (ih : ∀ j < k, BC q p dp B' kk j ∧ SC q p dp B' kk j) : BC q p dp B' kk k ∧ SC q p dp B' kk k := by
  have hS : SC q p dp B' kk k := sc_step hInv hk hp hnd hLG (fun j hj => (ih j hj).1)
  refine ⟨fun b => bc_list (K := k) (fun j hj => ?_) b k (Nat.le_refl k), hS⟩
  rcases Nat.lt_or_ge j k with h | h
  · exact (ih j h).2
  · have : j = k := by omega
    subst this
    exact hS

theorem claims {n kk : Nat} (hInv : Rel.Inv q p n) (hp : p.fns[dp.name]? = some dp)
    (hnd : (dp.params.map Prod.fst).Nodup) (hLG : LG q p dp B' kk) :
    ∀ K k, k ≤ K → k ≤ n → BC q p dp B' kk k ∧ SC q p dp B' kk k
  | 0, k, _, hkn => claims_step hInv hp hnd hLG k hkn (fun j hj => by omega)
  | K + 1, k, hk, hkn => claims_step hInv hp hnd hLG k hkn
      (fun j hj => claims hInv hp hnd hLG K j (by omega) (by omega))

/-- The loop returns what the plain body returns, at every depth up to `n`. -/
theorem lg_all {n : Nat} (hInv : Rel.Inv q p n) (hp : p.fns[dp.name]? = some dp)
    (hnd : (dp.params.map Prod.fst).Nodup)
    (hB : TailLoop.block dp.name (dp.params.map Prod.fst) dp.body = some B')
    (hbo : bindsOkB (dp.params.map Prod.fst) dp.body = true)
    (hstep : stepOk dp.name dp.params [] dp.body = true) (hex : exits B' = true) :
    ∀ kk, kk ≤ n → LG q p dp B' kk
  | 0, _ => fun vs s s1 w _ h => by cases h
  | kk + 1, hkk => by
    have IH := lg_all hInv hp hnd hB hbo hstep hex kk (by omega)
    have hC := claims hInv hp hnd IH
    intro vs s s1 w hfx h
    rw [runLoop_succ] at h
    obtain ⟨_, sT, hT1, h⟩ := runM_bind_ok_inv h
    obtain ⟨fl, s2, hsc, h⟩ := runM_bind_ok_inv h
    obtain ⟨kk', fl0, hkk', h0, rfl⟩ := scoped_inv hsc
    have hsT := tick_state hT1
    have ho := (hC kk' kk' (Nat.le_refl _) (by omega)).1 dp.body B' [] vs [] sT s2 fl0 hB hbo hstep (fun x hx => by cases hx)
      hfx (rinv_nil _) (by simpa using h0)
    simp only [List.nil_append] at ho
    cases fl0 with
    | next e0 => exact absurd h0 (fun h0 => exits_no_next kk' B' _ e0 sT s2 hex h0)
    | ret w0 =>
      change runM (pure (Flow.ret w0)) q s2 = _ at h
      rw [runM_pure] at h
      simp only [Except.ok.injEq, Prod.mk.injEq, Flow.ret.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      dsimp only [Out] at ho
      obtain ⟨w', hco, hp'⟩ := ho
      exact ⟨w', hco, prun_unshift hsT hp'⟩
    | cont e0 =>
      dsimp only [Out] at ho
      obtain ⟨L0, vs', rfl, hL0, hfx', hk⟩ := ho
      have hdrop : (L0 ++ (dp.params.map Prod.fst).zip vs').drop
          ((L0 ++ (dp.params.map Prod.fst).zip vs').length - ((dp.params.map Prod.fst).zip vs).length) =
          (dp.params.map Prod.fst).zip vs' := by
        rw [List.length_append, params_len hfx', params_len hfx, Nat.add_sub_cancel]
        exact List.drop_left
      change runM (runLoopD kk ((L0 ++ (dp.params.map Prod.fst).zip vs').drop
          ((L0 ++ (dp.params.map Prod.fst).zip vs').length - ((dp.params.map Prod.fst).zip vs).length)) B') q s2 = _ at h
      rw [hdrop] at h
      obtain ⟨w', hco, hp'⟩ := hk w s1 h
      exact ⟨w', hco, prun_unshift hsT hp'⟩

theorem body_rel {n : Nat} (hInv : Rel.Inv q p n) (hp : p.fns[dp.name]? = some dp)
    (hnd : (dp.params.map Prod.fst).Nodup)
    (hB : TailLoop.block dp.name (dp.params.map Prod.fst) dp.body = some B')
    (hbo : bindsOkB (dp.params.map Prod.fst) dp.body = true)
    (hstep : stepOk dp.name dp.params [] dp.body = true) (hex : exits B' = true)
    {vs : List Val} (hfx : Fixed dp.params vs) :
    RelAt q p (fun d => runBodyD d ((dp.params.map Prod.fst).zip vs) dp.ret [.loop B'])
      (fun d => runBodyD d ((dp.params.map Prod.fst).zip vs) dp.ret dp.body) n := by
  intro d hd s v s1 h
  cases d with
  | zero => cases h
  | succ d1 =>
  change runM (runBodyD (d1 + 1) _ _ _) q s = _ at h
  have e : runBodyD (d1 + 1) ((dp.params.map Prod.fst).zip vs) dp.ret [.loop B'] = (do
      match ← execBlockD d1 ((dp.params.map Prod.fst).zip vs) [.loop B'] with
      | .ret v => pure (coerce dp.ret v)
      | .next _ => failWith "a body ended without returning"
      | .cont _ => failWith "continue outside a loop") := rfl
  rw [e] at h
  obtain ⟨fl, s2, h1, h⟩ := runM_bind_ok_inv h
  obtain ⟨d2, rfl, h2⟩ := single_inv h1
  cases d2 with
  | zero => cases h2
  | succ d3 =>
  have e2 : execStmtD (d3 + 1) ((dp.params.map Prod.fst).zip vs) (.loop B') =
      runLoopD d3 ((dp.params.map Prod.fst).zip vs) B' := rfl
  rw [e2] at h2
  obtain ⟨w, rfl⟩ := runLoop_ret d3 _ B' s s2 fl h2
  change runM (pure (coerce dp.ret w)) q s2 = _ at h
  rw [runM_pure] at h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨w', hco, hp'⟩ := lg_all hInv hp hnd hB hbo hstep hex d3 (by omega) vs s s2 w hfx h2
  have := prun_depth 1 (Y := fun D => runBodyD D ((dp.params.map Prod.fst).zip vs) dp.ret dp.body)
    (Z := fun D => execBlockD D ((dp.params.map Prod.fst).zip vs) dp.body >>= fun fl => match fl with
      | .ret v => pure (coerce dp.ret v)
      | .next _ => failWith "a body ended without returning"
      | .cont _ => failWith "continue outside a loop") (fun D => rfl) (prun_bind hp' (prun_pure _ _))
  rw [hco] at this
  exact this

/-- **A call of the loop returns what a call of the plain function returns**,
one level up, whenever everything is related up to `n` (what `FnsOk` asks). -/
theorem loop_call_rel {n : Nat} (hInv : Rel.Inv q p n) (hp : p.fns[dp.name]? = some dp)
    (hnd : (dp.params.map Prod.fst).Nodup)
    (hB : TailLoop.block dp.name (dp.params.map Prod.fst) dp.body = some B')
    (hbo : bindsOkB (dp.params.map Prod.fst) dp.body = true)
    (hstep : stepOk dp.name dp.params [] dp.body = true) (hex : exits B' = true) (args : List Val) :
    RelAt q p (fun d => callFnD d { dp with body := [.loop B'] } args) (fun d => callFnD d dp args) (n + 1) := by
  refine relAt_succ_of (rel_depthExhausted _) ?_ (fun j => rfl) (fun j => rfl)
  simp only [callFnD]
  refine relAt_bind (relAt_tick n) (fun _ => ?_)
  refine relAt_guard' (fun hlen => ?_)
  have hl : dp.params.length = args.length := by simpa using hlen
  obtain ⟨vs, hfx, he⟩ := bind_fixed dp.params args hl
  rw [he]
  exact relAt_try_path (body_rel hInv hp hnd hB hbo hstep hex hfx) _

end Sim

/-! ## The program the backends print -/

theorem loopDecl_ok {dp dq : FnDecl} (h : loopDecl dp = .ok dq) :
    ∃ B', TailLoop.block dp.name (dp.params.map Prod.fst) dp.body = some B' ∧
      (dp.params.map Prod.fst).Nodup ∧ bindsOkB (dp.params.map Prod.fst) dp.body = true ∧
      stepOk dp.name dp.params [] dp.body = true ∧ exits B' = true ∧ dq = { dp with body := [.loop B'] } := by
  unfold loopDecl at h
  dsimp only at h
  cases hB : TailLoop.block dp.name (dp.params.map Prod.fst) dp.body with
  | none => rw [hB] at h; cases h
  | some B' =>
    rw [hB] at h
    dsimp only at h
    by_cases h1 : ((selfCallsBlock dp.name dp.body).getD 0 == 0) = true
    · rw [if_pos h1] at h; cases h
    rw [if_neg h1] at h
    by_cases h2 : ¬ (dp.params.map Prod.fst).Nodup
    · rw [if_pos h2] at h; cases h
    rw [if_neg h2] at h
    by_cases h3 : bindsOkB (dp.params.map Prod.fst) dp.body = false
    · rw [if_pos h3] at h; cases h
    rw [if_neg h3] at h
    by_cases h4 : stepOk dp.name dp.params [] dp.body = false
    · rw [if_pos h4] at h; cases h
    rw [if_neg h4] at h
    by_cases h5 : exits B' = false
    · rw [if_pos h5] at h; cases h
    rw [if_neg h5] at h
    cases h
    exact ⟨B', rfl, by simpa using h2, by simpa using h3, by simpa using h4, by simpa using h5, rfl⟩

/-- What `withLoops` holds: `p`'s functions, some of them as their loops. -/
theorem withLoops_spec (p : Program) : ∀ (gs : List Lean.Name) (q0 : Program),
    q0.layouts = p.layouts →
    (∀ (g : Lean.Name) (dq : FnDecl), q0.fns[g]? = some dq → ∃ dp, p.fns[g]? = some dp ∧
      (dq = dp ∨ (dp.name = g ∧ loopDecl dp = .ok dq))) →
    (gs.foldl (init := q0) fun q g =>
      match p.fns[g]? with
      | some dp =>
        if dp.name == g then
          match loopDecl dp with
          | .ok dq => { q with fns := q.fns.insert g dq, nodes := q.nodes + stmtsNodes dq.body }
          | .error _ => q
        else q
      | none => q).layouts = p.layouts ∧
    ∀ (g : Lean.Name) (dq : FnDecl), (gs.foldl (init := q0) fun q g =>
      match p.fns[g]? with
      | some dp =>
        if dp.name == g then
          match loopDecl dp with
          | .ok dq => { q with fns := q.fns.insert g dq, nodes := q.nodes + stmtsNodes dq.body }
          | .error _ => q
        else q
      | none => q).fns[g]? = some dq → ∃ dp, p.fns[g]? = some dp ∧
      (dq = dp ∨ (dp.name = g ∧ loopDecl dp = .ok dq))
  | [], q0, hl, hf => ⟨hl, hf⟩
  | g :: gs, q0, hl, hf => by
    rw [List.foldl_cons]
    apply withLoops_spec p gs
    · split
      · split
        · split
          · exact hl
          · exact hl
        · exact hl
      · exact hl
    · intro g' dq h
      revert h
      split
      · rename_i dp hdp
        split
        · rename_i hname
          split
          · rename_i dq' hld
            intro h
            simp only at h
            rw [Std.HashMap.getElem?_insert] at h
            split at h
            · rename_i hgg
              have hgg' : g = g' := by simpa using hgg
              subst hgg'
              cases h
              exact ⟨dp, hdp, Or.inr ⟨by simpa using hname, hld⟩⟩
            · exact hf g' dq h
          · exact hf g' dq
        · exact hf g' dq
      · exact hf g' dq

theorem withLoops_layouts (p : Program) (gs : List Lean.Name) : (withLoops p gs).layouts = p.layouts :=
  (withLoops_spec p gs p rfl (fun g dq h => ⟨dq, h, Or.inl rfl⟩)).1

/-- The functions `withLoops` changed are the self tail call loops of `p`'s:
`FnsOk` (Correctness/Passes/Rel/Congr.lean). -/
theorem fnsOk_withLoops (p : Program) (gs : List Lean.Name) : FnsOk (withLoops p gs) p := by
  intro g dq hq
  obtain ⟨dp, hp, hor⟩ := (withLoops_spec p gs p rfl (fun g dq h => ⟨dq, h, Or.inl rfl⟩)).2 g dq hq
  refine ⟨dp, hp, ?_⟩
  rcases hor with rfl | ⟨hname, hld⟩
  · exact Or.inl rfl
  · right
    intro n hInv args
    obtain ⟨B', hB, hnd, hbo, hstep, hex, rfl⟩ := loopDecl_ok hld
    exact loop_call_rel hInv (by rw [hname]; exact hp) hnd hB hbo hstep hex args

/-- **The program the backends print returns what the plain program returns**:
a call of `withLoops p gs` (the plain program with the self tail call loops
`gen` checked, Leanto/IR/TailLoopCheck.lean) that returns a value returns the
same value in `p`, with some fuel. -/
theorem withLoops_evalCall (p : Program) (gs : List Lean.Name) (f : Lean.Name) (args : List Val)
    (fuel : Nat) (v : Val) (h : evalCall (withLoops p gs) f args fuel = .ok v) :
    ∃ fuel', evalCall p f args fuel' = .ok v :=
  evalCall_rel (withLoops_layouts p gs) (fnsOk_withLoops p gs) f args fuel v h

end Correctness.Passes.TailLoopRel

/-- info: 'Correctness.Passes.TailLoopRel.withLoops_evalCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Correctness.Passes.TailLoopRel.withLoops_evalCall
