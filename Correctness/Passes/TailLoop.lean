import Correctness.Eval.Fuel
import Leanto.TailLoop

/-!
# The self tail call loop preserves meaning (Leanto/TailLoop.lean)

`tailLoopBody f ps body` turns a function's direct self tail calls
`return f(as)` into `ps := as; continue` and the body into `loop { … }`.
Proved here against the total evaluator (`Leanto/IR/Eval.lean`), in the style
of `Simplify.lean`: whenever a call of the original function `F` returns `v`,
the function `F'` whose body is the loop (under any name, in the same
program) returns `v` on the same arguments, given enough fuel
(`tailLoop_sound`, `tailLoop_evalCall`).

**Hypotheses.**
- `ProbeZero` (Correctness/Eval/Fuel.lean): the one fuel-monotonicity
  hypothesis M1 leaves open, as in `Simplify.lean`. The loop spends more
  fuel than the recursion (an `assign` and a loop trip for one call), so
  every statement the pass keeps must give the same result with more fuel.
- The parameters' names are distinct (`ps.Nodup`), and no binder of the
  body (`let`, `var`, `declare`, a `match` arm's) has a parameter's name
  (`bindsOkB`): the `assign` of the jump sets the first binding of each
  name, which must be the parameter's.
- `coerce t` is the identity on every parameter type `t` (`CoerceId`): a
  call binds its parameters with `coerce`, the `assign` of the jump binds
  them as they are. It holds for every type but lists, arrays and
  fixed-width numbers (`coerce` is `Leanto.IR.Eval.coerce`).

**Not proved.** The program the pipeline builds holds `F'` *in place of* `F`
(under `F`'s name): that needs the congruence "replacing a function by one
that returns the same values preserves the meaning of the program", which is
not proved (the evaluator reads the program through `Program.fns`, and a
closure or another function may call `F`). Here `F` stays in the program, so
a self call the pass keeps (one inside a lambda, say) still calls `F`.
`cursorize` (Leanto/IR.lean), which `Lower` runs on the loop after the pass
to walk list parameters by index, is not covered.
-/

namespace Correctness.Passes.TailLoopProof

open Leanto.IR Leanto.IR.Eval Correctness.Eval

/-! ## The hypotheses -/

mutual
/-- No binder in `b` (outside nested loops' bodies and lambdas, which the
pass keeps whole) has a name in `ps`. -/
def bindsOkB (ps : List String) : List Stmt → Bool
  | [] => true
  | s :: r => bindsOkS ps s && bindsOkB ps r

def bindsOkS (ps : List String) : Stmt → Bool
  | .let_ n _ _ | .var_ n _ _ | .declare n _ => !ps.contains n
  | .if_ _ t e => bindsOkB ps t && bindsOkB ps e
  | .match_ _ _ arms d => bindsOkA ps arms && (match d with
    | some b => bindsOkB ps b
    | none => true)
  | _ => true

def bindsOkA (ps : List String) : List Arm → Bool
  | [] => true
  | .mk _ bs b :: as => bs.all (fun x => !ps.contains x.2) && bindsOkB ps b && bindsOkA ps as
end

theorem bindsOkS_match {ps : List String} {sc : Expr} {ty : Ty} {arms : List Arm}
    {dd : Option (List Stmt)} (h : bindsOkS ps (.match_ sc ty arms dd) = true) :
    bindsOkA ps arms = true ∧ dd.all (bindsOkB ps) = true := by
  cases dd <;> simp_all [bindsOkS, Option.all]

/-- `coerce` is the identity on each parameter type. -/
def CoerceId (params : List (String × Ty)) : Prop :=
  ∀ x ∈ params, ∀ v, coerce x.2 v = v

/-! ## Runs with more fuel and depth -/

/-- `X`, run from `s` with `c` more units of fuel (and `K` more on top, for
any `K`) and any large enough depth index, returns `r` and ends in `s1` (with
the `K` left over). -/
def Sim {α : Type} (X : Nat → EvalM α) (p : Program) (s : EvalState) (c : Nat) (r : α)
    (s1 : EvalState) : Prop :=
  ∀ K, ∃ D0, ∀ D, D0 ≤ D → runM (X D) p (shiftS s (K + c)) = .ok (r, shiftS s1 K)

theorem shiftS_add (s : EvalState) (a b : Nat) : shiftS (shiftS s a) b = shiftS s (a + b) := by
  cases s; simp only [shiftS, Nat.add_assoc]

theorem shiftS_zero (s : EvalState) : shiftS s 0 = s := by
  unfold shiftS; cases s; rfl

/-- A run at depth `n` that returns: the same with more fuel and depth
(`Inv`, `inv_all`). -/
theorem sim_of_run (hZ : ProbeZero) {α : Type} {X : Nat → EvalM α} {n : Nat}
    (hG : ∀ m, GoodAt X m) {p : Program} {s s1 : EvalState} {r : α}
    (h : runM (X n) p s = .ok (r, s1)) : Sim X p s 0 r s1 := by
  intro K
  refine ⟨n, fun D hD => ?_⟩
  have hNF : NF (runM (X n) p s) := by
    intro e he; rw [h] at he; cases he
  have := hG n n D p s K (Nat.le_refl n) hD hNF
  rw [Nat.add_zero, this, h]
  rfl

theorem stmt_good (hZ : ProbeZero) (env : Env) (st : Stmt) : ∀ m, GoodAt (fun d => execStmtD d env st) m :=
  fun m => (inv_all hZ m).2.2.2.2.2.2.1 env st

theorem expr_good (hZ : ProbeZero) (env : Env) (e : Expr) : ∀ m, GoodAt (fun d => evalExprD d env e) m :=
  fun m => (inv_all hZ m).1 env e

/-! ## Unfolding the evaluator -/

theorem execBlock_nil (d : Nat) (env : Env) : execBlockD d env [] = pure (.next env) := by
  cases d <;> rfl

theorem execBlock_cons (d : Nat) (env : Env) (st : Stmt) (rest : List Stmt) :
    execBlockD (d + 1) env (st :: rest) = (execStmtD d env st >>= fun fl => match fl with
      | .next env' => execBlockD d env' rest
      | fl => pure fl) := rfl

theorem execBlock_zero_cons (env : Env) (st : Stmt) (rest : List Stmt) :
    execBlockD 0 env (st :: rest) = depthExhausted := rfl

theorem runM_pure {α : Type} (a : α) (p : Program) (s : EvalState) :
    runM (pure a : EvalM α) p s = .ok (a, s) := rfl

/-- A block run to `.next`, then another block: the two in sequence. -/
theorem block_append_next (p : Program) (c : List Stmt) :
    ∀ (a : List Stmt) (D : Nat) (env e : Env) (s s' : EvalState) (r : Res Flow),
      runM (execBlockD D env a) p s = .ok (.next e, s') →
      runM (execBlockD (D - a.length) e c) p s' = r →
      runM (execBlockD D env (a ++ c)) p s = r
  | [], D, env, e, s, s', r, ha, hc => by
    rw [execBlock_nil, runM_pure] at ha
    cases ha
    simpa using hc
  | x :: a, D, env, e, s, s', r, ha, hc => by
    cases D with
    | zero => rw [execBlock_zero_cons] at ha; cases ha
    | succ D =>
      rw [execBlock_cons] at ha
      rw [List.cons_append, execBlock_cons]
      cases hx : runM (execStmtD D env x) p s with
      | error err => rw [runM_bind_error _ _ p s err hx] at ha; cases ha
      | ok r1 =>
        obtain ⟨fl, s1⟩ := r1
        rw [runM_bind_ok _ _ p s fl s1 hx] at ha
        rw [runM_bind_ok _ _ p s fl s1 hx]
        cases fl with
        | next e1 =>
          exact block_append_next p c a D e1 e s1 s' r ha (by simpa [Nat.add_sub_add_right] using hc)
        | ret v => rw [runM_pure] at ha; cases ha
        | cont e1 => rw [runM_pure] at ha; cases ha

/-- A block run to a flow other than `.next`, then another block: the first's flow. -/
theorem block_append_stop (p : Program) (c : List Stmt) :
    ∀ (a : List Stmt) (D : Nat) (env : Env) (s s' : EvalState) (fl : Flow),
      (∀ e, fl ≠ .next e) →
      runM (execBlockD D env a) p s = .ok (fl, s') →
      runM (execBlockD D env (a ++ c)) p s = .ok (fl, s')
  | [], D, env, s, s', fl, hfl, ha => by
    rw [execBlock_nil, runM_pure] at ha
    cases ha
    exact absurd rfl (hfl env)
  | x :: a, D, env, s, s', fl, hfl, ha => by
    cases D with
    | zero => rw [execBlock_zero_cons] at ha; cases ha
    | succ D =>
      rw [execBlock_cons] at ha
      rw [List.cons_append, execBlock_cons]
      cases hx : runM (execStmtD D env x) p s with
      | error err => rw [runM_bind_error _ _ p s err hx] at ha; cases ha
      | ok r1 =>
        obtain ⟨fl1, s1⟩ := r1
        rw [runM_bind_ok _ _ p s fl1 s1 hx] at ha
        rw [runM_bind_ok _ _ p s fl1 s1 hx]
        cases fl1 with
        | next e1 => exact block_append_stop p c a D e1 s1 s' fl hfl ha
        | ret v => exact ha
        | cont e1 => exact ha

/-! ## Environments: locals in front of the parameters -/

/-- Bindings none of which has a parameter's name. -/
def Loc (ps : List String) (L : Env) : Prop := ∀ x ∈ L, x.1 ∉ ps

/-- An environment inside the body: locals, then the parameters' bindings
(in order, one per parameter). -/
def Shape (ps : List String) (env : Env) : Prop :=
  ∃ L P, env = L ++ P ∧ Loc ps L ∧ P.map Prod.fst = ps

theorem shape_params {ps : List String} {P : Env} (h : P.map Prod.fst = ps) : Shape ps P :=
  ⟨[], P, rfl, fun _ hx => by simp at hx, h⟩

theorem shape_cons {ps : List String} {env : Env} (h : Shape ps env) {n : String} (hn : n ∉ ps) (v : Val) :
    Shape ps ((n, v) :: env) := by
  obtain ⟨L, P, rfl, hL, hP⟩ := h
  refine ⟨(n, v) :: L, P, rfl, ?_, hP⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hn
  · exact hL x hx

theorem shape_of_keys {ps : List String} {env env' : Env} (h : Shape ps env)
    (hk : env'.map Prod.fst = env.map Prod.fst) : Shape ps env' := by
  obtain ⟨L, P, rfl, hL, hP⟩ := h
  refine ⟨env'.take L.length, env'.drop L.length, (List.take_append_drop _ _).symm, ?_, ?_⟩
  · intro x hx
    have hm : x.1 ∈ (env'.take L.length).map Prod.fst := List.mem_map_of_mem hx
    rw [List.map_take, hk, List.map_append, List.take_left' (by simp)] at hm
    obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hm
    rw [← hyx]
    exact hL y hy
  · rw [List.map_drop, hk, List.map_append, List.drop_left' (by simp), hP]

/-- Dropping locals from the front (a scope's end) keeps the parameters. -/
theorem drop_locals {ps : List String} {L P : Env} (hL : Loc ps L) (hP : P.map Prod.fst = ps)
    {n : Nat} (hn : ps.length ≤ n) :
    ∃ L', (L ++ P).drop ((L ++ P).length - n) = L' ++ P ∧ Loc ps L' := by
  have hPl : P.length = ps.length := by rw [← hP, List.length_map]
  have hk : (L ++ P).length - n ≤ L.length := by simp; omega
  refine ⟨L.drop ((L ++ P).length - n), List.drop_append_of_le_length hk, ?_⟩
  intro x hx
  exact hL x (List.mem_of_mem_drop hx)

theorem shape_drop {ps : List String} {env : Env} (h : Shape ps env) {n : Nat} (hn : ps.length ≤ n) :
    Shape ps (env.drop (env.length - n)) := by
  obtain ⟨L, P, rfl, hL, hP⟩ := h
  obtain ⟨L', hL'e, hL'⟩ := drop_locals hL hP hn
  exact ⟨L', P, hL'e, hL', hP⟩

theorem shape_length {ps : List String} {env : Env} (h : Shape ps env) : ps.length ≤ env.length := by
  obtain ⟨L, P, rfl, _, hP⟩ := h
  have : P.length = ps.length := by rw [← hP, List.length_map]
  simp; omega

/-! ## Assignment -/

theorem go_keys (n : String) (v : Val) : ∀ E : Env, (assignVar.go n v E).map Prod.fst = E.map Prod.fst
  | [] => rfl
  | (k, w) :: rest => by
    unfold assignVar.go
    split
    · rfl
    · simp [go_keys n v rest]

theorem go_append (n : String) (v : Val) : ∀ L P : Env, n ∉ L.map Prod.fst →
    assignVar.go n v (L ++ P) = L ++ assignVar.go n v P
  | [], P, _ => rfl
  | (k, w) :: L, P, h => by
    have hk : k ≠ n := fun e => h (by simp [e])
    have hkb : (k == n) = false := by simpa using hk
    rw [List.cons_append]
    simp only [assignVar.go, hkb, Bool.false_eq_true, ite_false]
    simp only [go_append n v L P (fun hm => h (by simp [hm])), List.cons_append]

theorem go_lookup (n : String) (v : Val) (q : String) : ∀ E : Env, n ∈ E.map Prod.fst →
    (assignVar.go n v E).lookup q = if q = n then some v else E.lookup q
  | [], h => by cases h
  | (k, w) :: rest, h => by
    unfold assignVar.go
    by_cases hkn : k = n
    · subst hkn
      simp only [beq_self_eq_true, ite_true, List.lookup]
      by_cases hq : q = k
      · subst hq; simp
      · have : (q == k) = false := by simpa using hq
        simp [this, hq]
    · have hkb : (k == n) = false := by simpa using hkn
      simp only [hkb, Bool.false_eq_true, ite_false, List.lookup]
      have hn : n ∈ rest.map Prod.fst := by
        rcases List.mem_cons.mp h with e | e
        · exact absurd e.symm hkn
        · exact e
      by_cases hq : q = k
      · subst hq
        have hqn : q ≠ n := hkn
        simp [hqn]
      · have : (q == k) = false := by simpa using hq
        simp only [this]
        rw [go_lookup n v q rest hn]

theorem lookup_none {q : String} : ∀ E : Env, q ∉ E.map Prod.fst → E.lookup q = none
  | [], _ => rfl
  | (k, w) :: rest, h => by
    have hk : q ≠ k := fun e => h (by simp [e])
    have : (q == k) = false := by simpa using hk
    simp only [List.lookup, this]
    exact lookup_none rest (fun hm => h (by simp [hm]))

/-- Two environments with the same distinct names that look up the same: equal. -/
theorem env_ext : ∀ P1 P2 : Env, P1.map Prod.fst = P2.map Prod.fst → (P1.map Prod.fst).Nodup →
    (∀ q, P1.lookup q = P2.lookup q) → P1 = P2
  | [], [], _, _, _ => rfl
  | [], _ :: _, h, _, _ => by cases h
  | _ :: _, [], h, _, _ => by cases h
  | (k1, v1) :: r1, (k2, v2) :: r2, hk, hnd, hl => by
    simp only [List.map_cons, List.cons.injEq] at hk
    obtain ⟨rfl, hk⟩ := hk
    have hv : v1 = v2 := by
      have := hl k1
      simp [List.lookup] at this
      exact this
    subst hv
    rw [List.map_cons] at hnd
    have hnd' := List.nodup_cons.mp hnd
    congr 1
    apply env_ext r1 r2 hk hnd'.2
    intro q
    by_cases hq : q = k1
    · subst hq
      rw [lookup_none r1 hnd'.1, lookup_none r2 (hk ▸ hnd'.1)]
    · have := hl q
      have hb : (q == k1) = false := by simpa using hq
      simpa [List.lookup, hb] using this

/-- Assigning pairs whose names are all parameters, from locals then parameters. -/
theorem foldl_go_append {ks : List String} (L : Env) (hL : ∀ n ∈ L.map Prod.fst, n ∉ ks) :
    ∀ (kvs : List (String × Val)) (P : Env), (∀ x ∈ kvs, x.1 ∈ ks) →
    kvs.foldl (fun E x => assignVar.go x.1 x.2 E) (L ++ P) =
      L ++ kvs.foldl (fun E x => assignVar.go x.1 x.2 E) P
  | [], P, _ => rfl
  | x :: kvs, P, h => by
    simp only [List.foldl_cons]
    rw [go_append x.1 x.2 L P (fun hm => hL _ hm (h x (by simp)))]
    exact foldl_go_append L hL kvs _ (fun y hy => h y (by simp [hy]))

theorem foldl_go_keys : ∀ (kvs : List (String × Val)) (P : Env),
    (kvs.foldl (fun E x => assignVar.go x.1 x.2 E) P).map Prod.fst = P.map Prod.fst
  | [], _ => rfl
  | x :: kvs, P => by
    simp only [List.foldl_cons]
    rw [foldl_go_keys kvs _, go_keys]

theorem foldl_go_lookup_out (q : String) : ∀ (kvs : List (String × Val)) (P : Env),
    (∀ x ∈ kvs, x.1 ∈ P.map Prod.fst) → q ∉ kvs.map Prod.fst →
    (kvs.foldl (fun E x => assignVar.go x.1 x.2 E) P).lookup q = P.lookup q
  | [], _, _, _ => rfl
  | x :: kvs, P, h, hq => by
    simp only [List.foldl_cons]
    rw [foldl_go_lookup_out q kvs _ (fun y hy => by rw [go_keys]; exact h y (by simp [hy]))
      (fun hm => hq (by simp [hm]))]
    rw [go_lookup _ _ q P (h x (by simp))]
    have : q ≠ x.1 := fun e => hq (by simp [e])
    simp [this]

theorem foldl_go_lookup_in (q : String) (w : Val) : ∀ (kvs : List (String × Val)) (P : Env),
    (∀ x ∈ kvs, x.1 ∈ P.map Prod.fst) → (kvs.map Prod.fst).Nodup → (q, w) ∈ kvs →
    (kvs.foldl (fun E x => assignVar.go x.1 x.2 E) P).lookup q = some w
  | [], _, _, _, hm => by cases hm
  | x :: kvs, P, h, hnd, hm => by
    simp only [List.foldl_cons]
    rw [List.map_cons] at hnd
    have hnd' := List.nodup_cons.mp hnd
    have hP' : ∀ y ∈ kvs, y.1 ∈ (assignVar.go x.1 x.2 P).map Prod.fst :=
      fun y hy => by rw [go_keys]; exact h y (by simp [hy])
    rcases List.mem_cons.mp hm with e | e
    · subst e
      rw [foldl_go_lookup_out q kvs _ hP' (by simpa using hnd'.1)]
      rw [go_lookup _ _ q P (h _ (by simp))]
      simp
    · exact foldl_go_lookup_in q w kvs _ hP' hnd'.2 e

/-! ## Running the jump -/

theorem runM_bind_ok_inv {α β : Type} {x : EvalM α} {f : α → EvalM β} {p : Program} {s : EvalState}
    {r : β × EvalState} (h : runM (x >>= f) p s = .ok r) :
    ∃ a s1, runM x p s = .ok (a, s1) ∧ runM (f a) p s1 = .ok r := by
  cases hx : runM x p s with
  | error e => rw [runM_bind_error _ _ p s e hx] at h; cases h
  | ok r1 =>
    obtain ⟨a, s1⟩ := r1
    exact ⟨a, s1, rfl, by rwa [runM_bind_ok _ _ p s a s1 hx] at h⟩

theorem shiftS_back (s : EvalState) (K : Nat) : { shiftS s K with fuel := s.fuel } = s := by
  cases s; rfl

theorem shiftS_inj {s t : EvalState} {K : Nat} (h : shiftS s K = shiftS t K) : s = t := by
  have hf : s.fuel = t.fuel := by
    have := congrArg EvalState.fuel h
    simp only [shiftS] at this
    omega
  rw [← shiftS_back s K, ← shiftS_back t K, h, hf]

theorem assignVar_run (env : Env) (n : String) (v : Val) (p : Program) (s : EvalState)
    (h : n ∈ env.map Prod.fst) : runM (assignVar env n v) p s = .ok (assignVar.go n v env, s) := by
  have hany : env.any (·.1 == n) = true := by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    exact List.any_eq_true.mpr ⟨x, hx, by simp⟩
  unfold assignVar
  simp only [hany, Bool.not_true, Bool.false_eq_true, ite_false]
  rfl

theorem foldlM_assign_run (p : Program) (s : EvalState) : ∀ (kvs : List (String × Val)) (E : Env),
    (∀ x ∈ kvs, x.1 ∈ E.map Prod.fst) →
    runM (kvs.foldlM (fun env (x : String × Val) => match x with | (n, v) => assignVar env n v) E) p s =
      .ok (kvs.foldl (fun E x => assignVar.go x.1 x.2 E) E, s)
  | [], E, _ => rfl
  | (n, v) :: kvs, E, h => by
    rw [List.foldlM_cons, runM_bind_ok _ _ p s _ s (assignVar_run E n v p s (h (n, v) (by simp)))]
    exact foldlM_assign_run p s kvs _ (fun y hy => by rw [go_keys]; exact h y (by simp [hy]))

theorem var_run {m : Nat} {env : Env} {q : String} {p : Program} {s s1 : EvalState} {v : Val}
    (h : runM (evalExprD m env (.var q)) p s = .ok (v, s1)) : s1 = s ∧ env.lookup q = some v := by
  cases m with
  | zero => cases h
  | succ m =>
    have e : evalExprD (m + 1) env (.var q) = lookupVar env q := rfl
    rw [e] at h
    unfold lookupVar at h
    split at h
    · cases h
    · rename_i w _ hw
      cases h
      exact ⟨rfl, hw⟩
    · cases h

theorem mapM_cons_run {α β : Type} (f : α → EvalM β) (a : α) (as : List α) :
    (a :: as).mapM f = (f a >>= fun b => as.mapM f >>= fun bs => pure (b :: bs)) := by
  simp [List.mapM_cons]

/-- Evaluating the kept arguments gives the kept values, from the same state
(an argument the jump leaves out is a variable: it reads, and changes
nothing); a left-out argument's value is its parameter's. -/
theorem eval_kept (hZ : ProbeZero) (p : Program) (env : Env) (m : Nat) :
    ∀ (ps : List String) (as : List Expr) (vs : List Val) (s s2 : EvalState),
      ps.length = as.length →
      runM (as.mapM (evalExprD m env)) p s = .ok (vs, s2) →
      vs.length = as.length ∧
      (∀ x ∈ (ps.zip as).zip vs, TailLoop.keepArg x.1 = false → env.lookup x.1.1 = some x.2) ∧
      ∀ K D, m ≤ D →
        runM (((ps.zip as).filter TailLoop.keepArg).mapM
            (fun (x : String × Expr) => match x with | (n, e) => do pure (n, ← evalExprD D env e)))
          p (shiftS s K) =
        .ok ((((ps.zip as).zip vs).filter (fun x => TailLoop.keepArg x.1)).map (fun x => (x.1.1, x.2)), shiftS s2 K)
  | [], [], vs, s, s2, _, h => by
    cases h
    refine ⟨rfl, fun x hx => by simp at hx, fun K D _ => rfl⟩
  | [], _ :: _, _, _, _, hl, _ => by cases hl
  | _ :: _, [], _, _, _, hl, _ => by cases hl
  | q :: ps, a :: as, vs, s, s2, hl, h => by
    rw [mapM_cons_run] at h
    obtain ⟨b, s1, hb, h⟩ := runM_bind_ok_inv h
    obtain ⟨bs, s3, hbs, h⟩ := runM_bind_ok_inv h
    rw [runM_pure] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hlen, hdrop, hrun⟩ := eval_kept hZ p env m ps as bs s1 s3 (by simpa using hl) hbs
    refine ⟨by simp [hlen], ?_, ?_⟩
    · intro x hx hk
      simp only [List.zip_cons_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · simp only at hk ⊢
        unfold TailLoop.keepArg at hk
        split at hk
        · rename_i r hr
          simp only at hr
          subst hr
          have hrq : r = q := by simpa using hk
          subst hrq
          exact (var_run hb).2
        · cases hk
      · exact hdrop x hx hk
    · intro K D hD
      by_cases hk : TailLoop.keepArg (q, a) = true
      · rw [List.zip_cons_cons, List.filter_cons_of_pos hk, mapM_cons_run]
        have hNF : NF (runM (evalExprD m env a) p s) := by
          intro e he; rw [hb] at he; cases he
        have hb' := (expr_good hZ env a m) m D p s K (Nat.le_refl m) hD hNF
        rw [hb] at hb'
        simp only
        rw [bind_assoc, runM_bind_ok _ _ p _ b (shiftS s1 K) hb', pure_bind,
          runM_bind_ok _ _ p _ _ (shiftS s3 K) (hrun K D hD), List.zip_cons_cons,
          List.filter_cons_of_pos (by simpa using hk)]
        rfl
      · have hk' : TailLoop.keepArg (q, a) = false := by simpa using hk
        rw [List.zip_cons_cons, List.filter_cons_of_neg (by simp [hk']), List.zip_cons_cons,
          List.filter_cons_of_neg (by simp [hk'])]
        have hs : s1 = s := by
          unfold TailLoop.keepArg at hk'
          split at hk'
          · rename_i r hr
            simp only at hr
            subst hr
            exact (var_run hb).1
          · cases hk'
        subst hs
        exact hrun K D hD

theorem lookup_mem : ∀ (E : Env) (x : String × Val), x ∈ E → (E.map Prod.fst).Nodup → E.lookup x.1 = some x.2
  | [], _, h, _ => by cases h
  | (k, w) :: rest, x, h, hnd => by
    rw [List.map_cons] at hnd
    have hnd' := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp h with rfl | h
    · simp [List.lookup]
    · have hxk : x.1 ≠ k := fun e => hnd'.1 (List.mem_map.mpr ⟨x, h, e⟩)
      have : (x.1 == k) = false := by simpa using hxk
      simp only [List.lookup, this]
      exact lookup_mem rest x h hnd'.2

theorem zip3_map (ps : List String) : ∀ (as : List Expr) (vs : List Val), ps.length = as.length →
    vs.length = as.length → ((ps.zip as).zip vs).map (fun x => (x.1.1, x.2)) = ps.zip vs := by
  induction ps with
  | nil => intro as vs _ _; simp
  | cons q ps ih =>
    intro as vs h1 h2
    cases as with
    | nil => cases h1
    | cons a as =>
      cases vs with
      | nil => cases h2
      | cons v vs =>
        simp only [List.zip_cons_cons, List.map_cons]
        rw [ih as vs (by simpa using h1) (by simpa using h2)]

theorem nodup_map_inj {α β : Type} {g : α → β} : ∀ {l : List α}, (l.map g).Nodup →
    ∀ {x y : α}, x ∈ l → y ∈ l → g x = g y → x = y
  | [], _, _, _, hx, _, _ => by cases hx
  | a :: l, hnd, x, y, hx, hy, hxy => by
    rw [List.map_cons] at hnd
    have hnd' := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp hx with hx1 | hx1 <;> rcases List.mem_cons.mp hy with hy1 | hy1
    · rw [hx1, hy1]
    · exact absurd (List.mem_map.mpr ⟨y, hy1, by rw [← hxy, hx1]⟩) hnd'.1
    · exact absurd (List.mem_map.mpr ⟨x, hx1, by rw [hxy, hy1]⟩) hnd'.1
    · exact nodup_map_inj hnd'.2 hx1 hy1 hxy

/-- After the jump's assignment, the parameters hold the arguments' values. -/
theorem jump_env (ps : List String) (as : List Expr) (vs : List Val) (P : Env)
    (hP : P.map Prod.fst = ps) (hnd : ps.Nodup) (hl : ps.length = as.length) (hv : vs.length = as.length)
    (hdrop : ∀ x ∈ (ps.zip as).zip vs, TailLoop.keepArg x.1 = false → P.lookup x.1.1 = some x.2) :
    ((((ps.zip as).zip vs).filter (fun x => TailLoop.keepArg x.1)).map (fun x => (x.1.1, x.2))).foldl
      (fun E x => assignVar.go x.1 x.2 E) P = ps.zip vs := by
  let T := (ps.zip as).zip vs
  have hT : T.map (fun x => x.1.1) = ps := by
    have := zip3_map ps as vs hl hv
    have h2 := congrArg (List.map Prod.fst) this
    simp only [List.map_map] at h2
    rw [show (Prod.fst ∘ fun x : (String × Expr) × Val => (x.1.1, x.2)) = (fun x => x.1.1) from rfl] at h2
    rw [h2]
    exact List.map_fst_zip (by omega)
  have hZ : ps.zip vs = T.map (fun x => (x.1.1, x.2)) := (zip3_map ps as vs hl hv).symm
  have hZk : (ps.zip vs).map Prod.fst = ps := List.map_fst_zip (by omega)
  let kept := (T.filter (fun x => TailLoop.keepArg x.1)).map (fun x => (x.1.1, x.2))
  have hkeptIn : ∀ x ∈ kept, x.1 ∈ P.map Prod.fst := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    rw [hP, ← hT]
    exact List.mem_map_of_mem ((List.mem_filter.mp hy).1)
  have hkeptNd : (kept.map Prod.fst).Nodup := by
    have : kept.map Prod.fst = (T.filter (fun x => TailLoop.keepArg x.1)).map (fun x => x.1.1) := by
      simp [kept, List.map_map]
    rw [this]
    exact List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) (hT ▸ hnd)
  show kept.foldl _ P = _
  apply env_ext
  · rw [foldl_go_keys, hP, hZk]
  · rw [foldl_go_keys, hP]; exact hnd
  · intro q
    by_cases hq : q ∈ ps
    · rw [← hT] at hq
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
      have hZl : (ps.zip vs).lookup x.1.1 = some x.2 := by
        rw [hZ]
        exact lookup_mem _ (x.1.1, x.2) (List.mem_map_of_mem hx) (by rw [List.map_map]; exact hT ▸ hnd)
      rw [hZl]
      by_cases hk : TailLoop.keepArg x.1 = true
      · exact foldl_go_lookup_in _ _ kept P hkeptIn hkeptNd
          (List.mem_map_of_mem (List.mem_filter.mpr ⟨hx, by simpa using hk⟩))
      · have hk' : TailLoop.keepArg x.1 = false := by simpa using hk
        rw [foldl_go_lookup_out _ kept P hkeptIn]
        · exact hdrop x hx hk'
        · intro hm
          obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hm
          obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
          have hzT := List.mem_filter.mp hz
          have : z = x := nodup_map_inj (hT ▸ hnd) hzT.1 hx hyx
          subst this
          simp [hk'] at hzT
    · rw [lookup_none _ (by rw [foldl_go_keys, hP]; exact hq), lookup_none _ (by rw [hZk]; exact hq)]

/-! ## Shifting a run that returns -/

theorem nf_ok {α : Type} {r : Res α} {a : α} {s : EvalState} (h : r = .ok (a, s)) : NF r := by
  intro e he; rw [h] at he; cases he

theorem equiv_run {α : Type} {X : EvalM α} (hX : Equiv X) {p : Program} {s s1 : EvalState} {a : α}
    (h : runM X p s = .ok (a, s1)) (K : Nat) : runM X p (shiftS s K) = .ok (a, shiftS s1 K) := by
  rw [hX p s K (nf_ok h), h]; rfl

theorem expr_run (hZ : ProbeZero) {env : Env} {e : Expr} {m D : Nat} {p : Program} {s s1 : EvalState}
    {v : Val} (h : runM (evalExprD m env e) p s = .ok (v, s1)) (hD : m ≤ D) (K : Nat) :
    runM (evalExprD D env e) p (shiftS s K) = .ok (v, shiftS s1 K) := by
  rw [(expr_good hZ env e m) m D p s K (Nat.le_refl m) hD (nf_ok h), h]; rfl

theorem tick_state {p : Program} {s s1 : EvalState} (h : runM tick p s = .ok ((), s1)) :
    s = shiftS s1 1 := by
  by_cases h0 : s.fuel = 0
  · rw [runM_tick_zero p s h0] at h; cases h
  · rw [runM_tick_succ p s h0] at h
    cases h
    cases s; simp only [shiftS]; congr 1; simp at h0 ⊢; omega

theorem tick_shift (p : Program) (s : EvalState) (K : Nat) :
    runM tick p (shiftS s (K + 1)) = .ok ((), shiftS s K) := by
  rw [runM_tick_succ p _ (by simp [shiftS])]
  cases s; simp only [shiftS]; congr 2

/-! ## The shape of what the kept statements leave -/

theorem runLoop_ret {p : Program} : ∀ (d : Nat) (env : Env) (b : List Stmt) (s s1 : EvalState) (fl : Flow),
    runM (runLoopD d env b) p s = .ok (fl, s1) → ∃ v, fl = .ret v
  | 0, _, _, _, _, _, h => by cases h
  | d + 1, env, b, s, s1, fl, h => by
    have e : runLoopD (d + 1) env b = (do
        tick
        match ← scopedBlockD d env env b with
        | .ret v => pure (.ret v)
        | .next e | .cont e => runLoopD d e b) := rfl
    rw [e] at h
    obtain ⟨_, s2, _, h⟩ := runM_bind_ok_inv h
    obtain ⟨fl2, s3, _, h⟩ := runM_bind_ok_inv h
    cases fl2 with
    | ret v => cases h; exact ⟨v, rfl⟩
    | next e => exact runLoop_ret d e b s3 s1 fl h
    | cont e => exact runLoop_ret d e b s3 s1 fl h

theorem foldlM_assign_keys {p : Program} : ∀ (vs : List (String × Val)) (env env' : Env) (s s1 : EvalState),
    runM (vs.foldlM (fun env (x : String × Val) => match x with | (n, v) => assignVar env n v) env) p s =
      .ok (env', s1) → env'.map Prod.fst = env.map Prod.fst
  | [], env, env', s, s1, h => by cases h; rfl
  | (n, v) :: vs, env, env', s, s1, h => by
    rw [List.foldlM_cons] at h
    obtain ⟨e1, s2, h1, h⟩ := runM_bind_ok_inv h
    rw [foldlM_assign_keys vs e1 env' s2 s1 h]
    unfold assignVar at h1
    by_cases ha : env.any (·.1 == n) = true
    · simp only [ha, Bool.not_true, Bool.false_eq_true, ite_false] at h1
      cases h1
      exact go_keys n v env
    · simp only [Bool.not_eq_true] at ha
      simp only [ha, Bool.not_false, ite_true] at h1
      cases h1

/-- A statement other than `if` and `match` that the pass keeps: what it
leaves (`.next`, `.cont`) still has the parameters at the back. -/
theorem kept_shape {ps : List String} {p : Program} {d : Nat} {env : Env} {st : Stmt} {s s1 : EvalState}
    {fl : Flow} (hb : bindsOkS ps st = true) (hsh : Shape ps env)
    (hnot : ∀ c t e, st ≠ .if_ c t e) (hnotm : ∀ sc ty arms dd, st ≠ .match_ sc ty arms dd)
    (h : runM (execStmtD d env st) p s = .ok (fl, s1)) :
    ∀ e, (fl = .next e ∨ fl = .cont e) → Shape ps e := by
  cases d with
  | zero => cases h
  | succ d =>
  cases st with
  | let_ n ty x =>
    have e : execStmtD (d + 1) env (.let_ n ty x) = (do
        tick
        pure (.next ((n, coerce ty (← evalExprD d env x)) :: env))) := rfl
    rw [e] at h
    obtain ⟨_, _, _, h⟩ := runM_bind_ok_inv h
    obtain ⟨v, _, _, h⟩ := runM_bind_ok_inv h
    cases h
    intro e he
    rcases he with he | he <;> cases he
    exact shape_cons hsh (by simpa [bindsOkS] using hb) _
  | var_ n ty x =>
    have e : execStmtD (d + 1) env (.var_ n ty x) = (do
        tick
        pure (.next ((n, coerce ty (← evalExprD d env x)) :: env))) := rfl
    rw [e] at h
    obtain ⟨_, _, _, h⟩ := runM_bind_ok_inv h
    obtain ⟨v, _, _, h⟩ := runM_bind_ok_inv h
    cases h
    intro e he
    rcases he with he | he <;> cases he
    exact shape_cons hsh (by simpa [bindsOkS] using hb) _
  | declare n ty =>
    have e : execStmtD (d + 1) env (.declare n ty) = (do
        tick
        pure (.next ((n, .undef) :: env))) := rfl
    rw [e] at h
    obtain ⟨_, _, _, h⟩ := runM_bind_ok_inv h
    cases h
    intro e he
    rcases he with he | he <;> cases he
    exact shape_cons hsh (by simpa [bindsOkS] using hb) _
  | assign ts =>
    have e : execStmtD (d + 1) env (.assign ts) = (do
        tick
        let vs ← ts.mapM fun (n, e) => do pure (n, ← evalExprD d env e)
        let env' ← vs.foldlM (fun env (n, v) => assignVar env n v) env
        pure (.next env')) := rfl
    rw [e] at h
    obtain ⟨_, _, _, h⟩ := runM_bind_ok_inv h
    obtain ⟨vs, _, _, h⟩ := runM_bind_ok_inv h
    obtain ⟨env', _, hf, h⟩ := runM_bind_ok_inv h
    cases h
    intro e he
    rcases he with he | he <;> cases he
    exact shape_of_keys hsh (foldlM_assign_keys _ _ _ _ _ hf)
  | loop b =>
    have e : execStmtD (d + 1) env (.loop b) = runLoopD d env b := rfl
    rw [e] at h
    obtain ⟨v, rfl⟩ := runLoop_ret d env b s s1 fl h
    intro e he
    rcases he with he | he <;> cases he
  | continue_ =>
    have e : execStmtD (d + 1) env .continue_ = pure (.cont env) := rfl
    rw [e] at h
    cases h
    intro e he
    rcases he with he | he <;> cases he
    exact hsh
  | return_ x =>
    have e : execStmtD (d + 1) env (.return_ x) = (do pure (.ret (← evalExprD d env x))) := rfl
    rw [e] at h
    obtain ⟨v, _, _, h⟩ := runM_bind_ok_inv h
    cases h
    intro e he
    rcases he with he | he <;> cases he
  | unreachable_ =>
    have e : execStmtD (d + 1) env .unreachable_ = failWith "an unreachable branch was reached" := rfl
    rw [e] at h
    cases h
  | if_ c t e => exact absurd rfl (hnot c t e)
  | match_ sc ty arms dd => exact absurd rfl (hnotm sc ty arms dd)

/-- A statement run as a one-statement block. -/
theorem single_block {p : Program} {env : Env} {st : Stmt} {s s1 : EvalState} {fl : Flow} {D : Nat}
    (h : runM (execStmtD D env st) p s = .ok (fl, s1)) :
    runM (execBlockD (D + 1) env [st]) p s = .ok (fl, s1) := by
  rw [execBlock_cons, runM_bind_ok _ _ p s fl s1 h]
  cases fl with
  | next e => cases D <;> rfl
  | ret v => rfl
  | cont e => rfl

/-! ## The simulation -/

section Sim

variable (p : Program) (F : FnDecl) (B' : List Stmt)

/-- What a run of the original (from `s`, ending in `fl` and `s1`) is in the
pass's output `X`: the same run (with more fuel), or, for a self tail call,
a `continue` with the parameters rebound and the rest of the loop, which
returns what the call returned. -/
def OutX (X : Nat → EvalM Flow) (s : EvalState) (fl : Flow) (s1 : EvalState) : Prop :=
  (∃ c, Sim X p s c fl s1 ∧
    ∀ e, (fl = .next e ∨ fl = .cont e) → Shape (F.params.map Prod.fst) e) ∨
  (∃ v, fl = .ret v ∧ ∃ (L Pn : Env) (s2 : EvalState) (c1 c2 : Nat) (v' : Val),
    Loc (F.params.map Prod.fst) L ∧ Pn.map Prod.fst = F.params.map Prod.fst ∧
    coerce F.ret v' = coerce F.ret v ∧
    Sim X p s c1 (.cont (L ++ Pn)) s2 ∧
    Sim (fun D => runLoopD D Pn B') p s2 c2 (.ret v') s1)

/-- `OutX` for a block of the pass's output. -/
abbrev Out (b' : List Stmt) (env : Env) (s : EvalState) (fl : Flow) (s1 : EvalState) : Prop :=
  OutX p F B' (fun D => execBlockD D env b') s fl s1

/-- The loop, from the parameters' bindings, returns what the body returns
(up to the result type's `coerce`). -/
def LoopClaim (n : Nat) : Prop :=
  ∀ (P : Env) (s s1 : EvalState) (v : Val), P.map Prod.fst = F.params.map Prod.fst →
    runM (execBlockD n P F.body) p s = .ok (.ret v, s1) →
    ∃ c v', coerce F.ret v' = coerce F.ret v ∧ Sim (fun D => runLoopD D P B') p s (c + 1) (.ret v') s1

def BlockClaim (n : Nat) : Prop :=
  ∀ (b b' : List Stmt) (env : Env) (s s1 : EvalState) (fl : Flow),
    TailLoop.block F.name (F.params.map Prod.fst) b = some b' →
    bindsOkB (F.params.map Prod.fst) b = true → Shape (F.params.map Prod.fst) env →
    runM (execBlockD n env b) p s = .ok (fl, s1) → Out p F B' b' env s fl s1

def StmtClaim (n : Nat) : Prop :=
  ∀ (st : Stmt) (out : List Stmt) (env : Env) (s s1 : EvalState) (fl : Flow),
    TailLoop.stmt F.name (F.params.map Prod.fst) st = some out →
    bindsOkS (F.params.map Prod.fst) st = true → Shape (F.params.map Prod.fst) env →
    runM (execStmtD n env st) p s = .ok (fl, s1) → Out p F B' out env s fl s1

/-- A kept statement: the same run. -/
theorem out_kept (hZ : ProbeZero) {st : Stmt} {env : Env} {s s1 : EvalState} {fl : Flow} {n : Nat}
    (hb : bindsOkS (F.params.map Prod.fst) st = true) (hsh : Shape (F.params.map Prod.fst) env)
    (hnot : ∀ c t e, st ≠ .if_ c t e) (hnotm : ∀ sc ty arms dd, st ≠ .match_ sc ty arms dd)
    (h : runM (execStmtD n env st) p s = .ok (fl, s1)) : Out p F B' [st] env s fl s1 := by
  refine Or.inl ⟨0, ?_, kept_shape hb hsh hnot hnotm h⟩
  intro K
  obtain ⟨D0, hD0⟩ := sim_of_run hZ (stmt_good hZ env st) h K
  refine ⟨D0 + 1, fun D hD => ?_⟩
  obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
  try dsimp only
  exact single_block (hD0 D' (by omega))

/-- Sequencing in `Out`: the first block went on (`.next`), the rest ran. -/
theorem out_seq {a c : List Stmt} {env e : Env} {s s' s1 : EvalState} {fl : Flow} {ca : Nat}
    (ha : Sim (fun D => execBlockD D env a) p s ca (.next e) s')
    (hc : Out p F B' c e s' fl s1) : Out p F B' (a ++ c) env s fl s1 := by
  have seq : ∀ {c1 : Nat} {fl1 : Flow} {s3 : EvalState},
      Sim (fun D => execBlockD D e c) p s' c1 fl1 s3 →
      Sim (fun D => execBlockD D env (a ++ c)) p s (ca + c1) fl1 s3 := by
    intro c1 fl1 s3 hc1 K
    obtain ⟨D1, h1⟩ := ha (K + c1)
    obtain ⟨D2, h2⟩ := hc1 K
    refine ⟨D1 + D2 + a.length, fun D hD => ?_⟩
    have := h1 D (by omega)
    rw [show K + (ca + c1) = K + c1 + ca by omega]
    exact block_append_next p c a D env e _ _ _ this (h2 _ (by omega))
  rcases hc with ⟨c1, hc1, hsh⟩ | ⟨v, hv, L, Pn, s2, c1, c2, v', hL, hPn, hco, hb, hl⟩
  · exact Or.inl ⟨ca + c1, seq hc1, hsh⟩
  · exact Or.inr ⟨v, hv, L, Pn, s2, ca + c1, c2, v', hL, hPn, hco, seq hb, hl⟩

/-- Sequencing in `Out`: the first block stopped. -/
theorem out_stop {a c : List Stmt} {env : Env} {s s1 : EvalState} {fl : Flow}
    (hfl : ∀ e, fl ≠ .next e) (ha : Out p F B' a env s fl s1) : Out p F B' (a ++ c) env s fl s1 := by
  have stop : ∀ {c1 : Nat} {fl1 : Flow} {s3 : EvalState}, (∀ e, fl1 ≠ .next e) →
      Sim (fun D => execBlockD D env a) p s c1 fl1 s3 →
      Sim (fun D => execBlockD D env (a ++ c)) p s c1 fl1 s3 := by
    intro c1 fl1 s3 hne h1 K
    obtain ⟨D1, h1⟩ := h1 K
    exact ⟨D1, fun D hD => block_append_stop p c a D env _ _ fl1 hne (h1 D hD)⟩
  rcases ha with ⟨c1, h1, hsh⟩ | ⟨v, hv, L, Pn, s2, c1, c2, v', hL, hPn, hco, hb, hl⟩
  · exact Or.inl ⟨c1, stop hfl h1, hsh⟩
  · exact Or.inr ⟨v, hv, L, Pn, s2, c1, c2, v', hL, hPn, hco, stop (fun _ h => by cases h) hb, hl⟩

/-- Moving an `OutX` to an action that runs the same steps first (the same
fuel in both) and then `X`, `j` levels deeper. -/
theorem outX_transport {X Y : Nat → EvalM Flow} {s s' s1 : EvalState} {fl : Flow} (j D0 : Nat)
    (h : ∀ K D, D0 ≤ D → runM (Y (D + j)) p (shiftS s' K) = runM (X D) p (shiftS s K))
    (hx : OutX p F B' X s fl s1) : OutX p F B' Y s' fl s1 := by
  have tr : ∀ {c : Nat} {r : Flow} {s2 : EvalState}, Sim X p s c r s2 → Sim Y p s' c r s2 := by
    intro c r s2 hs K
    obtain ⟨D1, h1⟩ := hs K
    refine ⟨D0 + D1 + j, fun D hD => ?_⟩
    rw [show D = (D - j) + j by omega, h (K + c) (D - j) (by omega)]
    exact h1 _ (by omega)
  rcases hx with ⟨c, h1, hsh⟩ | ⟨v, hv, L, Pn, s2, c1, c2, v', hL, hPn, hco, hb, hl⟩
  · exact Or.inl ⟨c, tr h1, hsh⟩
  · exact Or.inr ⟨v, hv, L, Pn, s2, c1, c2, v', hL, hPn, hco, tr hb, hl⟩

/-- What a scope's end makes of a flow. -/
def trimF (outer : Env) : Flow → Flow
  | .next e => .next (e.drop (e.length - outer.length))
  | .cont e => .cont (e.drop (e.length - outer.length))
  | .ret v => .ret v

theorem scoped_succ (d : Nat) (outer inner : Env) (b : List Stmt) (q : Program) (s : EvalState) :
    runM (scopedBlockD (d + 1) outer inner b) q s =
      match runM (execBlockD d inner b) q s with
      | .ok (fl, s1) => .ok (trimF outer fl, s1)
      | .error e => .error e := by
  have e : scopedBlockD (d + 1) outer inner b = (execBlockD d inner b >>= fun fl =>
      match fl with
      | .next e => pure (Flow.next (e.drop (e.length - outer.length)))
      | .cont e => pure (Flow.cont (e.drop (e.length - outer.length)))
      | .ret v => pure (Flow.ret v)) := rfl
  rw [e]
  cases h : runM (execBlockD d inner b) q s with
  | error err => rw [runM_bind_error _ _ q s err h]
  | ok r =>
    obtain ⟨fl, s1⟩ := r
    rw [runM_bind_ok _ _ q s fl s1 h]
    cases fl <;> rfl

/-- A scope around a block. -/
theorem outX_scoped {outer inner : Env} {b' : List Stmt} {s s1 : EvalState} {fl : Flow}
    (hlen : (F.params.map Prod.fst).length ≤ outer.length)
    (hx : Out p F B' b' inner s fl s1) :
    OutX p F B' (fun D => scopedBlockD D outer inner b') s (trimF outer fl) s1 := by
  have sc : ∀ {c : Nat} {r : Flow} {s2 : EvalState}, Sim (fun D => execBlockD D inner b') p s c r s2 →
      Sim (fun D => scopedBlockD D outer inner b') p s c (trimF outer r) s2 := by
    intro c r s2 hs K
    obtain ⟨D1, h1⟩ := hs K
    refine ⟨D1 + 1, fun D hD => ?_⟩
    obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
    try dsimp only
    rw [scoped_succ, h1 D' (by omega)]
  rcases hx with ⟨c, h1, hsh⟩ | ⟨v, hv, L, Pn, s2, c1, c2, v', hL, hPn, hco, hb, hl⟩
  · refine Or.inl ⟨c, sc h1, ?_⟩
    intro e he
    cases fl with
    | next e0 =>
      rcases he with he | he <;> cases he
      exact shape_drop (hsh e0 (Or.inl rfl)) hlen
    | cont e0 =>
      rcases he with he | he <;> cases he
      exact shape_drop (hsh e0 (Or.inr rfl)) hlen
    | ret v => rcases he with he | he <;> cases he
  · subst hv
    obtain ⟨L', hL'e, hL'⟩ := drop_locals hL hPn hlen
    refine Or.inr ⟨v, rfl, L', Pn, s2, c1, c2, v', hL', hPn, hco, ?_, hl⟩
    have := sc hb
    simp only [trimF] at this
    rwa [hL'e] at this

/-- A statement as a one-statement block. -/
theorem outX_single {env : Env} {st : Stmt} {s s1 : EvalState} {fl : Flow}
    (hx : OutX p F B' (fun D => execStmtD D env st) s fl s1) : Out p F B' [st] env s fl s1 := by
  refine outX_transport p F B' 1 0 (fun K D _ => ?_) hx
  rw [execBlock_cons]
  cases h : runM (execStmtD D env st) p (shiftS s K) with
  | error err => rw [runM_bind_error _ _ p _ err h]
  | ok r =>
    obtain ⟨fl1, s2⟩ := r
    rw [runM_bind_ok _ _ p _ fl1 s2 h]
    cases fl1 with
    | next e => cases D <;> rfl
    | ret v => rfl
    | cont e => rfl

/-- `coerce` twice is `coerce` once. -/
theorem coerce_idem (t : Ty) (x : Val) : coerce t (coerce t x) = coerce t x := by
  cases t <;> cases x <;> rfl

theorem try_ok {α : Type} {x : EvalM α} {g : Fault → Fault} {q : Program} {s : EvalState}
    {r : α × EvalState} (h : runM (tryCatch x (fun e => throw (g e))) q s = .ok r) : runM x q s = .ok r := by
  cases hx : runM x q s with
  | ok r1 => rw [runM_try_ok x _ q s r1 hx] at h; exact h
  | error e => rw [runM_try_error x _ q s e hx] at h; cases h

theorem lookup_append_out {q : String} : ∀ (L P : Env), q ∉ L.map Prod.fst → (L ++ P).lookup q = P.lookup q
  | [], _, _ => rfl
  | (k, w) :: L, P, h => by
    have hk : q ≠ k := fun e => h (by simp [e])
    have : (q == k) = false := by simpa using hk
    simp only [List.cons_append, List.lookup, this]
    exact lookup_append_out L P (fun hm => h (by simp [hm]))

theorem params_env (params : List (String × Ty)) (hc : CoerceId params) :
    ∀ vs : List Val, vs.length = params.length →
    (params.zip vs).map (fun x => (x.1.1, coerce x.1.2 x.2)) = (params.map Prod.fst).zip vs := by
  induction params with
  | nil => intro vs _; simp
  | cons x params ih =>
    intro vs hl
    cases vs with
    | nil => cases hl
    | cons v vs =>
      simp only [List.zip_cons_cons, List.map_cons]
      rw [hc x (by simp) v, ih (fun y hy => hc y (by simp [hy])) vs (by simpa using hl)]

/-! ### The statements -/

/-- The jump that replaces `return f(as)`: a `continue` with the parameters
bound to the arguments' values, from the state the arguments leave. -/
theorem jump_sim (hZ : ProbeZero) {ps : List String} {as : List Expr} {vs : List Val} {L P : Env}
    {m : Nat} {s sA : EvalState} (hL : Loc ps L) (hP : P.map Prod.fst = ps) (hnd : ps.Nodup)
    (hl : ps.length = as.length)
    (h : runM (as.mapM (evalExprD m (L ++ P))) p s = .ok (vs, sA)) :
    ∃ c, Sim (fun D => execBlockD D (L ++ P) (TailLoop.jump ps as)) p s c (.cont (L ++ ps.zip vs)) sA := by
  obtain ⟨hv, hdrop, hrun⟩ := eval_kept hZ p (L ++ P) m ps as vs s sA hl h
  have hLk : ∀ n ∈ L.map Prod.fst, n ∉ ps := by
    intro n hn
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hn
    exact hL x hx
  have hdropP : ∀ x ∈ (ps.zip as).zip vs, TailLoop.keepArg x.1 = false → P.lookup x.1.1 = some x.2 := by
    intro x hx hk
    have hin : x.1.1 ∈ ps := by
      have := List.of_mem_zip (List.of_mem_zip hx).1
      exact this.1
    rw [← lookup_append_out L P (fun hm => hLk _ hm hin)]
    exact hdrop x hx hk
  let kept := (((ps.zip as).zip vs).filter (fun x => TailLoop.keepArg x.1)).map (fun x => (x.1.1, x.2))
  have hkeptIn : ∀ x ∈ kept, x.1 ∈ ps := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact (List.of_mem_zip (List.of_mem_zip ((List.mem_filter.mp hy).1)).1).1
  have hfin : kept.foldl (fun E x => assignVar.go x.1 x.2 E) (L ++ P) = L ++ ps.zip vs := by
    rw [foldl_go_append L hLk kept P hkeptIn]
    rw [jump_env ps as vs P hP hnd hl hv hdropP]
  unfold TailLoop.jump
  simp only
  by_cases he : ((ps.zip as).filter TailLoop.keepArg).isEmpty = true
  · -- every argument is its parameter: just `continue`
    rw [if_pos he, List.nil_append]
    have hk0 : kept = [] := by
      have := hrun 0 m (Nat.le_refl m)
      rw [List.isEmpty_iff.mp he] at this
      have h2 : runM (([] : List (String × Expr)).mapM
          (fun (x : String × Expr) => match x with | (n, e) => do pure (n, ← evalExprD m (L ++ P) e)))
          p (shiftS s 0) = .ok ([], shiftS s 0) := rfl
      rw [h2] at this
      simp only [Except.ok.injEq, Prod.mk.injEq] at this
      exact this.1.symm
    have hsA : sA = s := by
      have := hrun 0 m (Nat.le_refl m)
      rw [List.isEmpty_iff.mp he] at this
      have h2 : runM (([] : List (String × Expr)).mapM
          (fun (x : String × Expr) => match x with | (n, e) => do pure (n, ← evalExprD m (L ++ P) e)))
          p (shiftS s 0) = .ok ([], shiftS s 0) := rfl
      rw [h2] at this
      simp only [Except.ok.injEq, Prod.mk.injEq] at this
      exact (shiftS_inj this.2).symm
    subst hsA
    rw [hk0] at hfin
    simp only [List.foldl_nil] at hfin
    refine ⟨0, fun K => ⟨2, fun D hD => ?_⟩⟩
    obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 + 1 := ⟨D - 2, by omega⟩
    try dsimp only
    rw [execBlock_cons]
    have e : execStmtD (D' + 1) (L ++ P) .continue_ = pure (.cont (L ++ P)) := rfl
    rw [e, runM_bind_ok _ _ p _ _ _ rfl, ← hfin]
    rfl
  · rw [if_neg he]
    refine ⟨1, fun K => ⟨m + 3, fun D hD => ?_⟩⟩
    obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 + 1 + 1 := ⟨D - 3, by omega⟩
    try dsimp only
    rw [List.singleton_append, execBlock_cons]
    have e : execStmtD (D' + 1 + 1) (L ++ P) (.assign ((ps.zip as).filter TailLoop.keepArg)) = (do
        tick
        let vs ← ((ps.zip as).filter TailLoop.keepArg).mapM fun (n, e) => do pure (n, ← evalExprD (D' + 1) (L ++ P) e)
        let env' ← vs.foldlM (fun env (n, v) => assignVar env n v) (L ++ P)
        pure (.next env')) := rfl
    rw [e, bind_assoc, runM_bind_ok _ _ p _ () (shiftS s K) (tick_shift p s K)]
    rw [bind_assoc, runM_bind_ok _ _ p _ _ (shiftS sA K) (hrun K (D' + 1) (by omega))]
    have hrunF := foldlM_assign_run p (shiftS sA K) kept (L ++ P)
      (fun x hx => by rw [List.map_append, hP]; exact List.mem_append_right _ (hkeptIn x hx))
    rw [bind_assoc, runM_bind_ok _ _ p _ _ (shiftS sA K) hrunF, hfin]
    show runM (pure (Flow.next (L ++ ps.zip vs)) >>= _) p (shiftS sA K) = _
    rw [runM_bind_ok _ _ p _ _ (shiftS sA K) rfl]
    show runM (execBlockD (D' + 1 + 1) (L ++ ps.zip vs) [Stmt.continue_]) p (shiftS sA K) = _
    rw [execBlock_cons]
    have e2 : execStmtD (D' + 1) (L ++ ps.zip vs) .continue_ = pure (.cont (L ++ ps.zip vs)) := rfl
    rw [e2, runM_bind_ok _ _ p _ _ (shiftS sA K) rfl]
    rfl


/-! ### `match` -/

/-- The arms the pass rewrites: same constructors and binders, bodies rewritten. -/
theorem armsOf_find (f : Lean.Name) (ps : List String) (c : String) :
    ∀ (arms arms' : List Arm), TailLoop.armsOf f ps arms = some arms' → bindsOkA ps arms = true →
    (arms.find? (fun | .mk ctor _ _ => ctor == c) = none → arms'.find? (fun | .mk ctor _ _ => ctor == c) = none) ∧
    ∀ c' bs b, arms.find? (fun | .mk ctor _ _ => ctor == c) = some (.mk c' bs b) →
      ∃ b', arms'.find? (fun | .mk ctor _ _ => ctor == c) = some (.mk c' bs b') ∧
        TailLoop.block f ps b = some b' ∧ bindsOkB ps b = true ∧ bs.all (fun x => !ps.contains x.2) = true
  | [], arms', h, _ => by
    simp only [TailLoop.armsOf, Option.some.injEq] at h
    subst h
    exact ⟨fun _ => rfl, fun _ _ _ h => by cases h⟩
  | .mk c0 bs0 b0 :: arms, arms', h, hb => by
    simp only [TailLoop.armsOf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b0', hb0, arms2, harms, rfl⟩ := h
    simp only [bindsOkA, Bool.and_eq_true] at hb
    obtain ⟨⟨hbs, hbb⟩, hba⟩ := hb
    obtain ⟨ih1, ih2⟩ := armsOf_find f ps c arms arms2 harms hba
    by_cases hc : c0 = c
    · subst hc
      refine ⟨fun h => by simp [List.find?] at h, fun c' bs b h => ?_⟩
      simp [List.find?] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨b0', by simp [List.find?], hb0, hbb, hbs⟩
    · have hcb : (c0 == c) = false := by simpa using hc
      refine ⟨fun h => ?_, fun c' bs b h => ?_⟩
      · simp only [List.find?, hcb] at h ⊢
        exact ih1 h
      · simp only [List.find?, hcb] at h ⊢
        exact ih2 c' bs b h

/-- The binders of a `match` arm, bound: fuel-free, and the parameters stay at the back. -/
theorem binds_run {ps : List String} {q : Program} (c : String) (fs : List (String × Val)) :
    ∀ (bs : List (String × String)) (env env' : Env) (s s1 : EvalState),
      bs.all (fun x => !ps.contains x.2) = true → Shape ps env →
      runM (bs.foldlM (init := env) fun env (f, l) =>
          match fs.lookup f with
          | some v => pure ((l, v) :: env)
          | none => failWith s!"a match on {c} binds {f}, which it does not have") q s = .ok (env', s1) →
      s1 = s ∧ Shape ps env'
  | [], env, env', s, s1, _, hsh, h => by cases h; exact ⟨rfl, hsh⟩
  | (f, l) :: bs, env, env', s, s1, hall, hsh, h => by
    simp only [List.foldlM_cons] at h
    simp only [List.all_cons, Bool.and_eq_true] at hall
    have hl : l ∉ ps := by simpa using hall.1
    cases hlk : fs.lookup f with
    | none =>
      rw [hlk] at h
      obtain ⟨_, _, h1, _⟩ := runM_bind_ok_inv h
      cases h1
    | some w =>
      rw [hlk] at h
      obtain ⟨e1, s2, h1, h⟩ := runM_bind_ok_inv h
      cases h1
      exact binds_run c fs bs _ env' s s1 hall.2 (shape_cons hsh hl w) h

theorem equiv_binds (c : String) (fs : List (String × Val)) (bs : List (String × String)) (env : Env) :
    Equiv (bs.foldlM (init := env) fun env (f, l) =>
          match fs.lookup f with
          | some v => pure ((l, v) :: env)
          | none => failWith s!"a match on {c} binds {f}, which it does not have") :=
  equiv_foldlM _ (fun e x => by
    obtain ⟨f, l⟩ := x
    exact equiv_bindField fs l f e _ (equiv_throw _)) bs env

/-! ### One step of depth -/

section Steps


theorem block_zero : BlockClaim p F B' 0 := by
  intro b b' env s s1 fl hT hb hsh h
  cases b with
  | cons st rest => rw [execBlock_zero_cons] at h; cases h
  | nil =>
    simp only [TailLoop.block, Option.some.injEq] at hT
    subst hT
    rw [execBlock_nil, runM_pure] at h
    cases h
    refine Or.inl ⟨0, fun K => ⟨0, fun D _ => by cases D <;> rfl⟩, ?_⟩
    intro e he
    rcases he with he | he <;> cases he
    exact hsh

theorem block_step {n : Nat} (hS : StmtClaim p F B' n) (hB : BlockClaim p F B' n) :
    BlockClaim p F B' (n + 1) := by
  intro b b' env s s1 fl hT hb hsh h
  cases b with
  | nil => exact block_zero p F B' [] b' env s s1 fl hT hb hsh (by rw [execBlock_nil] at h ⊢; exact h)
  | cons st rest =>
    simp only [TailLoop.block, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hT
    obtain ⟨a, ha, r', hr, rfl⟩ := hT
    simp only [bindsOkB, Bool.and_eq_true] at hb
    rw [execBlock_cons] at h
    obtain ⟨fl1, s', h1, h⟩ := runM_bind_ok_inv h
    have ho := hS st a env s s' fl1 ha hb.1 hsh h1
    cases fl1 with
    | next e =>
      rcases ho with ⟨c, hc, hsh1⟩ | ⟨v, hv, _⟩
      · exact out_seq p F B' hc (hB rest r' e s' s1 fl hr hb.2 (hsh1 e (Or.inl rfl)) h)
      · cases hv
    | ret v =>
      cases h
      exact out_stop p F B' (fun _ h => by cases h) ho
    | cont e =>
      cases h
      exact out_stop p F B' (fun _ h => by cases h) ho

theorem runLoop_succ (d : Nat) (env : Env) (b : List Stmt) : runLoopD (d + 1) env b = (do
    tick
    match ← scopedBlockD d env env b with
    | .ret v => pure (.ret v)
    | .next e | .cont e => runLoopD d e b) := rfl

/-- The loop's body is the pass's output for the function's body. -/
theorem loop_of_block {n : Nat} (hB' : TailLoop.block F.name (F.params.map Prod.fst) F.body = some B')
    (hbo : bindsOkB (F.params.map Prod.fst) F.body = true) (hB : BlockClaim p F B' n) :
    LoopClaim p F B' n := by
  intro P s s1 v hP h
  have hPl : P.length = (F.params.map Prod.fst).length := by rw [← hP, List.length_map]
  rcases hB F.body B' P s s1 (.ret v) hB' hbo (shape_params hP) h with
    ⟨c, hc, _⟩ | ⟨v0, hv0, L, Pn, s2, c1, c2, v', hL, hPn, hco, hb, hl⟩
  · refine ⟨c, v, rfl, fun K => ?_⟩
    obtain ⟨D1, h1⟩ := hc K
    refine ⟨D1 + 2, fun D hD => ?_⟩
    obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 + 1 := ⟨D - 2, by omega⟩
    try dsimp only
    rw [runLoop_succ, show K + (c + 1) = (K + c) + 1 by omega,
      runM_bind_ok _ _ p _ () _ (tick_shift p s (K + c))]
    have hs : runM (scopedBlockD (D' + 1) P P B') p (shiftS s (K + c)) = .ok (.ret v, shiftS s1 K) := by
      rw [scoped_succ, h1 D' (by omega)]; rfl
    rw [runM_bind_ok _ _ p _ _ _ hs]
    rfl
  · cases hv0
    refine ⟨c1 + c2, v', hco, fun K => ?_⟩
    obtain ⟨D2, h2⟩ := hl K
    obtain ⟨D1, h1⟩ := hb (K + c2)
    refine ⟨D1 + D2 + 2, fun D hD => ?_⟩
    obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 + 1 := ⟨D - 2, by omega⟩
    try dsimp only
    rw [runLoop_succ, show K + (c1 + c2 + 1) = (K + c2 + c1) + 1 by omega,
      runM_bind_ok _ _ p _ () _ (tick_shift p s (K + c2 + c1))]
    have hPnl : Pn.length = P.length := by rw [hPl, ← hPn, List.length_map]
    have hs : runM (scopedBlockD (D' + 1) P P B') p (shiftS s (K + c2 + c1)) =
        .ok (.cont Pn, shiftS s2 (K + c2)) := by
      rw [scoped_succ, h1 D' (by omega)]
      simp only [trimF, List.length_append, hPnl, Nat.add_sub_cancel]
      rw [List.drop_left]
    rw [runM_bind_ok _ _ p _ _ _ hs]
    exact h2 (D' + 1) (by omega)

/-- `TailLoop.stmt` on a statement it keeps. -/
theorem stmt_kept {f : Lean.Name} {ps : List String} {st : Stmt} {out : List Stmt}
    (h : TailLoop.stmt f ps st = some out) (hnot : ∀ c t e, st ≠ .if_ c t e)
    (hnotm : ∀ sc ty arms dd, st ≠ .match_ sc ty arms dd)
    (hnotr : ∀ as, st ≠ .return_ (.call f as)) : out = [st] := by
  cases st with
  | if_ c t e => exact absurd rfl (hnot c t e)
  | match_ sc ty arms dd => exact absurd rfl (hnotm sc ty arms dd)
  | return_ x =>
    cases x with
    | call g as =>
      unfold TailLoop.stmt at h
      by_cases hg : g = f
      · subst hg; exact absurd rfl (hnotr as)
      · have hgb : (g != f) = true := by simpa using hg
        split at h
        · cases h
        · try simp only [hgb, if_true] at h
          cases h; rfl
    | _ =>
      unfold TailLoop.stmt at h
      split at h
      · cases h; rfl
      · cases h
  | _ =>
    unfold TailLoop.stmt at h
    split at h
    · cases h; rfl
    · cases h

/-- A branch (an `if`'s, a `match` arm's or default): its block, in a scope. -/
theorem branch_out {n : Nat} (IH : ∀ m ≤ n, BlockClaim p F B' m ∧ LoopClaim p F B' m)
    {env inner : Env} {st' : Stmt} {bb bb' : List Stmt} {s sX s1 : EvalState} {fl : Flow}
    (hlen : (F.params.map Prod.fst).length ≤ env.length) (hsh : Shape (F.params.map Prod.fst) inner)
    (hbb : TailLoop.block F.name (F.params.map Prod.fst) bb = some bb')
    (hbo : bindsOkB (F.params.map Prod.fst) bb = true)
    (hrun : runM (scopedBlockD n env inner bb) p sX = .ok (fl, s1))
    (htr : ∀ K D, n ≤ D → runM (execStmtD (D + 1) env st') p (shiftS s K) =
      runM (scopedBlockD D env inner bb') p (shiftS sX K)) :
    Out p F B' [st'] env s fl s1 := by
  cases n with
  | zero => cases hrun
  | succ n' =>
    rw [scoped_succ] at hrun
    cases hr : runM (execBlockD n' inner bb) p sX with
    | error err => rw [hr] at hrun; cases hrun
    | ok r =>
      obtain ⟨flb, sb⟩ := r
      rw [hr] at hrun
      cases hrun
      have ho := (IH n' (by omega)).1 bb bb' inner sX s1 flb hbb hbo hsh hr
      exact outX_single p F B' (outX_transport p F B' 1 (n' + 1) htr (outX_scoped p F B' hlen ho))

theorem ctorOf_state {v : Val} {q : Program} {s s1 : EvalState} {r : String × List (String × Val)}
    (h : runM (ctorOf v) q s = .ok (r, s1)) : s1 = s := by
  unfold ctorOf at h
  split at h <;> first | (cases h; rfl) | skip
  all_goals (unfold refuse at h; cases h)

/-- The evaluator's `match`, as a function of its arms and default. -/
def matchRun (d : Nat) (env : Env) (scrut : Expr) (arms : List Arm) (dflt : Option (List Stmt)) :
    EvalM Flow := do
  tick
  let (c, fs) ← ctorOf (← evalExprD d env scrut)
  match arms.find? (fun | .mk ctor _ _ => ctor == c) with
  | some (.mk _ binds body) =>
    let env' ← binds.foldlM (init := env) fun env (f, l) =>
      match fs.lookup f with
      | some v => pure ((l, v) :: env)
      | none => failWith s!"a match on {c} binds {f}, which it does not have"
    scopedBlockD d env env' body
  | none =>
    match dflt with
    | some b => scopedBlockD d env env b
    | none => failWith s!"no arm of the match matches {c}"

theorem match_eq (d : Nat) (env : Env) (scrut : Expr) (ty : Ty) (arms : List Arm) (dflt : Option (List Stmt)) :
    execStmtD (d + 1) env (.match_ scrut ty arms dflt) = matchRun d env scrut arms dflt := rfl

theorem match_step (hZ : ProbeZero) {n : Nat} (IH : ∀ m ≤ n, BlockClaim p F B' m ∧ LoopClaim p F B' m)
    {sc : Expr} {ty : Ty} {arms : List Arm} {dd : Option (List Stmt)} {out : List Stmt} {env : Env}
    {s s1 : EvalState} {fl : Flow}
    (hT : TailLoop.stmt F.name (F.params.map Prod.fst) (.match_ sc ty arms dd) = some out)
    (hb : bindsOkS (F.params.map Prod.fst) (.match_ sc ty arms dd) = true)
    (hsh : Shape (F.params.map Prod.fst) env)
    (h : runM (execStmtD (n + 1) env (.match_ sc ty arms dd)) p s = .ok (fl, s1)) :
    Out p F B' out env s fl s1 := by
  have hT' : ∃ arms' dd', TailLoop.armsOf F.name (F.params.map Prod.fst) arms = some arms' ∧
      (∀ b, dd = some b → ∃ b', dd' = some b' ∧ TailLoop.block F.name (F.params.map Prod.fst) b = some b') ∧
      out = [.match_ sc ty arms' dd'] := by
    unfold TailLoop.stmt at hT
    split at hT
    · cases hT
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at hT
    obtain ⟨arms', ha, hT⟩ := hT
    cases dd with
    | none =>
      try simp only [Option.some.injEq] at hT
      refine ⟨arms', none, ha, ?_, hT.symm⟩
      intro b h; cases h
    | some b =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hT
      obtain ⟨b', hb', hT⟩ := hT
      refine ⟨arms', some b', ha, ?_, hT.symm⟩
      intro b0 h; cases h; exact ⟨b', rfl, hb'⟩
  obtain ⟨arms', dd', ha, hdd, rfl⟩ := hT'
  obtain ⟨hba, hbd⟩ := bindsOkS_match hb
  have hlen := shape_length hsh
  rw [match_eq] at h
  unfold matchRun at h
  obtain ⟨_, sT, htick, h1⟩ := runM_bind_ok_inv h
  clear h
  obtain ⟨sv, sS, hsc, h2⟩ := runM_bind_ok_inv h1
  clear h1
  obtain ⟨⟨c, fs⟩, sK, hctor, h⟩ := runM_bind_ok_inv h2
  clear h2
  dsimp only at h
  have hsK : sK = sS := ctorOf_state hctor
  subst hsK
  have hsT := tick_state htick
  -- the loop's `match`, up to the arm
  have pre : ∀ K D, n ≤ D → ∀ (arms2 : List Arm) (dd2 : Option (List Stmt)),
      runM (execStmtD (D + 1) env (.match_ sc ty arms2 dd2)) p (shiftS s K) =
      runM (match arms2.find? (fun | .mk ctor _ _ => ctor == c) with
        | some (.mk _ binds body) => do
          let env' ← binds.foldlM (init := env) fun env (f, l) =>
            match fs.lookup f with
            | some v => pure ((l, v) :: env)
            | none => failWith s!"a match on {c} binds {f}, which it does not have"
          scopedBlockD D env env' body
        | none =>
          match dd2 with
          | some b => scopedBlockD D env env b
          | none => failWith s!"no arm of the match matches {c}") p (shiftS sK K) := by
    intro K D hD arms2 dd2
    rw [match_eq]
    unfold matchRun
    rw [runM_bind_ok _ _ p _ () (shiftS sT K)
      (by rw [hsT, shiftS_add, show 1 + K = K + 1 by omega]; exact tick_shift p sT K)]
    rw [runM_bind_ok _ _ p _ sv (shiftS sK K) (expr_run hZ hsc hD K)]
    rw [runM_bind_ok _ _ p _ (c, fs) (shiftS sK K) (equiv_run equiv_ctorOf hctor K)]
  obtain ⟨hnone, hsome⟩ := armsOf_find F.name (F.params.map Prod.fst) c arms arms' ha hba
  revert h
  cases hf : arms.find? (fun | .mk ctor _ _ => ctor == c) with
  | some arm =>
    intro h
    obtain ⟨c', bs, body⟩ := arm
    dsimp only at h
    obtain ⟨body', hf', hbody, hbo, hbs⟩ := hsome c' bs body hf
    obtain ⟨env', sF, hfold, hb2⟩ := runM_bind_ok_inv (f := fun env' => scopedBlockD n env env' body) h
    obtain ⟨rfl, hsh'⟩ := binds_run c fs bs env env' sK sF hbs hsh hfold
    refine branch_out p F B' IH hlen hsh' hbody hbo hb2 (fun K D hD => ?_)
    rw [pre K D hD, hf']
    simp only
    rw [runM_bind_ok _ _ p _ env' (shiftS sF K) (equiv_run (equiv_binds c fs bs env) hfold K)]
  | none =>
    intro h
    have hf' := hnone hf
    cases dd with
    | none => cases h
    | some b =>
      obtain ⟨b', rfl, hb'⟩ := hdd b rfl
      simp only [Option.all] at hbd
      refine branch_out p F B' IH hlen hsh hb' hbd h (fun K D hD => ?_)
      rw [pre K D hD, hf']

theorem ret_step (hZ : ProbeZero) (hF : p.fns[F.name]? = some F) (hcoe : CoerceId F.params)
    (hnd : (F.params.map Prod.fst).Nodup) {n : Nat}
    (IH : ∀ m ≤ n, BlockClaim p F B' m ∧ LoopClaim p F B' m)
    {as : List Expr} {out : List Stmt} {env : Env} {s s1 : EvalState} {fl : Flow}
    (hT : TailLoop.stmt F.name (F.params.map Prod.fst) (.return_ (.call F.name as)) = some out)
    (hsh : Shape (F.params.map Prod.fst) env)
    (h : runM (execStmtD (n + 1) env (.return_ (.call F.name as))) p s = .ok (fl, s1)) :
    Out p F B' out env s fl s1 := by
  -- the pass: the jump
  have hT' : as.length = (F.params.map Prod.fst).length ∧
      out = TailLoop.jump (F.params.map Prod.fst) as := by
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
  have e1 : execStmtD (n + 1) env (.return_ (.call F.name as)) =
      (do pure (.ret (← evalExprD n env (.call F.name as)))) := rfl
  rw [e1] at h
  obtain ⟨w0, sR, hcall, h⟩ := runM_bind_ok_inv h
  cases h
  cases n with
  | zero => cases hcall
  | succ n1 =>
  have e2 : evalExprD (n1 + 1) env (.call F.name as) = (do
      let vs ← as.mapM (evalExprD n1 env)
      let q ← read
      match q.fns[F.name]? with
      | some dec => callFnD n1 dec vs
      | none => refuse s!"call of {F.name.toString}" "no function of that name in the program") := rfl
  rw [e2] at hcall
  obtain ⟨vs, sA, hargs, hcall⟩ := runM_bind_ok_inv hcall
  obtain ⟨q, sA', hq, hcall⟩ := runM_bind_ok_inv hcall
  have hq' : q = p ∧ sA' = sA := by cases hq; exact ⟨rfl, rfl⟩
  obtain ⟨hq1, hq2⟩ := hq'
  subst q
  subst sA'
  try dsimp only at hcall
  rw [hF] at hcall
  try dsimp only at hcall
  cases n1 with
  | zero => cases hcall
  | succ n2 =>
  have e3 : callFnD (n2 + 1) F vs = (do
      tick
      if F.params.length != vs.length then
        failWith s!"{F.name} takes {F.params.length} arguments, given {vs.length}"
      try
        let env := (F.params.zip vs).map fun ((n, t), v) => (n, coerce t v)
        runBodyD n2 env F.ret F.body
      catch e =>
        throw { e with path := e.path ++ [F.name.toString] }) := rfl
  rw [e3] at hcall
  obtain ⟨_, sT, htick, hcall⟩ := runM_bind_ok_inv hcall
  dsimp only at hcall
  split at hcall
  · obtain ⟨_, _, hf, _⟩ := runM_bind_ok_inv hcall
    cases hf
  rename_i hne
  have hvl : F.params.length = vs.length := by simpa using hne
  have hbodyrun := try_ok hcall
  cases n2 with
  | zero => cases hbodyrun
  | succ n3 =>
  have e4 : runBodyD (n3 + 1) ((F.params.zip vs).map fun ((n, t), v) => (n, coerce t v)) F.ret F.body = (do
      match ← execBlockD n3 ((F.params.zip vs).map fun ((n, t), v) => (n, coerce t v)) F.body with
      | .ret v => pure (coerce F.ret v)
      | .next _ => failWith "a body ended without returning"
      | .cont _ => failWith "continue outside a loop") := rfl
  rw [e4] at hbodyrun
  obtain ⟨flb, sB, hbody, hret⟩ := runM_bind_ok_inv hbodyrun
  cases flb with
  | next _ => cases hret
  | cont _ => cases hret
  | ret w =>
  cases hret
  have henv : ((F.params.zip vs).map fun ((n, t), v) => (n, coerce t v)) = (F.params.map Prod.fst).zip vs := by
    rw [← params_env F.params hcoe vs hvl.symm]
  rw [henv] at hbody
  have hPk : ((F.params.map Prod.fst).zip vs).map Prod.fst = F.params.map Prod.fst :=
    List.map_fst_zip (by simp; omega)
  obtain ⟨c, v', hco, hloop⟩ := (IH n3 (by omega)).2 _ sT s1 w hPk hbody
  obtain ⟨L, P, rfl, hL, hP⟩ := hsh
  obtain ⟨c1, hj⟩ := jump_sim p hZ hL hP hnd hl.symm hargs
  refine Or.inr ⟨_, rfl, L, _, sA, c1, c, v', hL, hPk, ?_, hj, ?_⟩
  · rw [hco, coerce_idem]
  · have hsA := tick_state htick
    intro K
    obtain ⟨D0, h0⟩ := hloop K
    refine ⟨D0, fun D hD => ?_⟩
    rw [hsA, shiftS_add, show 1 + (K + c) = K + (c + 1) by omega]
    exact h0 D hD

theorem stmt_step (hZ : ProbeZero) (hF : p.fns[F.name]? = some F) (hcoe : CoerceId F.params)
    (hnd : (F.params.map Prod.fst).Nodup) {n : Nat}
    (IH : ∀ m ≤ n, BlockClaim p F B' m ∧ LoopClaim p F B' m) :
    StmtClaim p F B' (n + 1) := by
  intro st out env s s1 fl hT hb hsh h
  by_cases hif : ∃ c t e, st = .if_ c t e
  · obtain ⟨c, t, e, rfl⟩ := hif
    unfold TailLoop.stmt at hT
    split at hT
    · cases hT
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hT
    obtain ⟨t', ht, e', he, rfl⟩ := hT
    simp only [bindsOkS, Bool.and_eq_true] at hb
    have e1 : ∀ D b1 b2, execStmtD (D + 1) env (.if_ c b1 b2) = (do
        tick
        match ← evalExprD D env c with
        | .bool true => scopedBlockD D env env b1
        | .bool false => scopedBlockD D env env b2
        | v => failWith s!"an if on {v.describe}") := fun _ _ _ => rfl
    rw [e1] at h
    obtain ⟨_, sT, hT1, h⟩ := runM_bind_ok_inv h
    obtain ⟨cv, sC, hc, h⟩ := runM_bind_ok_inv h
    have hsT := tick_state hT1
    have hlen := shape_length hsh
    have htr : ∀ K D, n ≤ D →
        runM (execStmtD (D + 1) env (.if_ c t' e')) p (shiftS s K) =
          runM (match cv with
            | .bool true => scopedBlockD D env env t'
            | .bool false => scopedBlockD D env env e'
            | v => failWith s!"an if on {v.describe}") p (shiftS sC K) := by
      intro K D hD
      rw [e1, runM_bind_ok _ _ p _ () (shiftS sT K)
          (by rw [hsT, shiftS_add, show 1 + K = K + 1 by omega]; exact tick_shift p sT K),
        runM_bind_ok _ _ p _ cv (shiftS sC K) (expr_run hZ hc hD K)]
    cases cv with
    | bool bv =>
      cases bv with
      | true => exact branch_out p F B' IH hlen hsh ht hb.1 h htr
      | false => exact branch_out p F B' IH hlen hsh he hb.2 h htr
    | _ => cases h
  by_cases hm : ∃ sc ty arms dd, st = .match_ sc ty arms dd
  · obtain ⟨sc, ty, arms, dd, rfl⟩ := hm
    exact match_step p F B' hZ IH hT hb hsh h
  by_cases hr : ∃ as, st = .return_ (.call F.name as)
  · obtain ⟨as, rfl⟩ := hr
    exact ret_step p F B' hZ hF hcoe hnd IH hT hsh h
  · have hk := stmt_kept hT (fun c t e he => hif ⟨c, t, e, he⟩)
      (fun sc ty arms dd he => hm ⟨sc, ty, arms, dd, he⟩) (fun as he => hr ⟨as, he⟩)
    subst hk
    exact out_kept p F B' hZ hb hsh (fun c t e he => hif ⟨c, t, e, he⟩)
      (fun sc ty arms dd he => hm ⟨sc, ty, arms, dd, he⟩) h

theorem stmt_zero : StmtClaim p F B' 0 := by
  intro st out env s s1 fl _ _ _ h
  cases h

theorem loop_zero : LoopClaim p F B' 0 := by
  intro P s s1 v _ h
  cases hb : F.body with
  | nil => rw [hb, execBlock_nil, runM_pure] at h; cases h
  | cons st rest => rw [hb, execBlock_zero_cons] at h; cases h

/-- Every depth: the loop returns what the body returns. -/
theorem claims (hZ : ProbeZero) (hF : p.fns[F.name]? = some F) (hcoe : CoerceId F.params)
    (hnd : (F.params.map Prod.fst).Nodup)
    (hB' : TailLoop.block F.name (F.params.map Prod.fst) F.body = some B')
    (hbo : bindsOkB (F.params.map Prod.fst) F.body = true) :
    ∀ n, (∀ m ≤ n, BlockClaim p F B' m ∧ LoopClaim p F B' m) ∧ StmtClaim p F B' n
  | 0 => ⟨fun m hm => by
      have : m = 0 := by omega
      subst this
      exact ⟨block_zero p F B', loop_zero p F B'⟩, stmt_zero p F B'⟩
  | n + 1 => by
    obtain ⟨IH, hS⟩ := claims hZ hF hcoe hnd hB' hbo n
    have hBn := block_step p F B' hS (IH n (Nat.le_refl n)).1
    refine ⟨fun m hm => ?_, stmt_step p F B' hZ hF hcoe hnd IH⟩
    rcases Nat.lt_or_ge m (n + 1) with h | h
    · exact IH m (by omega)
    · have : m = n + 1 := by omega
      subst this
      exact ⟨hBn, loop_of_block p F B' hB' hbo hBn⟩

end Steps

end Sim

/-! ## The theorems -/

/-- **The self tail call loop preserves meaning.** If `tailLoopBody` turns
the body of `F` into `F'.body` (and `F'` has `F`'s parameters and result
type), then whenever a call of `F` in a program that holds `F` returns `v`
(at depth `d`, from `s`, ending in `s1`), the call of `F'` on the same
arguments returns `v` too, from `s` with `c` more units of fuel and any
large enough depth, ending in `s1`. -/
theorem tailLoop_sound (hZ : ProbeZero) (p : Program) (F F' : FnDecl)
    (hF : p.fns[F.name]? = some F) (hcoe : CoerceId F.params) (hnd : (F.params.map Prod.fst).Nodup)
    (hbo : bindsOkB (F.params.map Prod.fst) F.body = true)
    (hT : tailLoopBody F.name (F.params.map Prod.fst) F.body = some F'.body)
    (hps : F'.params = F.params) (hret : F'.ret = F.ret)
    (args : List Val) (d : Nat) (s s1 : EvalState) (v : Val)
    (h : runM (callFnD d F args) p s = .ok (v, s1)) :
    ∃ c, ∀ K, ∃ D0, ∀ D, D0 ≤ D → runM (callFnD D F' args) p (shiftS s (K + c)) = .ok (v, shiftS s1 K) := by
  -- the pass
  obtain ⟨B', hB', hbody'⟩ : ∃ B', TailLoop.block F.name (F.params.map Prod.fst) F.body = some B' ∧
      F'.body = [.loop B'] := by
    unfold tailLoopBody tailLoopBody.tailLoopInner at hT
    split at hT
    · cases hT
    · cases hb : TailLoop.block F.name (F.params.map Prod.fst) F.body with
      | none => rw [hb] at hT; cases hT
      | some B' => rw [hb] at hT; simp only [Option.map_some, Option.some.injEq] at hT; exact ⟨B', rfl, hT.symm⟩
  -- the original call
  have callEq : ∀ (G : FnDecl) (n : Nat), callFnD (n + 1) G args = (do
      tick
      if G.params.length != args.length then
        failWith s!"{G.name} takes {G.params.length} arguments, given {args.length}"
      try
        let env := (G.params.zip args).map fun ((n, t), v) => (n, coerce t v)
        runBodyD n env G.ret G.body
      catch e =>
        throw { e with path := e.path ++ [G.name.toString] }) := fun _ _ => rfl
  have bodyEq : ∀ (env : Env) (ret : Ty) (body : List Stmt) (n : Nat), runBodyD (n + 1) env ret body = (do
      match ← execBlockD n env body with
      | .ret v => pure (coerce ret v)
      | .next _ => failWith "a body ended without returning"
      | .cont _ => failWith "continue outside a loop") := fun _ _ _ _ => rfl
  cases d with
  | zero => cases h
  | succ d1 =>
  rw [callEq] at h
  obtain ⟨_, sT, htick, h⟩ := runM_bind_ok_inv h
  dsimp only at h
  split at h
  · obtain ⟨_, _, hf, _⟩ := runM_bind_ok_inv h
    cases hf
  rename_i hne
  have hvl : F.params.length = args.length := by simpa using hne
  have hb := try_ok h
  cases d1 with
  | zero => cases hb
  | succ d2 =>
  rw [bodyEq] at hb
  obtain ⟨flb, sB, hrun, hret'⟩ := runM_bind_ok_inv hb
  cases flb with
  | next _ => cases hret'
  | cont _ => cases hret'
  | ret w =>
  cases hret'
  let env0 := (F.params.zip args).map fun ((n, t), v) => (n, coerce t v)
  have hk : env0.map Prod.fst = F.params.map Prod.fst := by
    simp only [env0, List.map_map]
    have : (Prod.fst ∘ fun (x : (String × Ty) × Val) => match x with | ((n, t), v) => (n, coerce t v)) =
        (Prod.fst ∘ Prod.fst) := by funext x; obtain ⟨⟨n, t⟩, v⟩ := x; rfl
    rw [this, ← List.map_map, List.map_fst_zip (by omega)]
  obtain ⟨hL, _⟩ := claims p F B' hZ hF hcoe hnd hB' hbo d2
  obtain ⟨c, v', hco, hloop⟩ := (hL d2 (Nat.le_refl d2)).2 env0 sT s1 w hk hrun
  have hsT := tick_state htick
  refine ⟨c + 1, fun K => ?_⟩
  obtain ⟨D0, h0⟩ := hloop K
  refine ⟨D0 + 4, fun D hD => ?_⟩
  obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 + 1 + 1 + 1 := ⟨D - 4, by omega⟩
  try dsimp only
  -- `s` is `sT` with the tick's unit: the tick leaves the loop's budget
  have htk : runM tick p (shiftS s (K + (c + 1))) = .ok ((), shiftS sT (K + (c + 1))) := by
    rw [hsT, shiftS_add, show 1 + (K + (c + 1)) = (K + (c + 1)) + 1 by omega]
    exact tick_shift p sT _
  rw [callEq, hps, hret, hbody', runM_bind_ok _ _ p _ () _ htk]
  dsimp only
  have hne' : (F.params.length != args.length) = false := by simp [hvl]
  rw [hne']
  simp only [Bool.false_eq_true, ite_false]
  -- the body `[loop B']`
  have hloopRun : runM (runLoopD D' env0 B') p (shiftS sT (K + (c + 1))) = .ok (.ret v', shiftS s1 K) :=
    h0 D' (by omega)
  have hblock : runM (execBlockD (D' + 1 + 1) env0 [.loop B']) p (shiftS sT (K + (c + 1))) =
      .ok (.ret v', shiftS s1 K) := by
    have e : execStmtD (D' + 1) env0 (.loop B') = runLoopD D' env0 B' := rfl
    exact single_block (by rw [e]; exact hloopRun)
  have hbody2 : runM (runBodyD (D' + 1 + 1 + 1) env0 F.ret [.loop B']) p (shiftS sT (K + (c + 1))) =
      .ok (coerce F.ret v', shiftS s1 K) := by
    rw [bodyEq, runM_bind_ok _ _ p _ _ _ hblock]; rfl
  rw [runM_try_ok _ _ p _ _ hbody2, hco]

/-- The same, for `evalCall`: if the program holds `F` and the loop `F'`
(under its own name), and `F` returns `v` on `args` with `fuel` units, then
`F'` returns `v` on `args` with some larger budget. -/
theorem tailLoop_evalCall (hZ : ProbeZero) (p : Program) (F F' : FnDecl)
    (hF : p.fns[F.name]? = some F) (hF' : p.fns[F'.name]? = some F')
    (hcoe : CoerceId F.params) (hnd : (F.params.map Prod.fst).Nodup)
    (hbo : bindsOkB (F.params.map Prod.fst) F.body = true)
    (hT : tailLoopBody F.name (F.params.map Prod.fst) F.body = some F'.body)
    (hps : F'.params = F.params) (hret : F'.ret = F.ret)
    (args : List Val) (fuel : Nat) (v : Val) (h : evalCall p F.name args fuel = .ok v) :
    ∃ fuel', evalCall p F'.name args fuel' = .ok v := by
  unfold evalCall at h
  rw [hF] at h
  simp only at h
  cases hr : ((callFnD (depthBound p fuel) F args).run p).run { fuel } with
  | error e => rw [hr] at h; cases h
  | ok r =>
    obtain ⟨w, s1⟩ := r
    rw [hr] at h
    cases h
    obtain ⟨c, hc⟩ := tailLoop_sound hZ p F F' hF hcoe hnd hbo hT hps hret args _ _ _ _ hr
    obtain ⟨D0, h0⟩ := hc 0
    have h1 := h0 D0 (Nat.le_refl _)
    refine ⟨fuel + c + D0, ?_⟩
    have hdep : D0 ≤ depthBound p (fuel + c + D0) := by
      unfold depthBound
      calc D0 ≤ fuel + c + D0 + 1 := by omega
        _ ≤ (fuel + c + D0 + 1) * (p.nodes + 8) := Nat.le_mul_of_pos_right _ (by omega)
    have hG := (inv_all hZ D0).2.1 F' args D0 (depthBound p (fuel + c + D0)) p
      (shiftS { fuel } (0 + c)) D0 (Nat.le_refl _) hdep (nf_ok h1)
    have hs : shiftS (shiftS ({ fuel } : EvalState) (0 + c)) D0 = { fuel := fuel + c + D0 } := by
      simp only [shiftS]; congr 1; omega
    rw [hs, h1] at hG
    unfold evalCall
    rw [hF']
    simp only
    show (match runM (callFnD (depthBound p (fuel + c + D0)) F' args) p { fuel := fuel + c + D0 } with
      | Except.ok (v, _) => Except.ok v
      | Except.error e => Except.error e) = _
    rw [hG]
    rfl

end Correctness.Passes.TailLoopProof

#print axioms Correctness.Passes.TailLoopProof.tailLoop_sound
#print axioms Correctness.Passes.TailLoopProof.tailLoop_evalCall
