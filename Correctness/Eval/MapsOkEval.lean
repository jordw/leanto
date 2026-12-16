import Correctness.Eval.MapsOkPrims

/-!
# The evaluator keeps `MapsOk`

`evalD_mapsOk d`: at depth index `d`, every evaluation function of the
evaluator (Leanto/IR/Eval.lean) returns a value, an environment or a flow in
which every map is well formed, when the environment and the arguments it
starts from are. `evalCall_mapsOk`: so does `evalCall` on arguments that are.

A backend that needs `MapsOk` of a primitive's arguments (its link reads a map
through `Std`'s lemmas) gets it from `evalExprD_mapsOk`: the arguments are the
values of expressions in an environment that is `MapsOk`.
-/

namespace Correctness.Eval.MapsOk

open Leanto.IR Leanto.IR.Eval Correctness.Eval

/-- Every value an environment binds is `MapsOk`. -/
def EnvOk (env : Env) : Prop := ∀ p ∈ env, MapsOk p.2

theorem coerce_ok {t : Ty} {v : Val} (h : MapsOk v) : MapsOk (coerce t v) := by
  unfold coerce
  split <;> simp_all

@[simp] theorem coerce_iff {t : Ty} {v : Val} : MapsOk (coerce t v) ↔ MapsOk v := by
  unfold coerce
  split <;> simp_all

theorem envOk_nil : EnvOk [] := by simp [EnvOk]

theorem envOk_cons {n : String} {v : Val} {env : Env} (hv : MapsOk v) (he : EnvOk env) :
    EnvOk ((n, v) :: env) := by
  intro p hp
  simp only [List.mem_cons] at hp
  rcases hp with rfl | hp
  · exact hv
  · exact he p hp

theorem envOk_append {a b : Env} (ha : EnvOk a) (hb : EnvOk b) : EnvOk (a ++ b) := by
  intro p hp
  rcases List.mem_append.mp hp with h | h
  · exact ha p h
  · exact hb p h

theorem envOk_drop {env : Env} (he : EnvOk env) (k : Nat) : EnvOk (env.drop k) :=
  fun p hp => he p (List.mem_of_mem_drop hp)

theorem envOk_bind {ps : List (String × Ty)} {args : List Val} (ha : ∀ a ∈ args, MapsOk a) :
    EnvOk ((ps.zip args).map fun x => (x.1.1, coerce x.1.2 x.2)) := by
  intro p hp
  obtain ⟨⟨⟨n, t⟩, v⟩, hm, rfl⟩ := List.mem_map.mp hp
  simpa using ha v (mem_zip_right hm)

theorem envOk_of_fn {ps : List (String × Ty)} {r : Ty} {b : List Stmt} {env : Env}
    (h : MapsOk (.fn ps r b env)) : EnvOk env := fn_iff.mp h

theorem ok_flow_next' (env : Env) : Okay.ok (Flow.next env) ↔ EnvOk env := Iff.rfl
theorem ok_flow_cont' (env : Env) : Okay.ok (Flow.cont env) ↔ EnvOk env := Iff.rfl

theorem litVal_ok (l : Lit) : MapsOk (litVal l) := by
  cases l <;> simp [litVal]

theorem post_lookupVar {env : Env} (he : EnvOk env) (n : String) : Post (lookupVar env n) := by
  unfold lookupVar
  split
  · exact post_failWith _
  · rename_i v _ hv
    obtain ⟨k, hk⟩ := mem_of_lookup hv
    exact post_pure (he _ hk)
  · exact post_failWith _

theorem assignVar_go_ok {n : String} {v : Val} (hv : MapsOk v) :
    ∀ env : Env, EnvOk env → EnvOk (assignVar.go n v env)
  | [], _ => by simp [assignVar.go, EnvOk]
  | (k, w) :: rest, h => by
    simp only [EnvOk, List.mem_cons, forall_eq_or_imp] at h
    simp only [assignVar.go]
    split
    · intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact hv
      · exact h.2 p hp
    · intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact h.1
      · exact assignVar_go_ok hv rest h.2 p hp

theorem ok_env (env : Env) : Okay.ok env ↔ EnvOk env := by
  simp [EnvOk]

theorem ok_bind_field {env : Env} {fs : List (String × Val)} {k n : String} {w : Val}
    (he : Okay.ok env) (hfs : ∀ p ∈ fs, MapsOk p.2) (hl : fs.lookup k = some w) :
    Okay.ok ((n, w) :: env) := by
  exact (ok_env _).mpr (envOk_cons (mapsOk_of_lookup hfs hl) ((ok_env _).mp he))

theorem post_assignVar {env : Env} (he : EnvOk env) (n : String) {v : Val} (hv : MapsOk v) :
    Post (assignVar env n v) := by
  unfold assignVar
  intro p s a s' hr
  simp only [bind] at hr
  split at hr
  · cases hr
  · cases hr
    exact (ok_env _).mpr (assignVar_go_ok hv env he)

theorem post_fieldOf {v : Val} (h : MapsOk v) (f : String) : Post (fieldOf v f) := by
  unfold fieldOf
  split
  · split
    · rename_i w hw
      obtain ⟨k, hk⟩ := mem_of_lookup hw
      exact post_pure ((rec_iff.mp h) _ hk)
    · exact post_failWith _
  all_goals first | exact post_failWith _ | exact post_pure (by simp_all)

theorem post_ctorOf {v : Val} (h : MapsOk v) : Post (ctorOf v) := by
  unfold ctorOf
  split
  all_goals first | exact post_refuse _ _ | (apply post_pure; simp_all <;> assumption)

theorem post_tick : Post tick := post_trivial

theorem post_depthExhausted {α : Type} [Okay α] : Post (depthExhausted : EvalM α) :=
  post_failWith _

/-- What the evaluation functions keep at depth index `d`. -/
def EvalOk (d : Nat) : Prop :=
  (∀ env e, EnvOk env → Post (evalExprD d env e)) ∧
  (∀ dec args, (∀ a ∈ args, MapsOk a) → Post (callFnD d dec args)) ∧
  (∀ fv args, MapsOk fv → (∀ a ∈ args, MapsOk a) → Post (applyValD d fv args)) ∧
  (∀ env ret body, EnvOk env → Post (runBodyD d env ret body)) ∧
  (∀ outer inner b, EnvOk outer → EnvOk inner → Post (scopedBlockD d outer inner b)) ∧
  (∀ env b, EnvOk env → Post (execBlockD d env b)) ∧
  (∀ env st, EnvOk env → Post (execStmtD d env st)) ∧
  (∀ env b, EnvOk env → Post (runLoopD d env b))

/-- A side condition of the evaluator step, by search (`ev_res` tries the direct lemmas first). -/
macro "ev_side" : tactic => `(tactic| first
  | assumption
  | (simp only [EnvOk, List.mem_cons, forall_eq_or_imp] at *; simp_all [litVal_ok]; done)
  | (exact envOk_bind ‹_›)
  | (exact envOk_append (envOk_of_fn ‹_›) (envOk_bind ‹_›))
  | (refine ok_bind_field ?_ ?_ ‹List.lookup _ _ = some _› <;> (simp_all <;> assumption); done)
  | ((try simp only [ok_flow_next', ok_flow_cont', ok_flow_ret, ok_val] at *);
     solve_by_elim (maxDepth := 3) [envOk_cons, envOk_append, envOk_drop, envOk_bind, envOk_of_fn,
       envOk_nil, coerce_iff.mpr, litVal_ok]; done)
  | (mo_close; done))

/-- A side condition of `ev_fast`: the lemma for its shape, else `ev_side`. -/
macro "ev_res" : tactic => `(tactic| first
  | exact ‹_›
  | exact litVal_ok _
  | exact coerce_ok ‹_›
  | exact envOk_bind ‹_›
  | exact envOk_append (envOk_of_fn ‹_›) (envOk_bind ‹_›)
  | exact envOk_cons (coerce_ok ‹_›) ‹_›
  | exact envOk_cons ‹_› ‹_›
  | exact envOk_drop ‹_› _
  | ev_side)

/-- One step of the evaluator under `MapsOk` (see `evalD_mapsOk`): each
function the step calls by its hypothesis or lemma, its side conditions left
as goals for `ev_res`. -/
macro "ev_fast_step " hE:ident hC:ident hA:ident hR:ident hS:ident hB:ident hSt:ident hL:ident :
    tactic => `(tactic| first
  | exact post_trivial
  | exact post_throw _
  | exact post_failWith _
  | exact post_refuse _ _
  | exact post_depthExhausted
  | refine post_pure ?_
  | refine post_lookupVar ?_ _
  | refine post_fieldOf ?_ _
  | refine post_ctorOf ?_
  | refine post_assignVar ?_ _ ?_
  | refine $hE _ _ ?_
  | refine $hC _ _ ?_
  | refine $hA _ _ ?_ ?_
  | refine $hR _ _ _ ?_
  | refine $hS _ _ _ ?_ ?_
  | refine $hB _ _ ?_
  | refine $hSt _ _ ?_
  | refine $hL _ _ ?_
  | refine evalPrim_mapsOk _ (fun f xs hf hxs => $hA f xs hf hxs) _ _ ?_
  | refine post_tryCatch ?_ (fun _ => ?_)
  | refine post_mapM (fun _ _ => ?_) _ ?_
  | refine post_foldlM (fun _ _ _ _ => ?_) _ _ ?_ ?_
  | refine post_bind ?_ (fun _ _ => ?_)
  | split
  | (intros; split)
  | ev_res)

/-- `ev_fast_step` as long as it applies. -/
macro "ev_fast " hE:ident hC:ident hA:ident hR:ident hS:ident hB:ident hSt:ident hL:ident :
    tactic => `(tactic| repeat' ev_fast_step $hE $hC $hA $hR $hS $hB $hSt $hL)

set_option maxHeartbeats 2000000 in
theorem step_evalExprD {d : Nat} (ih : EvalOk d) :
    ∀ env e, EnvOk env → Post (evalExprD (d+1) env e) := by
  obtain ⟨hE, hC, hA, hR, hS, hB, hSt, hL⟩ := ih
  intros
  unfold evalExprD; try dsimp only
  ev_fast hE hC hA hR hS hB hSt hL

set_option maxHeartbeats 2000000 in
theorem step_callFnD {d : Nat} (ih : EvalOk d) :
    ∀ dec args, (∀ a ∈ args, MapsOk a) → Post (callFnD (d+1) dec args) := by
  obtain ⟨hE, hC, hA, hR, hS, hB, hSt, hL⟩ := ih
  intros
  unfold callFnD; try dsimp only
  ev_fast hE hC hA hR hS hB hSt hL

set_option maxHeartbeats 2000000 in
theorem step_applyValD {d : Nat} (ih : EvalOk d) :
    ∀ fv args, MapsOk fv → (∀ a ∈ args, MapsOk a) → Post (applyValD (d+1) fv args) := by
  obtain ⟨hE, hC, hA, hR, hS, hB, hSt, hL⟩ := ih
  intros
  unfold applyValD; try dsimp only
  ev_fast hE hC hA hR hS hB hSt hL

set_option maxHeartbeats 2000000 in
theorem step_runBodyD {d : Nat} (ih : EvalOk d) :
    ∀ env ret body, EnvOk env → Post (runBodyD (d+1) env ret body) := by
  obtain ⟨hE, hC, hA, hR, hS, hB, hSt, hL⟩ := ih
  intros
  unfold runBodyD; try dsimp only
  ev_fast hE hC hA hR hS hB hSt hL

set_option maxHeartbeats 2000000 in
theorem step_scopedBlockD {d : Nat} (ih : EvalOk d) :
    ∀ outer inner b, EnvOk outer → EnvOk inner → Post (scopedBlockD (d+1) outer inner b) := by
  obtain ⟨hE, hC, hA, hR, hS, hB, hSt, hL⟩ := ih
  intros
  unfold scopedBlockD; try dsimp only
  ev_fast hE hC hA hR hS hB hSt hL

set_option maxHeartbeats 2000000 in
theorem step_execBlockD {d : Nat} (ih : EvalOk d) :
    ∀ env b, EnvOk env → Post (execBlockD (d+1) env b) := by
  obtain ⟨hE, hC, hA, hR, hS, hB, hSt, hL⟩ := ih
  intro env b he
  cases b with
  | nil => rw [execBlockD]; exact post_pure he
  | cons st rest =>
    rw [execBlockD]
    refine post_bind (hSt env st he) (fun fl hfl => ?_)
    split
    · exact hB _ rest hfl
    · exact post_pure hfl

set_option maxHeartbeats 2000000 in
theorem step_execStmtD {d : Nat} (ih : EvalOk d) :
    ∀ env st, EnvOk env → Post (execStmtD (d+1) env st) := by
  obtain ⟨hE, hC, hA, hR, hS, hB, hSt, hL⟩ := ih
  intros
  unfold execStmtD; try dsimp only
  ev_fast hE hC hA hR hS hB hSt hL

set_option maxHeartbeats 2000000 in
theorem step_runLoopD {d : Nat} (ih : EvalOk d) :
    ∀ env b, EnvOk env → Post (runLoopD (d+1) env b) := by
  obtain ⟨hE, hC, hA, hR, hS, hB, hSt, hL⟩ := ih
  intros
  unfold runLoopD; try dsimp only
  ev_fast hE hC hA hR hS hB hSt hL

theorem evalD_mapsOk : ∀ d, EvalOk d
  | 0 => by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
      first
      | (unfold evalExprD; exact post_depthExhausted)
      | (unfold callFnD; exact post_depthExhausted)
      | (unfold applyValD; exact post_depthExhausted)
      | (unfold runBodyD; exact post_depthExhausted)
      | (unfold scopedBlockD; exact post_depthExhausted)
      | (unfold runLoopD; exact post_depthExhausted)
      | (unfold execStmtD; exact post_depthExhausted)
      | (unfold execBlockD; split
         · exact post_pure (by simpa [EnvOk] using ‹EnvOk _›)
         · exact post_depthExhausted
         · simp at *)
  | d + 1 => by
    have ih := evalD_mapsOk d
    exact ⟨step_evalExprD ih, step_callFnD ih, step_applyValD ih, step_runBodyD ih,
      step_scopedBlockD ih, step_execBlockD ih, step_execStmtD ih, step_runLoopD ih⟩

/-- **The evaluator keeps `MapsOk`.** A call whose arguments are `MapsOk`
(for the denotation's arguments: `encs_ok`) returns a `MapsOk` value: every map
inside it, however deeply nested, is well formed, and so is every map inside
its values. No hypothesis on keys: `Key`'s equality is lawful
(`LawfulBEq Key`, Leanto/IR/Value.lean). -/
theorem evalCall_mapsOk (p : Program) (f : Lean.Name)
    (args : List Val) (fuel : Nat) (ha : ∀ a ∈ args, MapsOk a) {v : Val}
    (h : evalCall p f args fuel = .ok v) : MapsOk v := by
  unfold evalCall at h
  split at h
  · cases h
  · rename_i d _
    split at h
    · rename_i v' s hr
      cases h
      exact (evalD_mapsOk (depthBound p fuel)).2.1 d args ha p { fuel } _ s hr
    · cases h

#print axioms evalD_mapsOk
#print axioms evalCall_mapsOk

end Correctness.Eval.MapsOk
