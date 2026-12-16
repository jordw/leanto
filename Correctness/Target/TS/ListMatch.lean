import Correctness.Target.TS.KSim

/-!
# Link 3, TypeScript: a `match` on a list (proofs-0.8)

Inside generated code a Lean `List` is a chain of cons cells (`Rep.list`, runtime.ts
`List`), so a `match` on a list is a test of the tag and field reads:

```
if (x.tag === "nil") { <the nil arm> } else { const h = x.head; const t = x.tail; <the cons arm> }
```

(or `if (x.tag !== "nil") { ... }` when the nil arm writes nothing, or no `else` when the
cons arm writes nothing). `list_match_core` is the IR's side: a variable of kind `lst` holds
an IR list (`KV`), represented by a chain; the IR takes the arm of its constructor (`nil`,
`cons`: the evaluator's `ctorOf`), or the default, and the tree runs the branch of the tag.
The arm of `cons` binds `head` and `tail` (`lowerBinds`; a tail bound at kind `lst` is a
chain of an IR list).
-/

namespace Correctness.Target.TS.K

open Leanto.IR Leanto.IR.Eval Correctness.Eval
open Leanto.Backend.TS.Ast Leanto.Backend.TS.Lower Leanto.Backend.TS.Check
open Correctness.Target.TS
open Lean (Name)

variable {ty : Types} {Γ : String → Kind} {r : Kind} {tp : TProg} {p : Program} {ok : Name → Prop}

/-- The arms' fields bound one by one (`lowerBinds`), each at the kind of its name. -/
theorem sim_bindsK {x : String} {u : String → Bool} {tag : Option String}
    {fs : List (String × Val)} {tfs : List (String × TVal)} (hrf : RepF ty fs tfs) :
    ∀ (bs : List (String × String)) {env env' : Eval.Env} {tenv : Env} {p : Program}
      {s s' : EvalState} {c : String},
      (∀ b ∈ bs, b.2 ≠ x) →
      (∀ b ∈ bs, ∀ w tw, fs.lookup b.1 = some w → Rep ty w tw → RepK ty (Γ b.2) w tw) →
      tenv.lookup x = some (.obj tag tfs) →
      REnvK ty Γ env tenv →
      runM (bs.foldlM (init := env) fun env (f, l) =>
        match fs.lookup f with
        | some v => pure ((l, v) :: env)
        | none => failWith s!"a match on {c} binds {f}, which it does not have") p s = .ok (env', s') →
      ∃ n tenv', execBlock tp n tenv (bs.map fun (f, l) => TStmt.const l (u l) none (.member (.id x) f)) =
        some (.next tenv') ∧ REnvK ty Γ env' tenv'
  | [], env, env', tenv, p, s, s', c, _, _, _, hr, h => by
    simp only [List.foldlM_nil] at h
    obtain ⟨rfl, rfl⟩ := runM_pure_ok h
    exact ⟨0, tenv, by simp [execBlock_nil], hr⟩
  | (f, l) :: rest, env, env', tenv, p, s, s', c, hne, hK, hx, hr, h => by
    simp only [List.foldlM_cons] at h
    obtain ⟨env1, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
    cases hl : fs.lookup f with
    | none => rw [hl] at h1; exact (runM_failWith_ne h1).elim
    | some v =>
      rw [hl] at h1
      obtain ⟨rfl, rfl⟩ := runM_pure_ok h1
      obtain ⟨tw, htw, hrv⟩ := hrf.lookup (hrf.ne_tag hl) hl
      have hlx : l ≠ x := hne (f, l) (by simp)
      have hx' : ((l, tw) :: tenv).lookup x = some (.obj tag tfs) := by
        rw [lookup_cons_ne hlx]; exact hx
      have hrvK : RepB ty (Γ l) v tw := Or.inr (hK (f, l) (by simp) v tw hl hrv)
      obtain ⟨n, tenv', hex, hr'⟩ := sim_bindsK hrf rest (fun b hb => hne b (List.mem_cons_of_mem _ hb))
        (fun b hb => hK b (List.mem_cons_of_mem _ hb)) hx' (REnvK.cons hrvK hr) h2
      have hst : execStmt tp 3 tenv (.const l (u l) none (.member (.id x) f)) =
          some (.next ((l, tw) :: tenv)) := by
        simp only [execStmt, evalE, hx, memberOf]
        simp [htw]
      refine ⟨max 3 n + 1, tenv', ?_, hr'⟩
      rw [List.map_cons, execBlock_cons_next (execStmt_mono (Nat.le_max_left 3 n) hst)]
      exact execBlock_mono (Nat.le_max_right 3 n) hex

/-- An arm's block after its bindings, in a scope of its own (the IR's `scopedBlockD`). -/
theorem scoped_binds_run {pre rest : List TStmt} {b : List Stmt} {env env' : Eval.Env} {tenv : Env}
    (hbs : BlockSim ty Γ r tp p ok b rest)
    (hbinds : ∃ k tenv', execBlock tp k tenv pre = some (.next tenv') ∧ REnvK ty Γ env' tenv')
    (hr : REnvK ty Γ env tenv)
    {D : Nat} (hk : CallsOK ty tp p ok D) {s3 s' : EvalState} {fl : Eval.Flow}
    (hs : runM (scopedBlockD D env env' b) p s3 = .ok (fl, s')) :
    ∃ n tfl, scopedB tp n tenv tenv (pre ++ rest) = some tfl ∧ RFlowK ty Γ r fl tfl := by
  cases D with
  | zero => exact (runM_failWith_ne (by simpa [scopedBlockD, depthExhausted] using hs)).elim
  | succ D =>
  obtain ⟨fl0, h1, rfl⟩ := scopedBlock_inv2 hs
  obtain ⟨k, tenv', hbk, hr'⟩ := hbinds
  obtain ⟨n1, tfl, hex, hrf⟩ := hbs (hk.mono (Nat.le_succ _)) hr' h1
  obtain ⟨k2, hk2⟩ := execBlock_append_next pre hbk hex
  exact ⟨k2 + 1, _, scopedB_ok hk2, rflow_trim hr hrf⟩

theorem chainOf_inj : ∀ {a b : List TVal}, chainOf a = chainOf b → a = b := by
  intro a b h
  have := congrArg unchain h
  rw [unchain_chainOf, unchain_chainOf] at this
  exact Option.some.inj this

theorem Rep.list_chain {l : List Val} {tl : List TVal} (h : Rep ty (.list l) (chainOf tl)) :
    RepL ty l tl := by
  generalize ht : chainOf tl = t at h
  cases h with
  | list hl => rw [chainOf_inj ht]; exact hl

/-- The IR's side of a `match` on a list held by a variable of kind `lst`: the chain the
tree reads, and the run of the branch of its tag (`tn` for `nil`, `tc` for `cons`). -/
theorem list_match_core {x : String} {mty : Ty} {arms : List Arm} {dflt : Option (List Stmt)}
    {tn tc : List TStmt} (hx : Γ x = .lst)
    (hN : ∀ c bs b, arms.find? (fun | .mk ctor _ _ => ctor == "nil") = some (.mk c bs b) →
      bs = [] ∧ BlockSim ty Γ r tp p ok b tn)
    (hC : ∀ c bs b, arms.find? (fun | .mk ctor _ _ => ctor == "cons") = some (.mk c bs b) →
      (∀ q ∈ bs, q.2 ≠ x ∧ (Γ q.2 = .any ∨ (q.1 = "tail" ∧ Γ q.2 = .lst))) ∧
      ∃ rest, tc = lowerBinds x b bs ++ rest ∧ BlockSim ty Γ r tp p ok b rest)
    (hDN : ∀ b, arms.find? (fun | .mk ctor _ _ => ctor == "nil") = none → dflt = some b →
      BlockSim ty Γ r tp p ok b tn)
    (hDC : ∀ b, arms.find? (fun | .mk ctor _ _ => ctor == "cons") = none → dflt = some b →
      BlockSim ty Γ r tp p ok b tc)
    {D : Nat} {env : Eval.Env} {tenv : Env} {s s' : EvalState} {fl : Eval.Flow}
    (hk : CallsOK ty tp p ok D) (hr : REnvK ty Γ env tenv)
    (h : runM (execStmtD D env (.match_ (.var x) mty arms dflt)) p s = .ok (fl, s')) :
    ∃ tl, tenv.lookup x = some (chainOf tl) ∧
      ((tl = [] ∧ ∃ n tfl, scopedB tp n tenv tenv tn = some tfl ∧ RFlowK ty Γ r fl tfl) ∨
       (tl ≠ [] ∧ ∃ n tfl, scopedB tp n tenv tenv tc = some tfl ∧ RFlowK ty Γ r fl tfl)) := by
  cases D with
  | zero => exact (runM_failWith_ne (by simpa [execStmtD, depthExhausted] using h)).elim
  | succ D =>
  obtain ⟨s0, s1, s2, v, c, fs, hv, hc, hres⟩ := ir_match_inv h
  cases D with
  | zero => exact (runM_failWith_ne (by simpa [evalExprD, depthExhausted] using hv)).elim
  | succ D =>
  have hlk := ir_var_inv hv
  obtain ⟨tv, htv, hrepB⟩ := hr.lookup hlk
  rw [hx] at hrepB
  rcases hrepB with ⟨rfl, rfl, -⟩ | ⟨hrep, ⟨tl, rfl⟩, ⟨l, rfl⟩⟩
  · simp only [ctorOf] at hc; exact (runM_throw_ne hc).elim
  refine ⟨tl, htv, ?_⟩
  have hl := Rep.list_chain hrep
  have hk' : CallsOK ty tp p ok (D + 1) := hk.mono (by omega)
  cases l with
  | nil =>
    cases hl
    simp only [ctorOf] at hc
    obtain ⟨hh, -⟩ := runM_pure_ok hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hh.symm
    refine Or.inl ⟨rfl, ?_⟩
    rcases hres with ⟨c', bs, b, env', s3, hf, hb, hs⟩ | ⟨hf, b, rfl, hs⟩
    · obtain ⟨rfl, hsim⟩ := hN c' bs b hf
      simp only [List.foldlM_nil] at hb
      obtain ⟨rfl, rfl⟩ := runM_pure_ok hb
      exact BlockSim.scoped hsim hk' hr hs
    · exact BlockSim.scoped (hDN b hf rfl) hk' hr hs
  | cons h0 t0 =>
    obtain ⟨th, tt, rfl, hh0, ht0⟩ : ∃ th tt, tl = th :: tt ∧ Rep ty h0 th ∧ RepL ty t0 tt := by
      cases hl with
      | cons hh ht => exact ⟨_, _, rfl, hh, ht⟩
    simp only [ctorOf] at hc
    obtain ⟨hh, -⟩ := runM_pure_ok hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hh.symm
    refine Or.inr ⟨by simp, ?_⟩
    rcases hres with ⟨c', bs, b, env', s3, hf, hb, hs⟩ | ⟨hf, b, rfl, hs⟩
    · obtain ⟨hbs, rest, rfl, hsim⟩ := hC c' bs b hf
      have hrf : RepF ty [("head", h0), ("tail", .list t0)]
          [("head", th), ("tail", chainOf tt)] :=
        RepF.cons (n := "head") (by decide) hh0 (by rw [fieldKind_head]; trivial) (by rw [fieldKind_head]; trivial)
          (RepF.cons (n := "tail") (by decide) (Rep.list ht0) (by rw [fieldKind_tail]; trivial)
            (by rw [fieldKind_tail]; trivial) RepF.nil)
      have hK : ∀ q ∈ bs, ∀ w tw, [("head", h0), ("tail", Val.list t0)].lookup q.1 = some w →
          Rep ty w tw → RepK ty (Γ q.2) w tw := by
        intro q hq w tw hw hwt
        rcases (hbs q hq).2 with hany | ⟨hft, hlst⟩
        · rw [hany]; exact RepK.any hwt
        · rw [hlst]
          rw [hft] at hw
          simp [List.lookup] at hw
          subst hw
          obtain ⟨ts, rfl⟩ := hwt.inv_list
          exact RepK.of hwt ⟨ts, rfl⟩ ⟨t0, rfl⟩
      obtain ⟨n1, tenv', hex, hr'⟩ := sim_bindsK (u := fun l => (countBlock none {} b).contains l)
        hrf bs (fun q hq => (hbs q hq).1) hK (by simpa [chainOf] using htv) hr hb
      exact scoped_binds_run hsim ⟨n1, tenv', by simpa [lowerBinds] using hex, hr'⟩ hr hk' hs
    · exact BlockSim.scoped (hDC b hf rfl) hk' hr hs

theorem scopedB_nil {n : Nat} {tenv : Env} {tfl : Flow} (h : scopedB tp n tenv tenv [] = some tfl) :
    tfl = .next tenv := by
  cases n with
  | zero => simp [scopedB] at h
  | succ n =>
    cases n with
    | zero => simp [scopedB, execBlock] at h; rw [← h]
    | succ n => simp [scopedB, execBlock_nil] at h; rw [← h]

/-- `x.tag === "nil"` (`!==`) on a chain: whether it is empty (or not). -/
theorem eval_tag_nil {x : String} {tenv : Env} {tl : List TVal}
    (hx : tenv.lookup x = some (chainOf tl)) (o : BinOp) (ho : o = .eqq ∨ o = .neq) :
    evalE tp 3 tenv (.bin o (.tagOf (.id x)) (.str "nil")) =
      some (.bool (if o = .eqq then tl.isEmpty else !tl.isEmpty)) := by
  rcases ho with rfl | rfl <;> cases tl <;> simp [evalE, hx, chainOf, tagOfV, binOp, strictEq]

/-- A `match` on a list held by a variable of kind `lst`, written as an `if` on its tag
(`listBranches`): the branch of the tag runs the arm the IR takes. -/
theorem sim_list_match {x : String} {mty : Ty} {arms : List Arm} {dflt : Option (List Stmt)}
    {o : BinOp} {t1 : List TStmt} {te : TElse} {tn tc : List TStmt}
    (hlb : listBranches o t1 te = some (tn, tc)) (hx : Γ x = .lst)
    (hN : ∀ c bs b, arms.find? (fun | .mk ctor _ _ => ctor == "nil") = some (.mk c bs b) →
      bs = [] ∧ BlockSim ty Γ r tp p ok b tn)
    (hC : ∀ c bs b, arms.find? (fun | .mk ctor _ _ => ctor == "cons") = some (.mk c bs b) →
      (∀ q ∈ bs, q.2 ≠ x ∧ (Γ q.2 = .any ∨ (q.1 = "tail" ∧ Γ q.2 = .lst))) ∧
      ∃ rest, tc = lowerBinds x b bs ++ rest ∧ BlockSim ty Γ r tp p ok b rest)
    (hDN : ∀ b, arms.find? (fun | .mk ctor _ _ => ctor == "nil") = none → dflt = some b →
      BlockSim ty Γ r tp p ok b tn)
    (hDC : ∀ b, arms.find? (fun | .mk ctor _ _ => ctor == "cons") = none → dflt = some b →
      BlockSim ty Γ r tp p ok b tc) :
    StmtSim ty Γ r tp p ok (.match_ (.var x) mty arms dflt)
      [.ifS (.bin o (.tagOf (.id x)) (.str "nil")) t1 te] := by
  refine StmtSim.single ?_
  intro d env tenv s s' fl hk hr h
  obtain ⟨tl, htv, hcase⟩ := list_match_core hx hN hC hDN hDC hk hr h
  have hev (ho : o = .eqq ∨ o = .neq) := eval_tag_nil (tp := tp) htv o ho
  -- the three forms of `listBranches`
  have hform : (o = .eqq ∧ t1 = tn ∧ te = .blk tc) ∨ (o = .eqq ∧ t1 = tn ∧ te = .none ∧ tc = []) ∨
      (o = .neq ∧ t1 = tc ∧ te = .none ∧ tn = []) := by
    unfold listBranches at hlb
    split at hlb <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hlb <;>
      obtain ⟨rfl, rfl⟩ := hlb <;> simp
  rcases hcase with ⟨rfl, n2, tfl, hbo, hrf⟩ | ⟨hne, n2, tfl, hbo, hrf⟩
  · -- `nil`
    rcases hform with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · have hev2 := evalE_mono (Nat.le_max_left 3 n2) (hev (.inl rfl))
      have hse := scopedB_mono (Nat.le_max_right 3 n2) hbo
      exact ⟨max 3 n2 + 1, tfl, by simp [execStmt, hev2, hse], hrf⟩
    · have hev2 := evalE_mono (Nat.le_max_left 3 n2) (hev (.inl rfl))
      have hse := scopedB_mono (Nat.le_max_right 3 n2) hbo
      exact ⟨max 3 n2 + 1, tfl, by simp [execStmt, hev2, hse], hrf⟩
    · rw [scopedB_nil hbo] at hrf
      have hev2 := hev (.inr rfl)
      exact ⟨3 + 1 + 1, _, by simp [execStmt, evalE_mono (Nat.le_succ 3) hev2, execElse], hrf⟩
  · -- `cons`
    have hne' : tl.isEmpty = false := by cases tl <;> simp_all
    rcases hform with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · have hev2 := evalE_mono (Nat.le_max_left 3 n2) (hev (.inl rfl))
      have hse := scopedB_mono (Nat.le_max_right 3 n2) hbo
      exact ⟨max 3 n2 + 1 + 1, tfl, by simp [execStmt, evalE_mono (Nat.le_succ _) hev2, hne', execElse, hse], hrf⟩
    · rw [scopedB_nil hbo] at hrf
      have hev2 := hev (.inl rfl)
      exact ⟨3 + 1 + 1, _, by simp [execStmt, evalE_mono (Nat.le_succ 3) hev2, hne', execElse], hrf⟩
    · have hev2 := evalE_mono (Nat.le_max_left 3 n2) (hev (.inr rfl))
      have hse := scopedB_mono (Nat.le_max_right 3 n2) hbo
      exact ⟨max 3 n2 + 1, tfl, by simp [execStmt, hev2, hne', hse], hrf⟩

end Correctness.Target.TS.K
