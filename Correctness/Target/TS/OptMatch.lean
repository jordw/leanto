import Correctness.Target.TS.ListMatch

/-!
# Link 3, TypeScript: a `match` on an option (proofs-0.8)

Inside generated code a Lean `Option` is a tagged object (`Rep.optNone`, `Rep.optSome`,
runtime.ts `Option`), so a `match` on an option is a test of the tag and a field read:

```
if (o.tag === "none") { <the none arm> } else { const val = o.val; <the some arm> }
```

(or `if (o.tag !== "none") { ... }` when the none arm writes nothing, or no `else` when the
some arm writes nothing), the shapes of a list's (`ListMatch.lean`). A variable of kind `opt`
holds an IR option (`KV`); the IR takes the arm of its constructor (`none`, `some`: the
evaluator's `ctorOf`), or the default, and the tree runs the branch of the tag. The arm of
`some` binds `val` (`lowerBinds`) at kind `any`.
-/

namespace Correctness.Target.TS.K

open Leanto.IR Leanto.IR.Eval Correctness.Eval
open Leanto.Backend.TS.Ast Leanto.Backend.TS.Lower Leanto.Backend.TS.Check
open Correctness.Target.TS
open Lean (Name)

variable {ty : Types} {Γ : String → Kind} {r : Kind} {tp : TProg} {p : Program} {ok : Name → Prop}

/-- The IR's side of a `match` on an option held by a variable of kind `opt`: the tagged
object the tree reads, and the run of the branch of its tag (`tn` for `none`, `tc` for
`some`). -/
theorem opt_match_core {x : String} {mty : Ty} {arms : List Arm} {dflt : Option (List Stmt)}
    {tn tc : List TStmt} (hx : Γ x = .opt)
    (hN : ∀ c bs b, arms.find? (fun | .mk ctor _ _ => ctor == "none") = some (.mk c bs b) →
      bs = [] ∧ BlockSim ty Γ r tp p ok b tn)
    (hS : ∀ c bs b, arms.find? (fun | .mk ctor _ _ => ctor == "some") = some (.mk c bs b) →
      (∀ q ∈ bs, q.2 ≠ x ∧ Γ q.2 = .any) ∧
      ∃ rest, tc = lowerBinds x b bs ++ rest ∧ BlockSim ty Γ r tp p ok b rest)
    (hDN : ∀ b, arms.find? (fun | .mk ctor _ _ => ctor == "none") = none → dflt = some b →
      BlockSim ty Γ r tp p ok b tn)
    (hDS : ∀ b, arms.find? (fun | .mk ctor _ _ => ctor == "some") = none → dflt = some b →
      BlockSim ty Γ r tp p ok b tc)
    {D : Nat} {env : Eval.Env} {tenv : Env} {s s' : EvalState} {fl : Eval.Flow}
    (hk : CallsOK ty tp p ok D) (hr : REnvK ty Γ env tenv)
    (h : runM (execStmtD D env (.match_ (.var x) mty arms dflt)) p s = .ok (fl, s')) :
    (tenv.lookup x = some (.obj (some "none") []) ∧
       ∃ n tfl, scopedB tp n tenv tenv tn = some tfl ∧ RFlowK ty Γ r fl tfl) ∨
    ((∃ w, tenv.lookup x = some (.obj (some "some") [("val", w)])) ∧
       ∃ n tfl, scopedB tp n tenv tenv tc = some tfl ∧ RFlowK ty Γ r fl tfl) := by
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
  rcases hrepB with ⟨rfl, rfl, -⟩ | ⟨hrep, -, ⟨o, rfl⟩⟩
  · simp only [ctorOf] at hc; exact (runM_throw_ne hc).elim
  have hk' : CallsOK ty tp p ok (D + 1) := hk.mono (by omega)
  cases o with
  | none =>
    cases hrep
    simp only [ctorOf] at hc
    obtain ⟨hh, -⟩ := runM_pure_ok hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hh.symm
    refine Or.inl ⟨htv, ?_⟩
    rcases hres with ⟨c', bs, b, env', s3, hf, hb, hs⟩ | ⟨hf, b, rfl, hs⟩
    · obtain ⟨rfl, hsim⟩ := hN c' bs b hf
      simp only [List.foldlM_nil] at hb
      obtain ⟨rfl, rfl⟩ := runM_pure_ok hb
      exact BlockSim.scoped hsim hk' hr hs
    · exact BlockSim.scoped (hDN b hf rfl) hk' hr hs
  | some a =>
    obtain ⟨w, rfl, hw⟩ : ∃ w, tv = .obj (some "some") [("val", w)] ∧ Rep ty a w := by
      cases hrep with
      | optSome hw => exact ⟨_, rfl, hw⟩
    simp only [ctorOf] at hc
    obtain ⟨hh, -⟩ := runM_pure_ok hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hh.symm
    refine Or.inr ⟨⟨w, htv⟩, ?_⟩
    rcases hres with ⟨c', bs, b, env', s3, hf, hb, hs⟩ | ⟨hf, b, rfl, hs⟩
    · obtain ⟨hbs, rest, rfl, hsim⟩ := hS c' bs b hf
      have hrf : RepF ty [("val", a)] [("val", w)] :=
        RepF.cons (n := "val") (by decide) hw (by rw [fieldKind_val]; trivial)
          (by rw [fieldKind_val]; trivial) RepF.nil
      have hK : ∀ q ∈ bs, ∀ w' tw, [("val", a)].lookup q.1 = some w' →
          Rep ty w' tw → RepK ty (Γ q.2) w' tw := by
        intro q hq w' tw _ hwt
        rw [(hbs q hq).2]; exact RepK.any hwt
      obtain ⟨n1, tenv', hex, hr'⟩ := sim_bindsK (u := fun l => (countBlock none {} b).contains l)
        hrf bs (fun q hq => (hbs q hq).1) hK htv hr hb
      exact scoped_binds_run hsim ⟨n1, tenv', by simpa [lowerBinds] using hex, hr'⟩ hr hk' hs
    · exact BlockSim.scoped (hDS b hf rfl) hk' hr hs

/-- `x.tag === "none"` (`!==`) on `{tag: "none"}`. -/
theorem eval_tag_none_none {x : String} {tenv : Env}
    (hx : tenv.lookup x = some (.obj (some "none") [])) (o : BinOp) (ho : o = .eqq ∨ o = .neq) :
    evalE tp 3 tenv (.bin o (.tagOf (.id x)) (.str "none")) = some (.bool (o = .eqq)) := by
  rcases ho with rfl | rfl <;> simp [evalE, hx, tagOfV, binOp, strictEq]

/-- `x.tag === "none"` (`!==`) on `{tag: "some", val}`. -/
theorem eval_tag_none_some {x : String} {tenv : Env} {w : TVal}
    (hx : tenv.lookup x = some (.obj (some "some") [("val", w)])) (o : BinOp) (ho : o = .eqq ∨ o = .neq) :
    evalE tp 3 tenv (.bin o (.tagOf (.id x)) (.str "none")) = some (.bool (o = .neq)) := by
  rcases ho with rfl | rfl <;> simp [evalE, hx, tagOfV, binOp, strictEq]

/-- A `match` on an option held by a variable of kind `opt`, written as an `if` on its tag
(`listBranches`, the shapes of a list's): the branch of the tag runs the arm the IR takes. -/
theorem sim_opt_match {x : String} {mty : Ty} {arms : List Arm} {dflt : Option (List Stmt)}
    {o : BinOp} {t1 : List TStmt} {te : TElse} {tn tc : List TStmt}
    (hlb : listBranches o t1 te = some (tn, tc)) (hx : Γ x = .opt)
    (hN : ∀ c bs b, arms.find? (fun | .mk ctor _ _ => ctor == "none") = some (.mk c bs b) →
      bs = [] ∧ BlockSim ty Γ r tp p ok b tn)
    (hS : ∀ c bs b, arms.find? (fun | .mk ctor _ _ => ctor == "some") = some (.mk c bs b) →
      (∀ q ∈ bs, q.2 ≠ x ∧ Γ q.2 = .any) ∧
      ∃ rest, tc = lowerBinds x b bs ++ rest ∧ BlockSim ty Γ r tp p ok b rest)
    (hDN : ∀ b, arms.find? (fun | .mk ctor _ _ => ctor == "none") = none → dflt = some b →
      BlockSim ty Γ r tp p ok b tn)
    (hDS : ∀ b, arms.find? (fun | .mk ctor _ _ => ctor == "some") = none → dflt = some b →
      BlockSim ty Γ r tp p ok b tc) :
    StmtSim ty Γ r tp p ok (.match_ (.var x) mty arms dflt)
      [.ifS (.bin o (.tagOf (.id x)) (.str "none")) t1 te] := by
  refine StmtSim.single ?_
  intro d env tenv s s' fl hk hr h
  have hform : (o = .eqq ∧ t1 = tn ∧ te = .blk tc) ∨ (o = .eqq ∧ t1 = tn ∧ te = .none ∧ tc = []) ∨
      (o = .neq ∧ t1 = tc ∧ te = .none ∧ tn = []) := by
    unfold listBranches at hlb
    split at hlb <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hlb <;>
      obtain ⟨rfl, rfl⟩ := hlb <;> simp
  rcases opt_match_core hx hN hS hDN hDS hk hr h with ⟨htv, n2, tfl, hbo, hrf⟩ | ⟨⟨w, htv⟩, n2, tfl, hbo, hrf⟩
  · -- `none`
    have hev (ho : o = .eqq ∨ o = .neq) := eval_tag_none_none (tp := tp) htv o ho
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
  · -- `some`
    have hev (ho : o = .eqq ∨ o = .neq) := eval_tag_none_some (tp := tp) htv o ho
    rcases hform with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · have hev2 := evalE_mono (Nat.le_max_left 3 n2) (hev (.inl rfl))
      have hse := scopedB_mono (Nat.le_max_right 3 n2) hbo
      exact ⟨max 3 n2 + 1 + 1, tfl, by simp [execStmt, evalE_mono (Nat.le_succ _) hev2, execElse, hse], hrf⟩
    · rw [scopedB_nil hbo] at hrf
      have hev2 := hev (.inl rfl)
      exact ⟨3 + 1 + 1, _, by simp [execStmt, evalE_mono (Nat.le_succ 3) hev2, execElse], hrf⟩
    · have hev2 := evalE_mono (Nat.le_max_left 3 n2) (hev (.inr rfl))
      have hse := scopedB_mono (Nat.le_max_right 3 n2) hbo
      exact ⟨max 3 n2 + 1, tfl, by simp [execStmt, hev2, hse], hrf⟩

end Correctness.Target.TS.K
