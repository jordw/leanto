import Correctness.Target.TS.Stmt

/-!
# Link 3, TypeScript: `match` and `terminates` (proofs-0.8)

The pieces the `match` case of the statement theorem (`Calls.lean`) needs: what the IR
evaluator does for a `match` (`ir_match_inv`), that a block the translator takes to
terminate never falls off its end (`term_block`: the translator then omits `break;`, and
`switch` would otherwise fall into the next case), the evaluation of the arm bindings, and
the tree's `switch`.
-/

namespace Correctness.Target.TS

open Leanto.IR Leanto.IR.Eval Correctness.Eval
open Leanto.Backend.TS.Ast Leanto.Backend.TS.Lower
open Lean (Name)

/-! ## The IR side -/

theorem ir_match_inv {d : Nat} {env : Eval.Env} {scrut : Expr} {ty : Ty} {arms : List Arm}
    {dflt : Option (List Stmt)} {p : Program} {s s' : EvalState} {fl : Eval.Flow}
    (h : runM (execStmtD (d + 1) env (.match_ scrut ty arms dflt)) p s = .ok (fl, s')) :
    ∃ s0 s1 s2 v c fs, runM (evalExprD d env scrut) p s0 = .ok (v, s1) ∧
      runM (ctorOf v) p s1 = .ok ((c, fs), s2) ∧
      ((∃ c' bs b env' s3, arms.find? (fun | .mk ctor _ _ => ctor == c) = some (.mk c' bs b) ∧
          runM (bs.foldlM (init := env) fun env (f, l) =>
            match fs.lookup f with
            | some v => pure ((l, v) :: env)
            | none => failWith s!"a match on {c} binds {f}, which it does not have") p s2 = .ok (env', s3) ∧
          runM (scopedBlockD d env env' b) p s3 = .ok (fl, s')) ∨
       (arms.find? (fun | .mk ctor _ _ => ctor == c) = none ∧ ∃ b, dflt = some b ∧
          runM (scopedBlockD d env env b) p s2 = .ok (fl, s'))) := by
  simp only [execStmtD] at h
  obtain ⟨u, s0, htick, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  obtain ⟨v, s1, hv, h3⟩ := runM_bind_inv _ _ _ _ _ _ h2
  obtain ⟨⟨c, fs⟩, s2, hc, h4⟩ := runM_bind_inv _ _ _ _ _ _ h3
  refine ⟨s0, s1, s2, v, c, fs, hv, hc, ?_⟩
  dsimp only at h4
  split at h4
  next c' bs b heq =>
    obtain ⟨env', s3, hb, h5⟩ := runM_bind_inv _ _ _ _ _ _ h4
    exact Or.inl ⟨c', bs, b, env', s3, heq, hb, h5⟩
  next hne heq =>
    cases dflt with
    | none => exact (runM_failWith_ne h4).elim
    | some b => exact Or.inr ⟨heq, b, rfl, h4⟩

theorem scopedBlock_inv2 {d : Nat} {outer inner : Eval.Env} {b : List Stmt} {p : Program}
    {s s' : EvalState} {fl : Eval.Flow}
    (h : runM (scopedBlockD (d + 1) outer inner b) p s = .ok (fl, s')) :
    ∃ fl0, runM (execBlockD d inner b) p s = .ok (fl0, s') ∧ fl = trimF outer fl0 := by
  simp only [scopedBlockD] at h
  obtain ⟨fl0, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  refine ⟨fl0, ?_⟩
  cases fl0 <;> simp only at h2 <;> obtain ⟨rfl, rfl⟩ := runM_pure_ok h2 <;> exact ⟨h1, rfl⟩

theorem runLoop_ret : ∀ (d : Nat) {env : Eval.Env} {body : List Stmt} {p : Program} {s s' : EvalState}
    {fl : Eval.Flow}, runM (runLoopD d env body) p s = .ok (fl, s') → ∃ v, fl = .ret v
  | 0, env, body, p, s, s', fl, h => (runM_failWith_ne (by simpa [runLoopD, depthExhausted] using h)).elim
  | d + 1, env, body, p, s, s', fl, h => by
    simp only [runLoopD] at h
    obtain ⟨u, s0, htick, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
    obtain ⟨fl0, s1, hb, h3⟩ := runM_bind_inv _ _ _ _ _ _ h2
    cases fl0 with
    | ret v => obtain ⟨rfl, rfl⟩ := runM_pure_ok h3; exact ⟨v, rfl⟩
    | next e => exact runLoop_ret d h3
    | cont e => exact runLoop_ret d h3

theorem trimF_not_next {env : Eval.Env} {fl0 : Eval.Flow} (h : ∀ e, fl0 ≠ .next e) :
    ∀ e, trimF env fl0 ≠ .next e := by
  intro e; cases fl0 <;> simp [trimF] at h ⊢

theorem terminatesArms_mem : ∀ {arms : List Arm}, terminatesArms arms = true →
    ∀ {c bs b}, Arm.mk c bs b ∈ arms → terminates b = true
  | [], _, c, bs, b, hm => by simp at hm
  | .mk c0 bs0 b0 :: arms, h, c, bs, b, hm => by
    simp only [terminatesArms, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with he | hm'
    · cases he; exact h.1
    · exact terminatesArms_mem h.2 hm'

theorem find_mem {arms : List Arm} {c : String} {a : Arm}
    (h : arms.find? (fun | .mk ctor _ _ => ctor == c) = some a) : a ∈ arms :=
  List.mem_of_find?_eq_some h

mutual
theorem term_stmt : ∀ (st : Stmt), terminatesS st = true →
    ∀ {d : Nat} {env : Eval.Env} {p : Program} {s s' : EvalState} {fl : Eval.Flow},
      runM (execStmtD d env st) p s = .ok (fl, s') → ∀ e, fl ≠ .next e
  | .return_ x, _, d, env, p, s, s', fl, h => by
    cases d with
    | zero => exact (runM_failWith_ne (by simpa [execStmtD, depthExhausted] using h)).elim
    | succ d => obtain ⟨v, s1, hv, rfl⟩ := ir_return_inv h; intro e h; cases h
  | .continue_, _, d, env, p, s, s', fl, h => by
    cases d with
    | zero => exact (runM_failWith_ne (by simpa [execStmtD, depthExhausted] using h)).elim
    | succ d =>
      simp only [execStmtD] at h
      obtain ⟨rfl, rfl⟩ := runM_pure_ok h
      intro e h; cases h
  | .unreachable_, _, d, env, p, s, s', fl, h => by
    cases d with
    | zero => exact (runM_failWith_ne (by simpa [execStmtD, depthExhausted] using h)).elim
    | succ d => exact (runM_failWith_ne (by simpa [execStmtD] using h)).elim
  | .loop b, _, d, env, p, s, s', fl, h => by
    cases d with
    | zero => exact (runM_failWith_ne (by simpa [execStmtD, depthExhausted] using h)).elim
    | succ d =>
      simp only [execStmtD] at h
      obtain ⟨v, rfl⟩ := runLoop_ret d h
      intro e h; cases h
  | .if_ c t e, ht, d, env, p, s, s', fl, h => by
    simp only [terminatesS, Bool.and_eq_true] at ht
    cases d with
    | zero => exact (runM_failWith_ne (by simpa [execStmtD, depthExhausted] using h)).elim
    | succ d =>
      obtain ⟨b, s0, s1, hcv, hbr⟩ := ir_if_inv h
      cases d with
      | zero => exact (runM_failWith_ne (by simpa [scopedBlockD, depthExhausted] using hbr)).elim
      | succ d =>
        obtain ⟨fl0, h1, rfl⟩ := scopedBlock_inv hbr
        apply trimF_not_next
        cases b
        · exact term_block e ht.2 (by simpa using h1)
        · exact term_block t ht.1 (by simpa using h1)
  | .match_ sc ty arms dflt, ht, d, env, p, s, s', fl, h => by
    unfold terminatesS at ht
    simp only [Bool.and_eq_true] at ht
    cases d with
    | zero => exact (runM_failWith_ne (by simpa [execStmtD, depthExhausted] using h)).elim
    | succ d =>
      obtain ⟨s0, s1, s2, v, c, fs, hv, hc, hr⟩ := ir_match_inv h
      rcases hr with ⟨c', bs, b, env', s3, hf, hb, hs⟩ | ⟨hf, b, hd, hs⟩
      · cases d with
        | zero => exact (runM_failWith_ne (by simpa [scopedBlockD, depthExhausted] using hs)).elim
        | succ d =>
          obtain ⟨fl0, h1, rfl⟩ := scopedBlock_inv2 hs
          apply trimF_not_next
          exact term_block b (terminatesArms_mem ht.1 (find_mem hf)) h1
      · cases d with
        | zero => exact (runM_failWith_ne (by simpa [scopedBlockD, depthExhausted] using hs)).elim
        | succ d =>
          obtain ⟨fl0, h1, rfl⟩ := scopedBlock_inv2 hs
          apply trimF_not_next
          subst hd
          simp only at ht
          exact term_block b ht.2 h1
  | .let_ .., ht, _, _, _, _, _, _, _ => by simp [terminatesS] at ht
  | .declare .., ht, _, _, _, _, _, _, _ => by simp [terminatesS] at ht
  | .var_ .., ht, _, _, _, _, _, _, _ => by simp [terminatesS] at ht
  | .assign _, ht, _, _, _, _, _, _, _ => by simp [terminatesS] at ht

theorem term_block : ∀ (b : List Stmt), terminates b = true →
    ∀ {d : Nat} {env : Eval.Env} {p : Program} {s s' : EvalState} {fl : Eval.Flow},
      runM (execBlockD d env b) p s = .ok (fl, s') → ∀ e, fl ≠ .next e
  | [], ht, _, _, _, _, _, _, _ => by simp [terminates] at ht
  | [st], ht, d, env, p, s, s', fl, h => by
    cases d with
    | zero => exact (runM_failWith_ne (by simpa [execBlockD, depthExhausted] using h)).elim
    | succ d =>
      exact term_stmt st (by simpa [terminates] using ht) (ir_block_single_inv h)
  | st :: st2 :: rest, ht, d, env, p, s, s', fl, h => by
    cases d with
    | zero => exact (runM_failWith_ne (by simpa [execBlockD, depthExhausted] using h)).elim
    | succ d =>
      obtain ⟨fl0, s1, hst, hnext, hother⟩ := ir_block_cons_inv h
      cases fl0 with
      | next e0 => exact term_block (st2 :: rest) (by simpa [terminates] using ht) (hnext _ rfl)
      | cont e0 => obtain ⟨rfl, rfl⟩ := hother (by intro e h; cases h); intro e h; cases h
      | ret v => obtain ⟨rfl, rfl⟩ := hother (by intro e h; cases h); intro e h; cases h
end

end Correctness.Target.TS
