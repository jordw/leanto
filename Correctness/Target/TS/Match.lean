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

theorem StmtSim.single {ty : Types} {tp : TProg} {p : Program} {ok : Name → Prop} {st : Stmt}
    {ts : TStmt}
    (h : ∀ {d : Nat} {env : Eval.Env} {tenv : Env} {s s' : EvalState} {fl : Eval.Flow},
      CallsOK ty tp p ok d → REnv ty env tenv → runM (execStmtD d env st) p s = .ok (fl, s') →
      ∃ n tfl, execStmt tp n tenv ts = some tfl ∧ RFlow ty fl tfl) :
    StmtSim ty tp p ok st [ts] := by
  intro d env tenv s s' fl hk hr hrun
  obtain ⟨n, tfl, hx, hrf⟩ := h hk hr hrun
  exact ⟨n + 1, tfl, by rw [execBlock_single]; exact hx, hrf⟩


/-! ## The translator on a `match` -/

/-- The names the evaluator's `ctorOf` gives to the values that are not user records. -/
def builtinCtors : List String := ["none", "some", "nil", "cons", "error", "ok", "mk", "true", "false"]

/-- The arms of a `match` of the enum or union `d` cannot be taken by any other value of the
program: no arm is named like a built-in value's or a structure's constructor, and every arm's
name and string agree with every constructor of the program that has that name (the same string
and kind) or a different string. -/
def armsCoherent (ty : Types) (d : TypeDecl) (arms : List Arm) : Bool :=
  arms.all fun
    | .mk c _ _ =>
      !(builtinCtors.contains c) &&
      (ctorLabels ty).all fun (c', l', k') =>
        ((c == c') == (ctorStr d c == l')) && (!(c == c') || k' == isEnumB d)

/-- The first expression of a `switch` on a value of `d`. -/
def discOf (d : TypeDecl) (x : String) : TExpr :=
  match d with | .enum .. => .id x | _ => .tagOf (.id x)

theorem lowerS_match {cx : Cx} {scrut : Expr} {ty : Ty} {arms : List Arm} {r : List TStmt}
    (h : lowerS cx (.match_ scrut ty arms none) = some r) :
    ∃ x n as d cs, scrut = .var x ∧ ty = .named n as ∧ cx.types.get? n = some d ∧
      (∀ nm ps fl, d ≠ .struct nm ps fl) ∧ tagsDistinct d = true ∧ armsOk d x arms = true ∧
      lowerArms cx d x arms = some cs ∧
      r = [.switch (discOf d x) cs (.bad n.toString (.id x))] := by
  unfold lowerS at h
  split at h
  next x n as =>
    split at h
    next d hd =>
      split at h
      next nm ps fl => simp at h
      next hns =>
        by_cases hc : (!tagsDistinct d || !armsOk d x arms) = true
        · rw [if_pos hc] at h; cases h
        · rw [if_neg hc] at h
          have hc' : (!tagsDistinct d || !armsOk d x arms) = false := by simpa using hc
          simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hc'
          cases hcs : lowerArms cx d x arms with
          | none => simp [hcs] at h
          | some cs =>
            simp only [hcs] at h
            dsimp only [Bind.bind, Option.bind, Pure.pure] at h
            refine ⟨x, n, as, d, cs, rfl, rfl, hd, ?_, hc'.1, hc'.2, hcs, ?_⟩
            · intro nm ps fl hh; exact hns nm ps fl hh
            · cases d <;> simp_all [discOf]
    next hnone => simp at h
  next => simp at h

/-! ## The arms of a `switch` -/

/-- Each arm's block is simulated, and the cases are what `lowerArms` builds from them. -/
inductive ArmsSim (ty : Types) (tp : TProg) (p : Program) (ok : Name → Prop) (x : String)
    (d : TypeDecl) : List Arm → List (String × List TStmt) → Prop
  | nil : ArmsSim ty tp p ok x d [] []
  | cons {c : String} {bs : List (String × String)} {b : List Stmt} {tb : List TStmt}
      {arms : List Arm} {cs : List (String × List TStmt)}
      (hb : BlockSim ty tp p ok b tb) (hr : ArmsSim ty tp p ok x d arms cs) :
      ArmsSim ty tp p ok x d (.mk c bs b :: arms)
        ((ctorStr d c, lowerBinds x b bs ++ tb ++ (if terminates b then [] else [.brk])) :: cs)

theorem ArmsSim.find {ty : Types} {tp : TProg} {p : Program} {ok : Name → Prop} {x : String}
    {d : TypeDecl} {arms : List Arm} {cs : List (String × List TStmt)}
    (h : ArmsSim ty tp p ok x d arms cs) {c : String} {lab : String}
    (hcoh : ∀ c0 bs0 b0, Arm.mk c0 bs0 b0 ∈ arms → (c0 == c) = (ctorStr d c0 == lab))
    {c' : String} {bs : List (String × String)} {b : List Stmt}
    (hf : arms.find? (fun | .mk ctor _ _ => ctor == c) = some (.mk c' bs b)) :
    ∃ tb rest, BlockSim ty tp p ok b tb ∧ c' = c ∧
      fromCase lab cs = some ((ctorStr d c', lowerBinds x b bs ++ tb ++
        (if terminates b then [] else [.brk])) :: rest) := by
  induction h with
  | nil => simp at hf
  | @cons c0 bs0 b0 tb0 arms0 cs0 hb hr ih =>
    simp only [List.find?_cons] at hf
    by_cases hc0 : (c0 == c) = true
    · simp only [hc0] at hf
      obtain ⟨e1, e2, e3⟩ := Arm.mk.inj (Option.some.inj hf)
      subst e1 e2 e3
      have hl : (ctorStr d c0 == lab) = true := by
        rw [← hcoh c0 bs0 b0 (by simp)]; exact hc0
      refine ⟨tb0, cs0, hb, by simpa using hc0, ?_⟩
      simp [fromCase, hl]
    · have hc0' : (c0 == c) = false := by simpa using hc0
      simp only [hc0', Bool.false_eq_true] at hf
      have hl : (ctorStr d c0 == lab) = false := by
        rw [← hcoh c0 bs0 b0 (by simp)]; exact hc0'
      obtain ⟨tb, rest, hb', hce, hfc⟩ := ih (fun c1 bs1 b1 hm => hcoh c1 bs1 b1 (List.mem_cons_of_mem _ hm)) hf
      refine ⟨tb, rest, hb', hce, ?_⟩
      simp [fromCase, hl, hfc]

/-! ### Binding the fields of an arm -/

theorem RepF.ne_tag {ty : Types} {fs : List (String × Val)} {tfs : List (String × TVal)}
    (h : RepF ty fs tfs) {f : String} {w : Val} (hw : fs.lookup f = some w) : f ≠ "tag_" := by
  induction fs generalizing tfs with
  | nil => simp [List.lookup] at hw
  | cons q fs ih =>
    obtain ⟨m, v⟩ := q
    cases h with
    | @cons _ _ t _ ts hm hv _ _ h' =>
      by_cases hmf : m = f
      · subst hmf; exact hm
      · rw [lookup_cons_ne hmf] at hw; exact ih h' hw

theorem sim_binds {ty : Types} {tp : TProg} {x : String} {u : String → Bool} {tag : Option String}
    {fs : List (String × Val)} {tfs : List (String × TVal)} (hrf : RepF ty fs tfs) :
    ∀ (bs : List (String × String)) {env env' : Eval.Env} {tenv : Env} {p : Program}
      {s s' : EvalState} {c : String},
      (∀ b ∈ bs, b.2 ≠ x) → tenv.lookup x = some (.obj tag tfs) → REnv ty env tenv →
      runM (bs.foldlM (init := env) fun env (f, l) =>
        match fs.lookup f with
        | some v => pure ((l, v) :: env)
        | none => failWith s!"a match on {c} binds {f}, which it does not have") p s = .ok (env', s') →
      ∃ n tenv', execBlock tp n tenv (bs.map fun (f, l) => TStmt.const l (u l) none (.member (.id x) f)) =
        some (.next tenv') ∧ REnv ty env' tenv'
  | [], env, env', tenv, p, s, s', c, _, _, hr, h => by
    simp only [List.foldlM_nil] at h
    obtain ⟨rfl, rfl⟩ := runM_pure_ok h
    exact ⟨0, tenv, by simp [execBlock_nil], hr⟩
  | (f, l) :: rest, env, env', tenv, p, s, s', c, hne, hx, hr, h => by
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
      obtain ⟨n, tenv', hex, hr'⟩ := sim_binds hrf rest (fun b hb => hne b (List.mem_cons_of_mem _ hb))
        hx' (REnv.cons hrv hr) h2
      have hst : execStmt tp 3 tenv (.const l (u l) none (.member (.id x) f)) =
          some (.next ((l, tw) :: tenv)) := by
        simp only [execStmt, evalE, hx, memberOf, htw]
        simp [htw]
      refine ⟨max 3 n + 1, tenv', ?_, hr'⟩
      rw [List.map_cons, execBlock_cons_next (execStmt_mono (Nat.le_max_left 3 n) hst)]
      exact execBlock_mono (Nat.le_max_right 3 n) hex

/-! ### The value a `match` looks at -/

theorem ctorOf_inv {v : Val} {c : String} {fs : List (String × Val)} {p : Program} {s s2 : EvalState}
    (h : runM (ctorOf v) p s = .ok ((c, fs), s2)) :
    (∃ n, v = .rec_ n c fs) ∨ c ∈ builtinCtors := by
  cases v with
  | rec_ n c0 fs0 =>
    simp only [ctorOf] at h
    obtain ⟨hh, -⟩ := runM_pure_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hh.symm
    exact Or.inl ⟨n, rfl⟩
  | opt o =>
    cases o <;> simp only [ctorOf] at h <;> obtain ⟨hh, -⟩ := runM_pure_ok h <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hh.symm <;> exact Or.inr (by simp [builtinCtors])
  | list xs =>
    cases xs <;> simp only [ctorOf] at h <;> obtain ⟨hh, -⟩ := runM_pure_ok h <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hh.symm <;> exact Or.inr (by simp [builtinCtors])
  | exc e =>
    cases e <;> simp only [ctorOf] at h <;> obtain ⟨hh, -⟩ := runM_pure_ok h <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hh.symm <;> exact Or.inr (by simp [builtinCtors])
  | prod a b =>
    simp only [ctorOf] at h
    obtain ⟨hh, -⟩ := runM_pure_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hh.symm
    exact Or.inr (by simp [builtinCtors])
  | bool b =>
    cases b <;> simp only [ctorOf] at h <;> obtain ⟨hh, -⟩ := runM_pure_ok h <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hh.symm <;> exact Or.inr (by simp [builtinCtors])
  | _ => all_goals (simp only [ctorOf] at h; exact (runM_throw_ne h).elim)

/-! ### The tree's `switch` -/

/-- A `switch` yields `next` where its body `break`s. -/
def fromBrk : Flow → Flow
  | .brk e => .next e
  | fl => fl

/-- The flow of a case body that ends in `break;` where the arm's block fell through. -/
def toBrk : Flow → Flow
  | .next e => .brk e
  | fl => fl

theorem fromBrk_trim_toBrk (env : Env) (fl : Flow) (hb : ∀ e, fl ≠ .brk e) :
    fromBrk (trimT env (toBrk fl)) = trimT env fl := by
  cases fl with
  | brk e => exact absurd rfl (hb e)
  | _ => simp [toBrk, trimT, fromBrk]

theorem trim_toBrk_not_next (env : Env) (fl : Flow) : ∀ e, trimT env (toBrk fl) ≠ .next e := by
  intro e h
  cases fl <;> simp [toBrk, trimT] at h

theorem runCases_cons {tp : TProg} {d : Nat} {env : Env} {b : List TStmt} {bs : List (List TStmt)}
    {fl : Flow} (h : scopedB tp d env env b = some fl) (hn : ∀ e, fl ≠ .next e) :
    runCases tp (d + 1) env (b :: bs) = some fl := by
  cases fl <;> simp_all [runCases]

theorem switch_sel {tp : TProg} {n m : Nat} {tenv : Env} {disc : TExpr}
    {cs : List (String × List TStmt)} {df : TDefault} {lab l0 : String} {body0 : List TStmt}
    {rest : List (String × List TStmt)}
    (hd : evalE tp n tenv disc = some (.str lab))
    (hfc : fromCase lab cs = some ((l0, body0) :: rest))
    {fl1 : Flow} (hb : scopedB tp m tenv tenv body0 = some fl1) (hn : ∀ e, fl1 ≠ .next e) :
    execStmt tp (max n m + 2) tenv (.switch disc cs df) = some (fromBrk fl1) := by
  have hD : evalE tp (max n m + 1) tenv disc = some (.str lab) :=
    evalE_mono (Nat.le_trans (Nat.le_max_left n m) (Nat.le_succ _)) hd
  have hb' : scopedB tp (max n m) tenv tenv body0 = some fl1 :=
    scopedB_mono (Nat.le_max_right n m) hb
  show execStmt tp ((max n m + 1) + 1) tenv (.switch disc cs df) = _
  simp only [execStmt, hD]
  dsimp only [Bind.bind, Option.bind]
  simp only [hfc, List.map_cons, List.cons_append]
  rw [runCases_cons hb' hn]
  cases fl1 <;> simp [fromBrk] at hn ⊢

theorem ir_var_inv {d : Nat} {env : Eval.Env} {x : String} {v : Val} {p : Program} {s s' : EvalState}
    (h : runM (evalExprD (d + 1) env (.var x)) p s = .ok (v, s')) : env.lookup x = some v := by
  simp only [evalExprD, lookupVar] at h
  cases hl : env.lookup x with
  | none => rw [hl] at h; exact (runM_failWith_ne h).elim
  | some w =>
    rw [hl] at h
    cases w <;> first
      | (exact (runM_failWith_ne h).elim)
      | (have h' : (Except.ok (_, s) : Res Val) = .ok (v, s') := h
         have h5 := Except.ok.inj h'
         obtain ⟨rfl, rfl⟩ := Prod.mk.inj h5
         rfl)

/-! ### The `match` statement -/

theorem armsCoherent_arm {ty : Types} {d : TypeDecl} {arms : List Arm}
    (h : armsCoherent ty d arms = true) {c : String} {bs : List (String × String)} {b : List Stmt}
    (hm : Arm.mk c bs b ∈ arms) :
    builtinCtors.contains c = false ∧
      ∀ c' l' k', (c', l', k') ∈ ctorLabels ty →
        ((c == c') == (ctorStr d c == l')) = true ∧ (!(c == c') || k' == isEnumB d) = true := by
  unfold armsCoherent at h
  rw [List.all_eq_true] at h
  have h1 := h _ hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
  refine ⟨h1.1, ?_⟩
  intro c' l' k' hmem
  have h2 := List.all_eq_true.mp h1.2 (c', l', k') hmem
  simpa [Bool.and_eq_true] using h2

/-- The body of a case: what runs before the block (`pre`, which binds), the block, and the
`break;` that ends the case when the block falls through. -/
theorem body_run {ty : Types} {tp : TProg} {p : Program} {ok : Name → Prop}
    {pre tb : List TStmt} {b : List Stmt} {env env' : Eval.Env} {tenv : Env}
    (hbs : BlockSim ty tp p ok b tb)
    (hbinds : ∃ k tenv', execBlock tp k tenv pre = some (.next tenv') ∧ REnv ty env' tenv')
    {D : Nat} (hk : CallsOK ty tp p ok (D + 1)) {s3 s' : EvalState} {fl : Eval.Flow}
    (hs : runM (scopedBlockD (D + 1) env env' b) p s3 = .ok (fl, s')) :
    ∃ fl0 tfl, (∃ k2, execBlock tp k2 tenv (pre ++ tb ++ (if terminates b then [] else [.brk])) =
      some (toBrk tfl)) ∧ RFlow ty fl0 tfl ∧ fl = trimF env fl0 := by
  obtain ⟨fl0, h1, rfl⟩ := scopedBlock_inv2 hs
  obtain ⟨k, tenv', hbk, hr'⟩ := hbinds
  obtain ⟨n1, tfl, hex, hrf⟩ := hbs (hk.mono (Nat.le_succ _)) hr' h1
  refine ⟨fl0, tfl, ?_, hrf, rfl⟩
  rw [List.append_assoc]
  have hmid : ∃ k3, execBlock tp k3 tenv' (tb ++ (if terminates b then [] else [.brk])) =
      some (toBrk tfl) := by
    cases hrf with
    | @next e te hre =>
      have hT : terminates b = false := by
        cases hT : terminates b
        · rfl
        · exact (term_block b hT h1 e rfl).elim
      simp only [hT, Bool.false_eq_true, ite_false]
      have hbrk : execBlock tp 2 te [.brk] = some (.brk te) := rfl
      obtain ⟨k4, hk4⟩ := execBlock_append_next tb hex hbrk
      exact ⟨k4, by simpa [toBrk] using hk4⟩
    | @cont e te hre =>
      exact ⟨n1, by
        rw [execBlock_append_other tb hex (by intro e h; cases h)]; rfl⟩
    | @ret v tv hv =>
      exact ⟨n1, by
        rw [execBlock_append_other tb hex (by intro e h; cases h)]; rfl⟩
  obtain ⟨k3, h3⟩ := hmid
  exact execBlock_append_next _ hbk h3

theorem match_finish {ty : Types} {tp : TProg} {p : Program} {ok : Name → Prop} {x : String}
    {d : TypeDecl} {arms : List Arm} {cs : List (String × List TStmt)}
    (hcs : ArmsSim ty tp p ok x d arms cs) {c : String} {lab : String}
    (hcohL : ∀ c0 bs0 b0, Arm.mk c0 bs0 b0 ∈ arms → (c0 == c) = (ctorStr d c0 == lab))
    {bs : List (String × String)} {b : List Stmt}
    (hf : arms.find? (fun | .mk ctor _ _ => ctor == c) = some (.mk c bs b))
    {disc : TExpr} {tenv : Env} (hdisc : ∃ nd, evalE tp nd tenv disc = some (.str lab))
    {env env' : Eval.Env}
    (hbinds : ∃ k tenv', execBlock tp k tenv (lowerBinds x b bs) = some (.next tenv') ∧
      REnv ty env' tenv')
    (hr : REnv ty env tenv) {D : Nat} (hk : CallsOK ty tp p ok D) {s3 s' : EvalState} {fl : Eval.Flow}
    (hs : runM (scopedBlockD D env env' b) p s3 = .ok (fl, s')) {df : TDefault} :
    ∃ m tfl, execStmt tp m tenv (.switch disc cs df) = some tfl ∧ RFlow ty fl tfl := by
  obtain ⟨tb, rest, hbs, -, hfc⟩ := hcs.find hcohL hf
  cases D with
  | zero => exact (runM_failWith_ne (by simpa [scopedBlockD, depthExhausted] using hs)).elim
  | succ D =>
  obtain ⟨fl0, tfl, ⟨k2, hk2⟩, hrf, rfl⟩ := body_run hbs hbinds hk hs
  have hsc := scopedB_ok hk2
  obtain ⟨nd, hnd⟩ := hdisc
  have hsw := switch_sel (df := df) hnd hfc hsc (trim_toBrk_not_next tenv tfl)
  refine ⟨max nd (k2 + 1) + 2, _, hsw, ?_⟩
  have hnb : ∀ e, tfl ≠ .brk e := by cases hrf <;> intro e h <;> cases h
  rw [fromBrk_trim_toBrk tenv tfl hnb]
  exact rflow_trim hr hrf

theorem armsOk_mem {d : TypeDecl} {x : String} {arms : List Arm} (h : armsOk d x arms = true)
    {c : String} {bs : List (String × String)} {b : List Stmt} (hm : Arm.mk c bs b ∈ arms) :
    (∀ q ∈ bs, q.2 ≠ x) ∧ (∀ nm cs ts, d = .enum nm cs ts → bs = []) := by
  unfold armsOk at h
  have h1 := List.all_eq_true.mp h _ hm
  simp only [Bool.and_eq_true] at h1
  obtain ⟨⟨-, h2⟩, h3⟩ := h1
  refine ⟨?_, ?_⟩
  · intro q hq
    have := List.all_eq_true.mp h2 q hq
    simpa using this
  · intro nm cs ts hd
    subst hd
    simpa using h3

theorem sim_match_core {ty : Types} {tp : TProg} {p : Program} {ok : Name → Prop} {x : String}
    {n : Name} {as : List Ty} {d : TypeDecl} {arms : List Arm} {cs : List (String × List TStmt)}
    (hd : ty.get? n = some d) (harms : armsOk d x arms = true)
    (hcoh : armsCoherent ty d arms = true) (hcs : ArmsSim ty tp p ok x d arms cs)
    {D : Nat} {env : Eval.Env} {tenv : Env} {s s' : EvalState} {fl : Eval.Flow}
    (hk : CallsOK ty tp p ok D) (hr : REnv ty env tenv)
    (h : runM (execStmtD D env (.match_ (.var x) (.named n as) arms none)) p s = .ok (fl, s')) :
    ∃ m tfl, execStmt tp m tenv (.switch (discOf d x) cs (.bad n.toString (.id x))) = some tfl ∧
      RFlow ty fl tfl := by
  cases D with
  | zero => exact (runM_failWith_ne (by simpa [execStmtD, depthExhausted] using h)).elim
  | succ D =>
  obtain ⟨s0, s1, s2, v, c, fs, hv, hc, hres⟩ := ir_match_inv h
  obtain ⟨c', bs, b, env', s3, hf, hb, hs⟩ :=
    hres.resolve_right (by rintro ⟨-, b, hnone, -⟩; cases hnone)
  cases D with
  | zero => exact (runM_failWith_ne (by simpa [evalExprD, depthExhausted] using hv)).elim
  | succ D =>
  have hlk := ir_var_inv hv
  obtain ⟨tv, htv, hrep⟩ := hr.lookup hlk
  have hmem : Arm.mk c' bs b ∈ arms := find_mem hf
  have hc'c : c' = c := by simpa using List.find?_some hf
  subst hc'c
  obtain ⟨hnb, hcohc⟩ := armsCoherent_arm hcoh hmem
  obtain ⟨hnx, hen⟩ := armsOk_mem harms hmem
  obtain ⟨n', hvrec⟩ : ∃ n', v = .rec_ n' c' fs := by
    rcases ctorOf_inv hc with h1 | h1
    · exact h1
    · rw [List.contains_iff_mem.mpr h1] at hnb; cases hnb
  subst hvrec
  have key : ∀ lab k, (c', lab, k) ∈ ctorLabels ty →
      ctorStr d c' = lab ∧ k = isEnumB d ∧
      ∀ c0 bs0 b0, Arm.mk c0 bs0 b0 ∈ arms → (c0 == c') = (ctorStr d c0 == lab) := by
    intro lab k hl
    obtain ⟨h1, h2⟩ := hcohc c' lab k hl
    refine ⟨?_, ?_, ?_⟩
    · simpa using h1
    · simpa using h2
    · intro c0 bs0 b0 hm0
      have := (armsCoherent_arm hcoh hm0).2 c' lab k hl
      exact beq_iff_eq.mp this.1
  cases hrep with
  | struct hs' hcm =>
    subst hcm; simp [builtinCtors] at hnb
  | @enum _ _ nm cs0 ts0 hty hcm hdist =>
    have hl := mem_ctorLabels hty (c := c') (by simpa [ctorNames] using hcm)
    obtain ⟨hl1, hl2, hl3⟩ := key _ _ hl
    have hden : isEnumB d = true := by simpa [isEnumB] using hl2.symm
    obtain ⟨nm', cs', ts', rfl⟩ : ∃ nm cs ts, d = .enum nm cs ts := by
      cases d <;> simp [isEnumB] at hden <;> exact ⟨_, _, _, rfl⟩
    have hbs : bs = [] := hen _ _ _ rfl
    subst hbs
    have hrr : env' = env := by
      simp only [List.foldlM_nil] at hb
      exact (runM_pure_ok hb).1
    subst hrr
    refine match_finish hcs (lab := ctorStr (.enum nm cs0 ts0) c') hl3 hf ?_ ?_ hr (hk.mono (by omega)) hs
    · exact ⟨1, by simp [discOf, evalE, htv]⟩
    · exact ⟨0, tenv, by simp [lowerBinds, execBlock_nil], hr⟩
  | @union _ _ fs0 tfs0 nm ps cts hty hcm hdist hrf =>
    have hl := mem_ctorLabels hty (c := c') (by simpa [ctorNames] using hcm)
    obtain ⟨hl1, hl2, hl3⟩ := key _ _ hl
    have hden : isEnumB d = false := by simpa [isEnumB] using hl2.symm
    have hnd : ∀ nm cs ts, d ≠ .enum nm cs ts := by
      intro nm cs ts h; subst h; simp [isEnumB] at hden
    refine match_finish hcs (lab := ctorStr (.union nm ps cts) c') hl3 hf ?_ ?_ hr (hk.mono (by omega)) hs
    · refine ⟨2, ?_⟩
      cases d with
      | enum nm cs ts => exact (hnd _ _ _ rfl).elim
      | _ => simp [discOf, evalE, htv, tagOfV]
    · obtain ⟨n1, tenv', hex, hr'⟩ := sim_binds (u := fun l => (countBlock none {} b).contains l)
        hrf bs hnx htv hr hb
      exact ⟨n1, tenv', by simpa [lowerBinds] using hex, hr'⟩

end Correctness.Target.TS
