import Correctness.Target.TS.Loops

/-!
# Link 3, TypeScript: the statement theorem and calls (proofs-0.8)

`sim_stmt` / `sim_block` (a statement and a block of the IR are simulated by what the
translator wrote for them, for the statements `goodS` takes) and `sim_calls` / `sim_call`
(a function, by induction on the call depth, so calls of covered functions are covered).
-/

namespace Correctness.Target.TS

open Leanto.IR Leanto.IR.Eval Correctness.Eval
open Leanto.Backend.TS.Ast Leanto.Backend.TS.Lower
open Lean (Name)

mutual
/-- The statements of the proved fragment, as a check. -/
def goodS (ty : Types) (ok : Name → Bool) : Stmt → Bool
  | .let_ _ _ e => pureB ty ok e
  | .return_ e => pureB ty ok e
  | .var_ _ _ e => pureB ty ok e
  | .declare .. => true
  | .assign ts => ts.all fun q => pureB ty ok q.2
  | .continue_ => true
  | .loop b => goodB ty ok b
  | .if_ c t e => pureB ty ok c && goodB ty ok t && goodB ty ok e
  | .match_ (.var _) (.named n _) arms none =>
    match ty.get? n with
    | some d => armsCoherent ty d arms && goodArms ty ok arms
    | none => false
  | _ => false
def goodArms (ty : Types) (ok : Name → Bool) : List Arm → Bool
  | [] => true
  | .mk _ _ b :: arms => goodB ty ok b && goodArms ty ok arms
def goodB (ty : Types) (ok : Name → Bool) : List Stmt → Bool
  | [] => true
  | s :: ss => goodS ty ok s && goodB ty ok ss
end

/-! ## The statement theorem -/

theorem lowerB_cons {cx : Cx} {st : Stmt} {ss : List Stmt} {tb : List TStmt}
    (h : lowerB cx (st :: ss) = some tb) :
    ∃ ts tr, lowerS cx st = some ts ∧ lowerB cx ss = some tr ∧ tb = ts ++ tr := by
  simp only [lowerB] at h
  cases hs : lowerS cx st with
  | none => simp [hs] at h
  | some ts =>
    cases hr : lowerB cx ss with
    | none => simp [hs, hr] at h
    | some tr => simp [hs, hr] at h; exact ⟨ts, tr, rfl, rfl, h.symm⟩

theorem goodS_match_shape {ty : Types} {ok : Name → Bool} {sc : Expr} {t : Ty} {arms : List Arm}
    {dfl : Option (List Stmt)} (h : goodS ty ok (.match_ sc t arms dfl) = true) :
    ∃ y n as, sc = .var y ∧ t = .named n as ∧ dfl = none := by
  cases sc <;> cases t <;> cases dfl <;> simp [goodS] at h ⊢

theorem lowerArms_cons {cx : Cx} {d : TypeDecl} {x c : String} {bs : List (String × String)}
    {b : List Stmt} {arms : List Arm} {cs : List (String × List TStmt)}
    (h : lowerArms cx d x (.mk c bs b :: arms) = some cs) :
    ∃ tb rest, lowerB cx b = some tb ∧ lowerArms cx d x arms = some rest ∧
      cs = (ctorStr d c, lowerBinds x b bs ++ tb ++ (if terminates b then [] else [.brk])) :: rest := by
  simp only [lowerArms] at h
  cases hb : lowerB cx b with
  | none => simp [hb] at h
  | some tb =>
    cases hr : lowerArms cx d x arms with
    | none => simp [hb, hr] at h
    | some rest =>
      simp [hb, hr] at h
      exact ⟨tb, rest, rfl, rfl, by rw [← h, List.append_assoc]⟩

mutual
theorem sim_stmt {ty : Types} {tp : TProg} {p : Program} {okB : Name → Bool} {cx : Cx}
    (hT : cx.types = ty) :
    ∀ (st : Stmt), goodS ty okB st = true → ∀ {ts : List TStmt}, lowerS cx st = some ts →
      StmtSim ty tp p (fun f => okB f = true) st ts
  | .let_ n t e, hg, ts, hl => by
    simp only [goodS] at hg
    obtain ⟨hsafe, re, a, x, hle, rfl, hx⟩ := lowerS_let hl
    have he := pureB_sound ty okB e hg
    refine StmtSim.single ?_
    intro d env tenv s s' fl hk hr h
    cases d with
    | zero => exact (runM_failWith_ne (by simpa [execStmtD, depthExhausted] using h)).elim
    | succ d =>
      obtain ⟨v, s0, s2, hv, rfl⟩ := ir_let_inv h
      obtain ⟨n1, tv, hen, hrv⟩ := sim_pure (tp := tp) hT he hle (hk.mono (Nat.le_succ _)) hr hv
      obtain ⟨n2, hx2⟩ : ∃ n2, evalE tp n2 tenv x = some tv := by
        obtain ⟨n', hen'⟩ := evalE_wrap hen re.2 1
        rcases hx with rfl | rfl
        · exact ⟨n', hen'⟩
        · exact ⟨n' + 1, by simpa [evalE, wrapP] using hen'⟩
      exact ⟨n2 + 1, _, by simp [execStmt, hx2],
        RFlow.next (REnv.cons (Rep.coerce hsafe hrv) hr)⟩
  | .return_ e, hg, ts, hl => by
    simp only [goodS] at hg
    obtain ⟨re, hle, rfl⟩ := lowerS_return hl
    have he := pureB_sound ty okB e hg
    refine StmtSim.single ?_
    intro d env tenv s s' fl hk hr h
    cases d with
    | zero => exact (runM_failWith_ne (by simpa [execStmtD, depthExhausted] using h)).elim
    | succ d =>
      obtain ⟨v, s1, hv, rfl⟩ := ir_return_inv h
      obtain ⟨n1, tv, hen, hrv⟩ := sim_pure (tp := tp) hT he hle (hk.mono (Nat.le_succ _)) hr hv
      obtain ⟨n', hen'⟩ := evalE_wrap hen re.2 0
      exact ⟨n' + 1, .ret tv, by simp [execStmt, wrapP, hen'], RFlow.ret hrv⟩
  | .if_ c t e, hg, ts, hl => by
    simp only [goodS, Bool.and_eq_true] at hg
    obtain ⟨⟨hc, ht⟩, he⟩ := hg
    obtain ⟨rc, tt, ee, hlc, hlt, hle, hshape⟩ := lowerS_if' hl
    have hth : BlockSim ty tp p (fun f => okB f = true) t tt := sim_block hT t ht hlt
    have hel : BlockSim ty tp p (fun f => okB f = true) e ee := sim_block hT e he hle
    have hpure := pureB_sound ty okB c hc
    rcases hshape with ⟨rfl, rfl, rfl⟩ | ⟨rfl, hne, rfl⟩ | ⟨hne, rfl, rfl⟩ | ⟨hne, hne2, rfl⟩ |
      ⟨c'', t'', e'', rfl, rfl⟩
    · rename_i d env tenv s s' fl
      intro hk hr h
      cases d with
      | zero => exact (runM_failWith_ne (by simpa [execStmtD, depthExhausted] using h)).elim
      | succ d =>
        obtain ⟨b, s0, s1, hcv, hbr⟩ := ir_if_inv h
        cases b
        · exact ⟨0, _, execBlock_nil, hel.nil_flow (hk.mono (Nat.le_succ _)) hr (by simpa using hbr)⟩
        · exact ⟨0, _, execBlock_nil, hth.nil_flow (hk.mono (Nat.le_succ _)) hr (by simpa using hbr)⟩
    · refine StmtSim.single ?_
      intro d env tenv s s' fl hk hr h
      exact sim_if_neg hT hpure hlc hth.nil_else hel.scoped hk hr h
    · refine StmtSim.single ?_
      intro d env tenv s s' fl hk hr h
      exact sim_if_stmt hT hpure hlc hth.scoped hel.nil_else hk hr h
    · refine StmtSim.single ?_
      intro d env tenv s s' fl hk hr h
      exact sim_if_stmt hT hpure hlc hth.scoped hel.elseBlk hk hr h
    · refine StmtSim.single ?_
      intro d env tenv s s' fl hk hr h
      exact sim_if_stmt hT hpure hlc hth.scoped hel.elif hk hr h
  | .match_ sc t0 arms dfl, hg, ts, hl => by
    obtain ⟨y, n0, as0, rfl, rfl, rfl⟩ := goodS_match_shape hg
    simp only [goodS] at hg
    obtain ⟨x, n, as, d, cs, hsc, hty, hd, -, -, harms, hlcs, rfl⟩ := lowerS_match hl
    cases hsc; cases hty
    rw [hT] at hd
    rw [hd] at hg
    simp only [Bool.and_eq_true] at hg
    have hcs := sim_arms (tp := tp) (p := p) hT d y arms hg.2 hlcs
    refine StmtSim.single ?_
    intro D env tenv s s' fl hk hr h
    exact sim_match_core hd harms hg.1 hcs hk hr h
  | .declare n t, hg, ts, hl => by
    rw [lowerS_declare hl]; exact sim_declare
  | .var_ n t e, hg, ts, hl => by
    simp only [goodS] at hg
    exact sim_var hT (pureB_sound ty okB e hg) hl
  | .continue_, hg, ts, hl => by
    rw [lowerS_continue hl]; exact sim_continue
  | .loop b, hg, ts, hl => by
    simp only [goodS] at hg
    obtain ⟨tb, hlb, rfl⟩ := lowerS_loop hl
    exact sim_loop (BlockSim.scoped (sim_block hT b hg hlb))
  | .assign ts, hg, r, hl => by
    simp only [goodS] at hg
    exact sim_assign hT (fun q hq => pureB_sound ty okB q.2 (List.all_eq_true.mp hg q hq)) hl
  | .unreachable_, hg, _, _ => by simp [goodS] at hg

theorem sim_arms {ty : Types} {tp : TProg} {p : Program} {okB : Name → Bool} {cx : Cx}
    (hT : cx.types = ty) (d : TypeDecl) (x : String) :
    ∀ (arms : List Arm), goodArms ty okB arms = true → ∀ {cs : List (String × List TStmt)},
      lowerArms cx d x arms = some cs → ArmsSim ty tp p (fun f => okB f = true) x d arms cs
  | [], _, cs, hl => by
    simp only [lowerArms, Option.some.injEq] at hl
    subst hl
    exact ArmsSim.nil
  | .mk c bs b :: arms, hg, cs, hl => by
    simp only [goodArms, Bool.and_eq_true] at hg
    obtain ⟨tb, rest, hb, hr, rfl⟩ := lowerArms_cons hl
    exact ArmsSim.cons (sim_block hT b hg.1 hb) (sim_arms hT d x arms hg.2 hr)

theorem sim_block {ty : Types} {tp : TProg} {p : Program} {okB : Name → Bool} {cx : Cx}
    (hT : cx.types = ty) :
    ∀ (b : List Stmt), goodB ty okB b = true → ∀ {tb : List TStmt}, lowerB cx b = some tb →
      BlockSim ty tp p (fun f => okB f = true) b tb
  | [], _, tb, hl => by
    simp only [lowerB, Option.some.injEq] at hl
    subst hl
    exact fun hk hr h => BlockSim.nil hk hr h
  | st :: ss, hg, tb, hl => by
    simp only [goodB, Bool.and_eq_true] at hg
    obtain ⟨ts, tr, hs, hr, rfl⟩ := lowerB_cons hl
    exact BlockSim.cons (sim_stmt hT st hg.1 hs) (sim_block hT ss hg.2 hr)
end

/-! ## Functions: induction on the call depth -/

/-- The program `p` and the tree program `tp` agree on the functions `okB` names: each is
translated by `lowerFn`, its tree is `tp`'s, and its body is in the covered fragment (whose
calls are to functions `okB` names too). -/
def CoveredFns (ty : Types) (tp : TProg) (p : Program) (okB : Name → Bool) : Prop :=
  ∀ f, okB f = true →
    (∃ op, OpqOp op ∧ f = opName op ∧ p.fns[f]? = none) ∨
    ∃ dec tf, p.fns[f]? = some dec ∧ tp.fns[f]? = some tf ∧
      lowerFn ty dec = some tf ∧ goodB ty okB dec.body = true

/-- `CoveredFns`, and the primitives written as `opq` nodes that `okB` names (`opName`) have
their host model representing them (`HostGood`). -/
def Covered (ty : Types) (tp : TProg) (p : Program) (okB : Name → Bool) : Prop :=
  CoveredFns ty tp p okB ∧ (∀ op, OpqOp op → okB (opName op) = true → HostGood ty op)

theorem sim_calls {ty : Types} {tp : TProg} {p : Program} {okB : Name → Bool}
    (hS : Covered ty tp p okB) :
    ∀ d f, okB f = true → CalleeSim ty tp p f d := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro f hf dec args targs s s' v hdec hr h
    obtain ⟨dec', tf, hp, ht, hlow, hg⟩ : ∃ dec' tf, p.fns[f]? = some dec' ∧ tp.fns[f]? = some tf ∧
        lowerFn ty dec' = some tf ∧ goodB ty okB dec'.body = true := by
      rcases hS.1 f hf with ⟨op, _, _, hn⟩ | h
      · rw [hn] at hdec; cases hdec
      · exact h
    rw [hdec] at hp
    cases hp
    obtain ⟨hdecl, hlb, hsafe, hret⟩ := lowerFn_inv hlow
    have hk : ∀ D, D ≤ d → CallsOK ty tp p (fun f => okB f = true) D :=
      fun D hD => ⟨fun k hk' f' hf' => ih k (Nat.lt_of_lt_of_le hk' hD) f' hf', hS.2⟩
    cases d with
    | zero => exact (runM_failWith_ne (by simpa [callFnD, depthExhausted] using h)).elim
    | succ d =>
      simp only [callFnD] at h
      obtain ⟨u, s0, htk, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
      by_cases hcnd : (dec.params.length != args.length) = true
      · rw [if_pos hcnd] at h2
        obtain ⟨u2, s1, hc, -⟩ := runM_bind_inv _ _ _ _ _ _ h2
        exact (runM_failWith_ne hc).elim
      have hlen : dec.params.length = args.length := by simpa using hcnd
      rw [if_neg hcnd] at h2
      have h4 := runM_try_inv h2 (fun e s1 r' hh => runM_throw_ne hh)
      cases d with
      | zero => exact (runM_failWith_ne (by simpa [runBodyD, depthExhausted] using h4)).elim
      | succ d =>
        simp only [runBodyD] at h4
        obtain ⟨fl, s2, hb, h5⟩ := runM_bind_inv _ _ _ _ _ _ h4
        cases fl with
        | next e => exact (runM_failWith_ne h5).elim
        | cont e => exact (runM_failWith_ne h5).elim
        | ret v0 =>
          have h6 : runM (pure (Eval.coerce dec.ret v0) : EvalM Val) p s2 = .ok (v, s') := h5
          obtain ⟨hr0, -⟩ := runM_pure_ok h6
          have hlenT : targs.length = args.length := hr.length_eq.symm
          have henv := renv_params dec.params args targs hsafe hr hlen.symm
          have hbs : BlockSim ty tp p (fun f => okB f = true) dec.body tf.body :=
            sim_block (cx := { types := ty, muts := mutsB [] dec.body }) rfl dec.body hg hlb
          obtain ⟨n, tfl, hex, hrf⟩ := hbs (hk d (Nat.le_trans (Nat.le_succ d) (Nat.le_succ _))) henv hb
          cases hrf with
          | @ret _ tv0 hrv =>
            refine ⟨n + 1, tv0, ?_, ?_⟩
            · simp only [callF, ht, hdecl]
              have : (dec.params.map (·.1)).length = targs.length := by simp [hlen, hlenT]
              simp [this, hex]
            · rw [hr0]; exact Rep.coerce hret hrv

/-- **Link 3, TypeScript, for the covered functions.** If the IR evaluator returns `v` from `f` on
`args`, the tree evaluator, at some depth, returns a host value representing `v` on the
representing arguments. -/
theorem sim_call {ty : Types} {tp : TProg} {p : Program} {okB : Name → Bool}
    (hS : Covered ty tp p okB) {f : Name} (hf : okB f = true)
    {args : List Val} {targs : List TVal} (hr : RepL ty args targs) {fuel : Nat} {v : Val}
    (h : evalCall p f args fuel = .ok v) :
    ∃ n tv, tsCall tp n f targs = some tv ∧ Rep ty v tv := by
  obtain ⟨dec, tf, hp, -, -, -⟩ : ∃ dec tf, p.fns[f]? = some dec ∧ tp.fns[f]? = some tf ∧
      lowerFn ty dec = some tf ∧ goodB ty okB dec.body = true := by
    rcases hS.1 f hf with ⟨op, _, _, hn⟩ | h
    · simp [evalCall, hn] at h
    · exact h
  unfold evalCall at h
  rw [hp] at h
  dsimp only at h
  cases hres : ((callFnD (depthBound p fuel) dec args).run p).run { fuel := fuel } with
  | error e => rw [hres] at h; cases h
  | ok r =>
    rw [hres] at h
    have hv : r.1 = v := Except.ok.inj h
    have hres' : runM (callFnD (depthBound p fuel) dec args) p { fuel := fuel } = .ok r := hres
    obtain ⟨n, tv, hc, hrv⟩ := sim_calls hS (depthBound p fuel) f hf hp hr (v := r.1) (s' := r.2)
      (by rw [← hv] at *; simpa using hres')
    exact ⟨n, tv, hc, by rw [← hv]; exact hrv⟩

end Correctness.Target.TS

#print axioms Correctness.Target.TS.sim_call
