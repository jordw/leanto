import Correctness.Target.TS.Opq
import Leanto.Backend.TSCheck

/-!
# Link 3, TypeScript: the statement simulation with kinds (proofs-0.8)

`Stmt.lean`, `Loops.lean` and `Match.lean` relate the IR's environment to the host's by
`Rep` alone (`REnv`). The checker (`Leanto/Backend/TSCheck.lean`) knows more of a
variable's host value: its kind (`Kind`: not `null`, a `bigint` in the range of a width),
one per variable name in a function (`Γ`). `RepK` is `Rep` with the kind's fact on the
host value; `REnvK` relates environments binding by binding, each `RepK` at the kind of its
name or both values `undefined` (`RepB`: a declared variable not yet assigned, which the IR
never reads); `RFlowK` relates how a statement ends, a returned value at the function's
return kind.

The definitions and lemmas below are those of `Stmt.lean`, `Loops.lean` and `Match.lean`
with `REnvK`/`RFlowK` for `REnv`/`RFlow` (same names, in namespace `K`).
-/

namespace Correctness.Target.TS.K

open Leanto.IR Leanto.IR.Eval Correctness.Eval
open Leanto.Backend.TS.Ast Leanto.Backend.TS.Lower Leanto.Backend.TS.Check
open Correctness.Target.TS
open Lean (Name)

/-- The fact a kind states of a host value. -/
def KOk : Kind → TVal → Prop
  | .any, _ => True
  | .solid, t => t ≠ .null ∧ t ≠ .undef
  | .ubig b, t => ∃ i : Int, t = .big i ∧ 0 ≤ i ∧ i < 2 ^ b
  | .sbig b, t => ∃ i : Int, t = .big i ∧ -(2 ^ (b - 1)) ≤ i ∧ i < 2 ^ (b - 1)
  | .lst, t => ∃ xs, t = chainOf xs
  | .jarr, t => ∃ xs, t = .arr xs
  | .opt, t => t = .obj (some "none") [] ∨ ∃ x, t = .obj (some "some") [("val", x)]
  | .unbound, _ => False

/-- What a kind states of the IR value: `lst`, a list. (A chain of cons cells represents
only a list, but a union value whose tags are `nil` and `cons` has the same host form: the
kind of a variable a `match` reads as a list says the IR value is one.) -/
def KV : Kind → Val → Prop
  | .lst, v => ∃ xs, v = .list xs
  | .opt, v => ∃ o, v = .opt o
  | _, _ => True

/-- `v` is represented by `t`, of kind `k`. -/
def RepK (ty : Types) (k : Kind) (v : Val) (t : TVal) : Prop := Rep ty v t ∧ KOk k t ∧ KV k v

/-- A binding: `RepK`, or a variable declared and not yet assigned (of a kind other than
`unbound`: no binding has a name of that kind). -/
def RepB (ty : Types) (k : Kind) (v : Val) (t : TVal) : Prop :=
  (v = .undef ∧ t = .undef ∧ k ≠ .unbound) ∨ RepK ty k v t

/-- No binding is of kind `unbound`. -/
theorem RepB.not_unbound {ty : Types} {v : Val} {t : TVal} (h : RepB ty .unbound v t) : False := by
  rcases h with ⟨-, -, h⟩ | ⟨-, h, -⟩
  · exact h rfl
  · exact h

theorem RepK.rep {ty : Types} {k : Kind} {v : Val} {t : TVal} (h : RepK ty k v t) : Rep ty v t := h.1

theorem RepK.any {ty : Types} {v : Val} {t : TVal} (h : Rep ty v t) : RepK ty .any v t :=
  ⟨h, trivial, trivial⟩

theorem RepK.of {ty : Types} {k : Kind} {v : Val} {t : TVal} (h : Rep ty v t) (hk : KOk k t)
    (hv : KV k v) : RepK ty k v t := ⟨h, hk, hv⟩

theorem KV.mono {k k' : Kind} (hle : k.le k' = true) {v : Val} (h : KV k v) : KV k' v := by
  cases k <;> cases k' <;> simp_all [Kind.le, KV]

/-- Every value is of a kind at most `solid` as far as the IR value goes. -/
theorem KV.of_solid {k : Kind} (hle : Kind.solid.le k = true) {v : Val} : KV k v := by
  cases k <;> simp_all [Kind.le, KV]

/-- A tagged option is neither `null` nor `undefined`. -/
theorem KOk.opt_solid {t : TVal} (h : KOk .opt t) : KOk .solid t := by
  rcases h with rfl | ⟨x, rfl⟩ <;> exact ⟨by simp, by simp⟩

theorem KOk.mono {k k' : Kind} (hle : k.le k' = true) {t : TVal} (h : KOk k t) : KOk k' t := by
  cases k <;> cases k' <;> (try exact KOk.opt_solid h) <;> simp_all [Kind.le, KOk]
  all_goals first
    | (obtain ⟨i, rfl, -⟩ := h; simp)
    | (obtain ⟨xs, rfl⟩ := h; cases xs <;> simp [chainOf])
    | skip

theorem RepK.mono {ty : Types} {k k' : Kind} (hle : k.le k' = true) {v : Val} {t : TVal}
    (h : RepK ty k v t) : RepK ty k' v t := ⟨h.1, KOk.mono hle h.2.1, KV.mono hle h.2.2⟩

inductive RepKL (ty : Types) : List Kind → List Val → List TVal → Prop
  | nil : RepKL ty [] [] []
  | cons {k : Kind} {v : Val} {t : TVal} {ks : List Kind} {vs : List Val} {ts : List TVal} :
      RepK ty k v t → RepKL ty ks vs ts → RepKL ty (k :: ks) (v :: vs) (t :: ts)

theorem RepKL.rep {ty : Types} {ks : List Kind} {vs : List Val} {ts : List TVal}
    (h : RepKL ty ks vs ts) : RepL ty vs ts := by
  induction h with
  | nil => exact RepL.nil
  | cons hv _ ih => exact RepL.cons hv.rep ih

theorem RepKL.length_eq {ty : Types} {ks : List Kind} {vs : List Val} {ts : List TVal}
    (h : RepKL ty ks vs ts) : ks.length = vs.length ∧ vs.length = ts.length := by
  induction h with
  | nil => simp
  | cons _ _ ih => simp [ih.1, ih.2]

/-- The IR's bindings and the host's, each of the kind of its name. -/
inductive REnvK (ty : Types) (Γ : String → Kind) : Eval.Env → Env → Prop
  | nil : REnvK ty Γ [] []
  | cons {n : String} {v : Val} {t : TVal} {e : Eval.Env} {te : Env} :
      RepB ty (Γ n) v t → REnvK ty Γ e te → REnvK ty Γ ((n, v) :: e) ((n, t) :: te)

/-- How a statement ended; a returned value is of the return kind `r`. -/
inductive RFlowK (ty : Types) (Γ : String → Kind) (r : Kind) : Eval.Flow → Flow → Prop
  | next {e : Eval.Env} {te : Env} : REnvK ty Γ e te → RFlowK ty Γ r (.next e) (.next te)
  | ret {v : Val} {t : TVal} : RepK ty r v t → RFlowK ty Γ r (.ret v) (.ret t)
  | cont {e : Eval.Env} {te : Env} : REnvK ty Γ e te → RFlowK ty Γ r (.cont e) (.cont te)

theorem REnvK.length_eq {ty : Types} {Γ : String → Kind} {e : Eval.Env} {te : Env}
    (h : REnvK ty Γ e te) : e.length = te.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem REnvK.drop {ty : Types} {Γ : String → Kind} {e : Eval.Env} {te : Env}
    (h : REnvK ty Γ e te) (k : Nat) : REnvK ty Γ (e.drop k) (te.drop k) := by
  induction h generalizing k with
  | nil => simpa using REnvK.nil
  | cons hv _ ih =>
    cases k with
    | zero => exact REnvK.cons hv ‹_›
    | succ k => exact ih k

theorem REnvK.lookup {ty : Types} {Γ : String → Kind} {e : Eval.Env} {te : Env}
    (h : REnvK ty Γ e te) {n : String} {v : Val} (hv : e.lookup n = some v) :
    ∃ t, te.lookup n = some t ∧ RepB ty (Γ n) v t := by
  induction h with
  | nil => simp [List.lookup] at hv
  | @cons m w t e te hw _ ih =>
    by_cases hnm : m = n
    · subst hnm
      rw [lookup_cons_eq] at hv
      cases hv
      exact ⟨t, lookup_cons_eq _ _ _, hw⟩
    · rw [lookup_cons_ne hnm] at hv
      rw [lookup_cons_ne hnm]
      exact ih hv

theorem rflow_trim {ty : Types} {Γ : String → Kind} {r : Kind} {env : Eval.Env} {tenv : Env}
    {fl : Eval.Flow} {tfl : Flow}
    (hr : REnvK ty Γ env tenv) (h : RFlowK ty Γ r fl tfl) :
    RFlowK ty Γ r (trimF env fl) (trimT tenv tfl) := by
  cases h with
  | next hr' =>
    simp only [trimF, trimT]
    rw [hr'.length_eq, hr.length_eq]; exact RFlowK.next (hr'.drop _)
  | cont hr' =>
    simp only [trimF, trimT]
    rw [hr'.length_eq, hr.length_eq]; exact RFlowK.cont (hr'.drop _)
  | ret hv => exact RFlowK.ret hv

/-- The kinds of a declaration's parameters and of its result. -/
def sigKinds (dec : FnDecl) : List Kind := (sigOf dec).1

/-- A function `f` is simulated by its tree at call depth `k`, on arguments of its
parameters' kinds, with a result of its return type's kind. -/
def CalleeSim (ty : Types) (tp : TProg) (p : Program) (f : Name) (k : Nat) : Prop :=
  ∀ {dec : FnDecl} {args : List Val} {targs : List TVal} {s s' : EvalState} {v : Val},
    p.fns[f]? = some dec → RepKL ty (sigKinds dec) args targs →
    runM (callFnD k dec args) p s = .ok (v, s') →
    ∃ n tv, callF tp n f targs = some tv ∧ RepK ty (tyKind dec.ret) v tv

structure CallsOK (ty : Types) (tp : TProg) (p : Program) (ok : Name → Prop) (d : Nat) : Prop where
  calls : ∀ k, k < d → ∀ f, ok f → CalleeSim ty tp p f k
  host : ∀ op, OpqOp op → HostGood ty op

theorem CallsOK.mono {ty : Types} {tp : TProg} {p : Program} {ok : Name → Prop} {d d' : Nat}
    (h : CallsOK ty tp p ok d) (hd : d' ≤ d) : CallsOK ty tp p ok d' :=
  ⟨fun k hk f hf => h.calls k (Nat.lt_of_lt_of_le hk hd) f hf, h.host⟩

section
variable (ty : Types) (Γ : String → Kind) (r : Kind) (tp : TProg) (p : Program) (ok : Name → Prop)

def StmtSim (st : Stmt) (ts : List TStmt) : Prop :=
  ∀ {d : Nat} {env : Eval.Env} {tenv : Env} {s s' : EvalState} {fl : Eval.Flow},
    CallsOK ty tp p ok d → REnvK ty Γ env tenv → runM (execStmtD d env st) p s = .ok (fl, s') →
    ∃ n tfl, execBlock tp n tenv ts = some tfl ∧ RFlowK ty Γ r fl tfl

def BlockSim (b : List Stmt) (tb : List TStmt) : Prop :=
  ∀ {d : Nat} {env : Eval.Env} {tenv : Env} {s s' : EvalState} {fl : Eval.Flow},
    CallsOK ty tp p ok d → REnvK ty Γ env tenv → runM (execBlockD d env b) p s = .ok (fl, s') →
    ∃ n tfl, execBlock tp n tenv tb = some tfl ∧ RFlowK ty Γ r fl tfl

def ScopedSim (b : List Stmt) (tb : List TStmt) : Prop :=
  ∀ {d : Nat} {env : Eval.Env} {tenv : Env} {s s' : EvalState} {fl : Eval.Flow},
    CallsOK ty tp p ok d → REnvK ty Γ env tenv → runM (scopedBlockD d env env b) p s = .ok (fl, s') →
    ∃ n tfl, scopedB tp n tenv tenv tb = some tfl ∧ RFlowK ty Γ r fl tfl

def ElseSim (b : List Stmt) (te : TElse) : Prop :=
  ∀ {d : Nat} {env : Eval.Env} {tenv : Env} {s s' : EvalState} {fl : Eval.Flow},
    CallsOK ty tp p ok d → REnvK ty Γ env tenv → runM (scopedBlockD d env env b) p s = .ok (fl, s') →
    ∃ n tfl, execElse tp n tenv te = some tfl ∧ RFlowK ty Γ r fl tfl
end

variable {ty : Types} {Γ : String → Kind} {r : Kind} {tp : TProg} {p : Program} {ok : Name → Prop}
theorem BlockSim.scoped {b : List Stmt} {tb : List TStmt}
    (h : BlockSim ty Γ r tp p ok b tb) : ScopedSim ty Γ r tp p ok b tb := by
  intro d env tenv s s' fl hk hr hrun
  cases d with
  | zero => exact (runM_failWith_ne (by simpa [scopedBlockD, depthExhausted] using hrun)).elim
  | succ d =>
    obtain ⟨fl0, h1, rfl⟩ := scopedBlock_inv hrun
    obtain ⟨n, tfl, hb, hrf⟩ := h (hk.mono (Nat.le_succ _)) hr h1
    exact ⟨n + 1, _, scopedB_ok hb, rflow_trim hr hrf⟩

theorem BlockSim.elseBlk {b : List Stmt} {tb : List TStmt}
    (h : BlockSim ty Γ r tp p ok b tb) : ElseSim ty Γ r tp p ok b (.blk tb) := by
  intro d env tenv s s' fl hk hr hrun
  obtain ⟨n, tfl, hb, hrf⟩ := h.scoped hk hr hrun
  exact ⟨n + 1, tfl, by simpa [execElse] using hb, hrf⟩

theorem BlockSim.nil_else {b : List Stmt} (h : BlockSim ty Γ r tp p ok b []) :
    ElseSim ty Γ r tp p ok b .none := by
  intro d env tenv s s' fl hk hr hrun
  obtain ⟨n, tfl, hb, hrf⟩ := h.scoped hk hr hrun
  cases n with
  | zero => simp [scopedB] at hb
  | succ n =>
    simp only [scopedB, execBlock_nil] at hb
    cases hb
    exact ⟨1, _, rfl, by simpa [trimT] using hrf⟩

theorem BlockSim.nil :
    BlockSim ty Γ r tp p ok [] [] := by
  intro d env tenv s s' fl hk hr hrun
  simp only [execBlockD] at hrun
  obtain ⟨rfl, rfl⟩ := runM_pure_ok hrun
  exact ⟨1, _, rfl, RFlowK.next hr⟩

theorem BlockSim.cons {st : Stmt} {rest : List Stmt} {ts tr : List TStmt}
    (hs : StmtSim ty Γ r tp p ok st ts) (hb : BlockSim ty Γ r tp p ok rest tr) :
    BlockSim ty Γ r tp p ok (st :: rest) (ts ++ tr) := by
  intro d env tenv s s' fl hk hr h
  cases d with
  | zero => exact (runM_failWith_ne (by simpa [execBlockD, depthExhausted] using h)).elim
  | succ d =>
    obtain ⟨fl0, s1, hst, hnext, hother⟩ := ir_block_cons_inv h
    obtain ⟨n, tfl, hts, hrf⟩ := hs (hk.mono (Nat.le_succ _)) hr hst
    cases hrf with
    | next hr' =>
      obtain ⟨n3, tfl2, hb2, hrf2⟩ := hb (hk.mono (Nat.le_succ _)) hr' (hnext _ rfl)
      obtain ⟨k, hkk⟩ := execBlock_append_next ts hts hb2
      exact ⟨k, tfl2, hkk, hrf2⟩
    | cont hr' =>
      obtain ⟨rfl, rfl⟩ := hother (by intro e h; cases h)
      exact ⟨n, _, execBlock_append_other ts hts (by intro e h; cases h), RFlowK.cont hr'⟩
    | ret hv =>
      obtain ⟨rfl, rfl⟩ := hother (by intro e h; cases h)
      exact ⟨n, _, execBlock_append_other ts hts (by intro e h; cases h), RFlowK.ret hv⟩


/-! ## Inversion of the translator on statements -/


theorem BlockSim.elif {e : List Stmt} {c : TExpr} {t : List TStmt} {e' : TElse}
    (h : BlockSim ty Γ r tp p ok e [.ifS c t e']) : ElseSim ty Γ r tp p ok e (.elif c t e') := by
  intro d env tenv s s' fl hk hr hrun
  cases d with
  | zero => exact (runM_failWith_ne (by simpa [scopedBlockD, depthExhausted] using hrun)).elim
  | succ d =>
    obtain ⟨fl0, h1, rfl⟩ := scopedBlock_inv hrun
    obtain ⟨n, tfl, hb, hrf⟩ := h (hk.mono (Nat.le_succ _)) hr h1
    cases n with
    | zero => simp [execBlock] at hb
    | succ n =>
      rw [execBlock_single] at hb
      have htr := execStmt_ifS_trim hb
      have hrf' := rflow_trim hr hrf
      rw [htr] at hrf'
      cases n with
      | zero => simp [execStmt] at hb
      | succ k =>
        refine ⟨k + 1, tfl, ?_, hrf'⟩
        simpa [execStmt, execElse] using hb

theorem BlockSim.nil_flow {b : List Stmt} (h : BlockSim ty Γ r tp p ok b []) {d : Nat}
    {env : Eval.Env} {tenv : Env} {s s' : EvalState} {fl : Eval.Flow}
    (hk : CallsOK ty tp p ok d) (hr : REnvK ty Γ env tenv)
    (hrun : runM (scopedBlockD d env env b) p s = .ok (fl, s')) : RFlowK ty Γ r fl (.next tenv) := by
  obtain ⟨n, tfl, hb, hrf⟩ := h.scoped hk hr hrun
  have := scopedB_nil hb
  subst this
  exact hrf




theorem StmtSim.single {ty : Types} {tp : TProg} {p : Program} {ok : Name → Prop} {st : Stmt}
    {ts : TStmt}
    (h : ∀ {d : Nat} {env : Eval.Env} {tenv : Env} {s s' : EvalState} {fl : Eval.Flow},
      CallsOK ty tp p ok d → REnvK ty Γ env tenv → runM (execStmtD d env st) p s = .ok (fl, s') →
      ∃ n tfl, execStmt tp n tenv ts = some tfl ∧ RFlowK ty Γ r fl tfl) :
    StmtSim ty Γ r tp p ok st [ts] := by
  intro d env tenv s s' fl hk hr hrun
  obtain ⟨n, tfl, hx, hrf⟩ := h hk hr hrun
  exact ⟨n + 1, tfl, by rw [execBlock_single]; exact hx, hrf⟩

theorem sim_declare {ty : Types} {tp : TProg} {p : Program} {ok : Name → Prop} {n : String} {t : Ty}
    (hn : Γ n ≠ .unbound) :
    StmtSim ty Γ r tp p ok (.declare n t) [.letD n t] := by
  refine StmtSim.single ?_
  intro d env tenv s s' fl hk hr h
  cases d with
  | zero => exact (runM_failWith_ne (by simpa [execStmtD, depthExhausted] using h)).elim
  | succ d =>
    simp only [execStmtD] at h
    obtain ⟨u, s0, htick, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
    obtain ⟨rfl, rfl⟩ := runM_pure_ok h2
    exact ⟨1, _, rfl, RFlowK.next (REnvK.cons (Or.inl ⟨rfl, rfl, hn⟩) hr)⟩

theorem sim_continue {ty : Types} {tp : TProg} {p : Program} {ok : Name → Prop} :
    StmtSim ty Γ r tp p ok .continue_ [.cont] := by
  refine StmtSim.single ?_
  intro d env tenv s s' fl hk hr h
  cases d with
  | zero => exact (runM_failWith_ne (by simpa [execStmtD, depthExhausted] using h)).elim
  | succ d =>
    simp only [execStmtD] at h
    obtain ⟨rfl, rfl⟩ := runM_pure_ok h
    exact ⟨1, _, rfl, RFlowK.cont hr⟩

theorem sim_loop_run {ty : Types} {tp : TProg} {p : Program} {ok : Name → Prop} {body : List Stmt}
    {tb : List TStmt} (hs : ScopedSim ty Γ r tp p ok body tb) :
    ∀ (d : Nat) {env : Eval.Env} {tenv : Env} {s s' : EvalState} {fl : Eval.Flow},
      CallsOK ty tp p ok d → REnvK ty Γ env tenv →
      runM (runLoopD d env body) p s = .ok (fl, s') →
      ∃ n tfl, runLoop tp n tenv tb = some tfl ∧ RFlowK ty Γ r fl tfl
  | 0, env, tenv, s, s', fl, hk, hr, h =>
    (runM_failWith_ne (by simpa [runLoopD, depthExhausted] using h)).elim
  | d + 1, env, tenv, s, s', fl, hk, hr, h => by
    simp only [runLoopD] at h
    obtain ⟨u, s0, htick, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
    obtain ⟨fl0, s1, hb, h3⟩ := runM_bind_inv _ _ _ _ _ _ h2
    obtain ⟨n1, tfl0, hsc, hrf⟩ := hs (hk.mono (Nat.le_succ _)) hr hb
    cases fl0 with
    | ret v =>
      obtain ⟨rfl, rfl⟩ := runM_pure_ok h3
      cases hrf with
      | ret hv => exact ⟨n1 + 1, _, by simp [runLoop, hsc], RFlowK.ret hv⟩
    | next e =>
      cases hrf with
      | next hre =>
        obtain ⟨n2, tfl, hl, hrf2⟩ := sim_loop_run hs d (hk.mono (Nat.le_succ _)) hre h3
        refine ⟨max n1 n2 + 1, tfl, ?_, hrf2⟩
        have a1 := scopedB_mono (Nat.le_max_left n1 n2) hsc
        have a2 := runLoop_mono (Nat.le_max_right n1 n2) hl
        simp [runLoop, a1, a2]
    | cont e =>
      cases hrf with
      | cont hre =>
        obtain ⟨n2, tfl, hl, hrf2⟩ := sim_loop_run hs d (hk.mono (Nat.le_succ _)) hre h3
        refine ⟨max n1 n2 + 1, tfl, ?_, hrf2⟩
        have a1 := scopedB_mono (Nat.le_max_left n1 n2) hsc
        have a2 := runLoop_mono (Nat.le_max_right n1 n2) hl
        simp [runLoop, a1, a2]

theorem sim_loop {ty : Types} {tp : TProg} {p : Program} {ok : Name → Prop} {body : List Stmt}
    {tb : List TStmt} (hs : ScopedSim ty Γ r tp p ok body tb) :
    StmtSim ty Γ r tp p ok (.loop body) [.loop tb] := by
  refine StmtSim.single ?_
  intro d env tenv s s' fl hk hr h
  cases d with
  | zero => exact (runM_failWith_ne (by simpa [execStmtD, depthExhausted] using h)).elim
  | succ d =>
    simp only [execStmtD] at h
    obtain ⟨n, tfl, hl, hrf⟩ := sim_loop_run hs d (hk.mono (Nat.le_succ _)) hr h
    exact ⟨n + 1, tfl, by simp [execStmt, hl], hrf⟩





/-! ## The translator on a `match` -/

/-- The names the evaluator's `ctorOf` gives to the values that are not user records. -/

inductive ArmsSim (ty : Types) (Γ : String → Kind) (r : Kind) (tp : TProg) (p : Program) (ok : Name → Prop) (x : String)
    (d : TypeDecl) : List Arm → List (String × List TStmt) → Prop
  | nil : ArmsSim ty Γ r tp p ok x d [] []
  | cons {c : String} {bs : List (String × String)} {b : List Stmt} {tb : List TStmt}
      {arms : List Arm} {cs : List (String × List TStmt)}
      (hb : BlockSim ty Γ r tp p ok b tb) (hr : ArmsSim ty Γ r tp p ok x d arms cs) :
      ArmsSim ty Γ r tp p ok x d (.mk c bs b :: arms)
        ((ctorStr d c, lowerBinds x b bs ++ tb ++ (if terminates b then [] else [.brk])) :: cs)

theorem ArmsSim.find {ty : Types} {tp : TProg} {p : Program} {ok : Name → Prop} {x : String}
    {d : TypeDecl} {arms : List Arm} {cs : List (String × List TStmt)}
    (h : ArmsSim ty Γ r tp p ok x d arms cs) {c : String} {lab : String}
    (hcoh : ∀ c0 bs0 b0, Arm.mk c0 bs0 b0 ∈ arms → (c0 == c) = (ctorStr d c0 == lab))
    {c' : String} {bs : List (String × String)} {b : List Stmt}
    (hf : arms.find? (fun | .mk ctor _ _ => ctor == c) = some (.mk c' bs b)) :
    ∃ tb rest, BlockSim ty Γ r tp p ok b tb ∧ c' = c ∧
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


theorem sim_binds {ty : Types} {tp : TProg} {x : String} {u : String → Bool} {tag : Option String}
    {fs : List (String × Val)} {tfs : List (String × TVal)} (hrf : RepF ty fs tfs) :
    ∀ (bs : List (String × String)) {env env' : Eval.Env} {tenv : Env} {p : Program}
      {s s' : EvalState} {c : String},
      (∀ b ∈ bs, b.2 ≠ x) → (∀ b ∈ bs, Γ b.2 = .any) → tenv.lookup x = some (.obj tag tfs) →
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
  | (f, l) :: rest, env, env', tenv, p, s, s', c, hne, hΓ, hx, hr, h => by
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
      have hrvK : RepB ty (Γ l) v tw := by rw [hΓ (f, l) (by simp)]; exact Or.inr (RepK.any hrv)
      obtain ⟨n, tenv', hex, hr'⟩ := sim_binds hrf rest (fun b hb => hne b (List.mem_cons_of_mem _ hb))
        (fun b hb => hΓ b (List.mem_cons_of_mem _ hb)) hx' (REnvK.cons hrvK hr) h2
      have hst : execStmt tp 3 tenv (.const l (u l) none (.member (.id x) f)) =
          some (.next ((l, tw) :: tenv)) := by
        simp only [execStmt, evalE, hx, memberOf, htw]
        simp [htw]
      refine ⟨max 3 n + 1, tenv', ?_, hr'⟩
      rw [List.map_cons, execBlock_cons_next (execStmt_mono (Nat.le_max_left 3 n) hst)]
      exact execBlock_mono (Nat.le_max_right 3 n) hex

/-! ### The value a `match` looks at -/


theorem body_run {ty : Types} {tp : TProg} {p : Program} {ok : Name → Prop}
    {pre tb : List TStmt} {b : List Stmt} {env env' : Eval.Env} {tenv : Env}
    (hbs : BlockSim ty Γ r tp p ok b tb)
    (hbinds : ∃ k tenv', execBlock tp k tenv pre = some (.next tenv') ∧ REnvK ty Γ env' tenv')
    {D : Nat} (hk : CallsOK ty tp p ok (D + 1)) {s3 s' : EvalState} {fl : Eval.Flow}
    (hs : runM (scopedBlockD (D + 1) env env' b) p s3 = .ok (fl, s')) :
    ∃ fl0 tfl, (∃ k2, execBlock tp k2 tenv (pre ++ tb ++ (if terminates b then [] else [.brk])) =
      some (toBrk tfl)) ∧ RFlowK ty Γ r fl0 tfl ∧ fl = trimF env fl0 := by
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
    (hcs : ArmsSim ty Γ r tp p ok x d arms cs) {c : String} {lab : String}
    (hcohL : ∀ c0 bs0 b0, Arm.mk c0 bs0 b0 ∈ arms → (c0 == c) = (ctorStr d c0 == lab))
    {bs : List (String × String)} {b : List Stmt}
    (hf : arms.find? (fun | .mk ctor _ _ => ctor == c) = some (.mk c bs b))
    {disc : TExpr} {tenv : Env} (hdisc : ∃ nd, evalE tp nd tenv disc = some (.str lab))
    {env env' : Eval.Env}
    (hbinds : ∃ k tenv', execBlock tp k tenv (lowerBinds x b bs) = some (.next tenv') ∧
      REnvK ty Γ env' tenv')
    (hr : REnvK ty Γ env tenv) {D : Nat} (hk : CallsOK ty tp p ok D) {s3 s' : EvalState} {fl : Eval.Flow}
    (hs : runM (scopedBlockD D env env' b) p s3 = .ok (fl, s')) {df : TDefault} :
    ∃ m tfl, execStmt tp m tenv (.switch disc cs df) = some tfl ∧ RFlowK ty Γ r fl tfl := by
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


theorem sim_match_core {ty : Types} {tp : TProg} {p : Program} {ok : Name → Prop} {x : String}
    {n : Name} {as : List Ty} {d : TypeDecl} {arms : List Arm} {cs : List (String × List TStmt)}
    (hd : ty.get? n = some d) (harms : armsOk d x arms = true)
    (hcoh : armsCoherent ty d arms = true) (hcs : ArmsSim ty Γ r tp p ok x d arms cs)
    (hΓ : ∀ c bs b, Arm.mk c bs b ∈ arms → ∀ q ∈ bs, Γ q.2 = .any)
    {D : Nat} {env : Eval.Env} {tenv : Env} {s s' : EvalState} {fl : Eval.Flow}
    (hk : CallsOK ty tp p ok D) (hr : REnvK ty Γ env tenv)
    (h : runM (execStmtD D env (.match_ (.var x) (.named n as) arms none)) p s = .ok (fl, s')) :
    ∃ m tfl, execStmt tp m tenv (.switch (discOf d x) cs (.bad n.toString (.id x))) = some tfl ∧
      RFlowK ty Γ r fl tfl := by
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
  obtain ⟨tv, htv, hrepB⟩ := hr.lookup hlk
  have hrep : Rep ty v tv := by
    rcases hrepB with ⟨rfl, rfl, -⟩ | h
    · exact Rep.undef
    · exact h.rep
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
        hrf bs hnx (hΓ _ _ _ hmem) htv hr hb
      exact ⟨n1, tenv', by simpa [lowerBinds] using hex, hr'⟩


/-! ## Bindings at a type: `coerce`, parameters, assignments -/

theorem widthOk_cases {b : Nat} (h : widthOk b = true) : b = 8 ∨ b = 16 ∨ b = 32 ∨ b = 64 := by
  simp only [widthOk, Bool.or_eq_true, beq_iff_eq] at h
  omega

theorem sops_ofInt_id {b : Nat} (hb : widthOk b = true) {i : Int}
    (h1 : -(2 ^ (b - 1)) ≤ i) (h2 : i < 2 ^ (b - 1)) : (sops b).map (·.ofInt i) = some i := by
  rcases widthOk_cases hb with rfl | rfl | rfl | rfl <;>
    simp only [sops, mkSOps, Option.map_some] <;> congr 1
  · rw [Int8.toInt_ofInt]; exact Int.bmod_eq_of_le (by simpa using h1) (by simpa using h2)
  · rw [Int16.toInt_ofInt]; exact Int.bmod_eq_of_le (by simpa using h1) (by simpa using h2)
  · rw [Int32.toInt_ofInt]; exact Int.bmod_eq_of_le (by simpa using h1) (by simpa using h2)
  · rw [Int64.toInt_ofInt]; exact Int.bmod_eq_of_le (by simpa using h1) (by simpa using h2)

/-- The IR's `coerce` at a binding of type `t` keeps a value of kind `k` represented by
the same host value: a number in the range of the width is not wrapped. -/
theorem RepK.coerce {ty : Types} {t : Ty} {k : Kind} (ht : tyKindOk t k = true) {v : Val}
    {tv : TVal} (h : RepK ty k v tv) : RepK ty k (Eval.coerce t v) tv := by
  obtain ⟨hv, hk, hkv⟩ := h
  · cases t with
    | uint b =>
      simp only [tyKindOk, Bool.and_eq_true, beq_iff_eq] at ht
      obtain ⟨-, rfl⟩ := ht
      obtain ⟨i, rfl, h0, h1⟩ := hk
      refine ⟨?_, ⟨i, rfl, h0, h1⟩, trivial⟩
      cases v with
      | nat n =>
        have hi := hv.inv_nat
        cases hi
        have hn : n < 2 ^ b := by exact_mod_cast h1
        simp only [Eval.coerce, Nat.mod_eq_of_lt hn]
        exact Rep.uint b n
      | _ => simpa [Eval.coerce] using hv
    | sint b =>
      simp only [tyKindOk, Bool.and_eq_true, beq_iff_eq] at ht
      obtain ⟨hw, rfl⟩ := ht
      obtain ⟨i, rfl, h0, h1⟩ := hk
      refine ⟨?_, ⟨i, rfl, h0, h1⟩, trivial⟩
      cases v with
      | nat n =>
        have hi := hv.inv_nat
        cases hi
        simp only [Eval.coerce, Int.ofNat_eq_natCast, sops_ofInt_id hw h0 h1, Option.getD_some]
        exact Rep.sint b _
      | int j =>
        cases hv
        simp only [Eval.coerce, sops_ofInt_id hw h0 h1, Option.getD_some]
        exact Rep.sint b _
      | _ => simpa [Eval.coerce] using hv
    | list a =>
      simp only [tyKindOk, beq_iff_eq] at ht
      subst ht
      obtain ⟨l, rfl⟩ := hkv
      exact ⟨by simpa [Eval.coerce] using hv, hk, ⟨l, by simp [Eval.coerce]⟩⟩
    | array a =>
      simp only [tyKindOk, beq_iff_eq] at ht
      subst ht
      obtain ⟨xs, rfl⟩ := hk
      refine ⟨?_, ⟨xs, rfl⟩, trivial⟩
      cases v with
      | list ys =>
        obtain ⟨ts, hts⟩ := hv.inv_list
        exact absurd hts.symm (chainOf_ne_arr _ _)
      | _ => simpa [Eval.coerce] using hv
    | float => simp [tyKindOk] at ht
    | fn _ _ => simp [tyKindOk] at ht
    | strBuf => simp [tyKindOk] at ht
    | option a =>
      -- the IR's `coerce` leaves an option as it is
      have hc : Eval.coerce (.option a) v = v := by cases v <;> rfl
      rw [hc]; exact ⟨hv, hk, hkv⟩
    | _ =>
      refine ⟨Rep.coerce (by simp [Ty.safe]) hv, hk, ?_⟩
      simp only [tyKindOk, Bool.or_eq_true, beq_iff_eq] at ht
      rcases ht with rfl | rfl <;> trivial

theorem renv_params {ty : Types} {Γ : String → Kind} (pk : String → Ty → Kind) :
    ∀ (ps : List (String × Ty)) (args : List Val) (targs : List TVal),
      (∀ pt ∈ ps, Γ pt.1 = pk pt.1 pt.2 ∧ tyKindOk pt.2 (pk pt.1 pt.2) = true) →
      RepKL ty (ps.map fun pt => pk pt.1 pt.2) args targs →
      REnvK ty Γ ((ps.zip args).map fun x => (x.1.1, Eval.coerce x.1.2 x.2))
        ((ps.map (·.1)).zip targs)
  | [], args, targs, _, hr => by cases hr; exact REnvK.nil
  | (n, t) :: ps, args, targs, hs, hr => by
    cases hr with
    | cons hv hrest =>
      obtain ⟨h1, h2⟩ := hs (n, t) (by simp)
      have hv' := RepK.coerce h2 hv
      exact REnvK.cons (by rw [h1]; exact Or.inr hv')
        (renv_params pk ps _ _ (fun pt hpt => hs pt (List.mem_cons_of_mem _ hpt)) hrest)

theorem renv_any {ty : Types} {Γ : String → Kind} {env : Eval.Env} {tenv : Env}
    (h : REnvK ty Γ env tenv) (n : String) : env.any (·.1 == n) = tenv.any (·.1 == n) := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [List.any_cons, ih]

theorem renv_go {ty : Types} {Γ : String → Kind} {n : String} {v : Val} {tv : TVal}
    (hv : RepB ty (Γ n) v tv) :
    ∀ {env : Eval.Env} {tenv : Env}, REnvK ty Γ env tenv →
      REnvK ty Γ (assignVar.go n v env) (setVar.go n tv tenv) := by
  intro env tenv h
  induction h with
  | nil => exact REnvK.nil
  | @cons k w tw e te hw hrest ih =>
    simp only [assignVar.go, setVar.go]
    by_cases hk : (k == n) = true
    · simp only [hk, ite_true]
      have : k = n := by simpa using hk
      subst this; exact REnvK.cons hv hrest
    · simp only [hk, Bool.false_eq_true, ite_false]; exact REnvK.cons hw ih

theorem assign_step {ty : Types} {Γ : String → Kind} {p : Program} {s s' : EvalState}
    {env env1 : Eval.Env} {tenv : Env} {n : String} {v : Val} {tv : TVal}
    (hr : REnvK ty Γ env tenv) (hv : RepB ty (Γ n) v tv)
    (h : runM (assignVar env n v) p s = .ok (env1, s')) :
    ∃ tenv1, setVar tenv n tv = some tenv1 ∧ REnvK ty Γ env1 tenv1 := by
  simp only [assignVar] at h
  by_cases hc : (!env.any (·.1 == n)) = true
  · simp only [hc, ↓reduceIte] at h
    obtain ⟨u, s1, h1, -⟩ := runM_bind_inv _ _ _ _ _ _ h
    exact (runM_failWith_ne h1).elim
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := runM_pure_ok h
    have hany : env.any (·.1 == n) = true := by simpa using hc
    rw [renv_any hr] at hany
    refine ⟨setVar.go n tv tenv, ?_, renv_go hv hr⟩
    simp [setVar, hany]

theorem assign_fold {ty : Types} {Γ : String → Kind} {p : Program} :
    ∀ (vs : List (String × Val)) (tvs : List TVal) {env env' : Eval.Env} {tenv : Env}
      {s s' : EvalState}, RepKL ty (vs.map fun q => Γ q.1) (vs.map (·.2)) tvs → REnvK ty Γ env tenv →
      runM (vs.foldlM (fun env (q : String × Val) => assignVar env q.1 q.2) env) p s = .ok (env', s') →
      ∃ tenv', ((vs.map (·.1)).zip tvs).foldlM (fun env (q : String × TVal) => setVar env q.1 q.2) tenv =
        some tenv' ∧ REnvK ty Γ env' tenv'
  | [], tvs, env, env', tenv, s, s', hv, hr, h => by
    simp only [List.foldlM_nil] at h
    obtain ⟨rfl, rfl⟩ := runM_pure_ok h
    simp only [List.map_nil] at hv
    cases hv
    exact ⟨tenv, by simp, hr⟩
  | (n, v) :: vs, tvs, env, env', tenv, s, s', hv, hr, h => by
    simp only [List.foldlM_cons] at h
    obtain ⟨env1, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
    simp only [List.map_cons] at hv
    cases hv with
    | cons hv1 hvs =>
      obtain ⟨tenv1, hset, hr1⟩ := assign_step hr (Or.inr hv1) h1
      obtain ⟨tenv', hrest, hr'⟩ := assign_fold vs _ hvs hr1 h2
      refine ⟨tenv', ?_, hr'⟩
      simp only [List.map_cons, List.zip_cons_cons, List.foldlM_cons, hset]
      exact hrest

end Correctness.Target.TS.K
