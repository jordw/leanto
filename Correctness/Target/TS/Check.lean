import Correctness.Target.TS.UInt
import Correctness.Target.TS.SInt
import Correctness.Target.TS.OptMatch
import Correctness.Target.TS.Hof
import Leanto.Backend.TSCheck

/-!
# Link 3, TypeScript: the tree checker is sound (proofs-0.8)

`Leanto/Backend/TSCheck.lean`'s `chkFn` compares a TypeScript tree with the IR
declaration it stands for. This file proves, once, what an accepted tree buys: for a
program whose checked functions (`Checked`) call only checked functions, if the IR
evaluator (`Leanto/IR/Eval.lean`) returns `v` from a call, the tree evaluator
(`Sem.lean`) returns, at some depth, a host value representing `v` (`Rep`) on the
representing arguments (`ts_call_rep`).

The proof is by the IR's structure for expressions and statements (`chkE_sim`,
`chkS_sim`), and by induction on the call depth for calls (`check_calls`). Nothing in it
mentions the translator (`TSLower.lean`): a tree the translator builds wrong is refused
by the checker, and the function is then printed without a tree and not covered.

What the claim rests on besides the proof: the tree evaluator's host model (`Sem.lean`,
`Host.lean`: each clause marked `-- model:`), the runtime functions' models
(`Correctness/Runtime/TS*.lean`), and the printer printing the tree (the round trip of
`tests/target-ts`; the printed text is in any case the old printer's, which the generated
code is).
-/

namespace Correctness.Target.TS.K

open Leanto.IR Leanto.IR.Eval Correctness.Eval
open Leanto.Backend.TS.Ast Leanto.Backend.TS.Lower Leanto.Backend.TS.Check
open Correctness.Target.TS
open Lean (Name)

/-! ## The checker's tables are the proof's -/

theorem binPrim_eq (op : Prim) : binPrim op = binOf op := by cases op <;> rfl

theorem rtPrim_eq (op : Prim) : rtPrim op = rtOf op := by cases op <;> rfl

theorem opqPrims_opq {op : Prim} (h : opqPrims.any (· == op) = true) : OpqOp op := h

theorem opqArity_eq (op : Prim) : opqArity op = opArity op := by cases op <;> rfl

theorem armsCoherentC_eq : armsCoherentC = armsCoherent := rfl

/-! ## Simulation of one expression by one tree -/

section sims
variable (ty : Types) (Γ : String → Kind) (tp : TProg) (p : Program) (ok : Name → Prop)

/-- The tree `t` simulates the IR expression `e`. -/
def ESim (e : Expr) (t : TExpr) : Prop :=
  ∀ (d : Nat) (env : Eval.Env) (tenv : Env) (s s' : EvalState) (v : Val),
    CallsOK ty tp p ok d → REnvK ty Γ env tenv → runM (evalExprD d env e) p s = .ok (v, s') →
    ∃ n tv, evalE tp n tenv t = some tv ∧ Rep ty v tv

/-- The same, with a host value of kind `k`. -/
def ESimK (k : Kind) (e : Expr) (t : TExpr) : Prop :=
  ∀ (d : Nat) (env : Eval.Env) (tenv : Env) (s s' : EvalState) (v : Val),
    CallsOK ty tp p ok d → REnvK ty Γ env tenv → runM (evalExprD d env e) p s = .ok (v, s') →
    ∃ n tv, evalE tp n tenv t = some tv ∧ RepK ty k v tv

/-- The trees `ts` simulate the IR expressions `es`, of the kinds `ks`. -/
def EsSimK (ks : List Kind) (es : List Expr) (ts : List TExpr) : Prop :=
  ∀ (d : Nat) (env : Eval.Env) (tenv : Env) (s s' : EvalState) (vs : List Val),
    CallsOK ty tp p ok d → REnvK ty Γ env tenv → runM (es.mapM (evalExprD d env)) p s = .ok (vs, s') →
    ∃ n tvs, evalEs tp n tenv ts = some tvs ∧ RepKL ty ks vs tvs

/-- The trees `ts` simulate the IR expressions `es`, evaluated in order. -/
def EsSim (es : List Expr) (ts : List TExpr) : Prop :=
  ∀ (d : Nat) (env : Eval.Env) (tenv : Env) (s s' : EvalState) (vs : List Val),
    CallsOK ty tp p ok d → REnvK ty Γ env tenv → runM (es.mapM (evalExprD d env)) p s = .ok (vs, s') →
    ∃ n tvs, evalEs tp n tenv ts = some tvs ∧ RepL ty vs tvs

/-- The properties `ps` simulate the fields `fs` of a construct. -/
def FsSim (fs : List (String × Expr)) (ps : List (String × TExpr)) : Prop :=
  ∀ (d : Nat) (env : Eval.Env) (tenv : Env) (s s' : EvalState) (vs : List (String × Val)),
    CallsOK ty tp p ok d → REnvK ty Γ env tenv →
    runM (fs.mapM fun q => do pure (q.1, ← evalExprD d env q.2) : EvalM (List (String × Val))) p s
      = .ok (vs, s') →
    ∃ n tfs, evalProps tp n tenv ps = some tfs ∧ RepF ty vs tfs
end sims

variable {ty : Types} {Γ : String → Kind} {r : Kind} {tp : TProg} {p : Program} {ok : Name → Prop}

/-- A callee's kinds, as the checker reads them (`CCx.sig`), are its declaration's. -/
def SigOk (p : Program) (cx : CCx) : Prop :=
  ∀ f dec, cx.ok f = true → p.fns[f]? = some dec → cx.sig f = some (sigOf dec)

/-- The tree forms whose value is never `null` or `undefined`. -/
def solidT : TExpr → Bool
  -- (`listAt` gives an element, `listDrop` of a value that is not a chain gives it back)
  | .rt f _ => f != "listAt" && f != "listDrop"
  | .bin .. | .un .. | .bigintOf _ | .arr _ | .kv1 .. | .obj .. | .str _ | .big _
  | .bool _ | .asConst (.arr _) => true
  | _ => false

theorem binOp_solid {o : BinOp} {a b t : TVal} (h : binOp o a b = some t) : KOk .solid t := by
  unfold binOp at h
  split at h <;> first
    | (cases h; exact ⟨by simp, by simp⟩)
    | (obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h; exact ⟨by simp, by simp⟩)
    | (split at h <;> first | (cases h; exact ⟨by simp, by simp⟩) | cases h)
    | cases h

theorem unOp_solid {o : UnOp} {a t : TVal} (h : unOp o a = some t) : KOk .solid t := by
  unfold unOp at h
  split at h <;> first | (cases h; exact ⟨by simp, by simp⟩) | cases h

theorem listDoneT_solid {a b t : TVal} (h : listDoneT a b = some t) : KOk .solid t := by
  unfold listDoneT at h
  split at h
  · cases h; exact ⟨by simp, by simp⟩
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨c, -, h⟩ := h
    split at h
    · cases h; exact ⟨by simp, by simp⟩
    · cases h
  · cases h

theorem rtCall_solid {f : String} (hf : (f != "listAt" && f != "listDrop") = true) {a : List TVal} {t : TVal}
    (h : rtCall f a = some t) : KOk .solid t := by
  unfold rtCall at h
  split at h <;> first
    | (cases h; exact ⟨by simp [chainOf], by simp [chainOf]⟩)
    | exact listDoneT_solid h
    | cases h
    | (simp at hf; done)

theorem evalE_solid {t : TExpr} (ht : solidT t = true) {n : Nat} {env : Env} {tv : TVal}
    (h : evalE tp n env t = some tv) : KOk .solid tv := by
  cases n with
  | zero => simp [evalE] at h
  | succ n =>
  cases t with
  | bin o a b =>
    cases o <;> simp only [evalE, Option.bind_eq_bind, Option.bind_eq_some_iff] at h <;>
      first
      | (obtain ⟨x, -, y, -, h⟩ := h; exact binOp_solid h)
      | (obtain ⟨x, -, h⟩ := h
         split at h
         · cases h; exact ⟨by simp, by simp⟩
         · obtain ⟨y, -, h⟩ := Option.bind_eq_some_iff.mp h
           split at h
           · cases h; exact ⟨by simp, by simp⟩
           · cases h
         · cases h)
  | un o a =>
    simp only [evalE, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, -, h⟩ := h; exact unOp_solid h
  | rt f a =>
    simp only [evalE, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, -, h⟩ := h; exact rtCall_solid ht h
  | bigintOf a =>
    simp only [evalE, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, -, h⟩ := h
    split at h
    · cases h; exact ⟨by simp, by simp⟩
    · cases h
  | arr a =>
    simp only [evalE, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, -, h⟩ := h; cases h; exact ⟨by simp, by simp⟩
  | kv1 k a =>
    simp only [evalE, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, -, h⟩ := h; cases h; exact ⟨by simp, by simp⟩
  | obj tag a =>
    simp only [evalE, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, -, h⟩ := h; cases h; exact ⟨by simp, by simp⟩
  | str _ | big _ | bool _ => simp only [evalE] at h; cases h; exact ⟨by simp, by simp⟩
  | asConst a =>
    cases a with
    | arr a =>
      cases n with
      | zero => simp [evalE] at h
      | succ n =>
      simp only [evalE, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨x, -, h⟩ := h; cases h; exact ⟨by simp, by simp⟩
    | _ => simp [solidT] at ht
  | _ => simp [solidT] at ht

theorem ESimK.rep {k : Kind} {e : Expr} {t : TExpr} (h : ESimK ty Γ tp p ok k e t) :
    ESim ty Γ tp p ok e t := by
  intro d env tenv s s' v hk hr hrun
  obtain ⟨n, tv, he, hv⟩ := h d env tenv s s' v hk hr hrun
  exact ⟨n, tv, he, hv.rep⟩

theorem ESimK.of_any {k : Kind} (hk0 : (k == .any) = true) {e : Expr} {t : TExpr}
    (h : ESim ty Γ tp p ok e t) : ESimK ty Γ tp p ok k e t := by
  have : k = .any := by simpa using hk0
  subst this
  intro d env tenv s s' v hk hr hrun
  obtain ⟨n, tv, he, hv⟩ := h d env tenv s s' v hk hr hrun
  exact ⟨n, tv, he, RepK.any hv⟩

theorem ESimK.of_solid {k : Kind} (hsk : Kind.solid.le k = true) {e : Expr} {t : TExpr}
    (hs : solidT t = true) (h : ESim ty Γ tp p ok e t) : ESimK ty Γ tp p ok k e t := by
  intro d env tenv s s' v hk hr hrun
  obtain ⟨n, tv, he, hv⟩ := h d env tenv s s' v hk hr hrun
  exact ⟨n, tv, he, RepK.of hv (KOk.mono hsk (evalE_solid hs he)) (KV.of_solid hsk)⟩

/-- A tree whose value is never `null` (`solidT`), at a kind above `solid` or at `k'` when its
value is of kind `k'`. -/
theorem ESimK.of_solid_or {k k' : Kind} (hsk : (Kind.solid.le k || k == k') = true) {e : Expr}
    {t : TExpr} (hk' : ∀ tenv n tv, evalE tp n tenv t = some tv → KOk k' tv)
    (hkv : ∀ v, KV k' v) (hs : solidT t = true)
    (h : ESim ty Γ tp p ok e t) : ESimK ty Γ tp p ok k e t := by
  rcases Bool.or_eq_true _ _ ▸ hsk with hsk | hsk
  · exact ESimK.of_solid hsk hs h
  · simp only [beq_iff_eq] at hsk; subst hsk
    intro d env tenv s s' v hk hr hrun
    obtain ⟨n, tv, he, hv⟩ := h d env tenv s s' v hk hr hrun
    exact ⟨n, tv, he, RepK.of hv (hk' tenv n tv he) (hkv v)⟩

theorem seqValT_solid (b : Bool) (xs : List TVal) : KOk .solid (seqValT b xs) := by
  cases b <;> cases xs <;> exact ⟨by simp [seqValT, chainOf], by simp [seqValT, chainOf]⟩

theorem chainOf_solid (xs : List TVal) : KOk .solid (chainOf xs) := by
  cases xs <;> exact ⟨by simp [chainOf], by simp [chainOf]⟩

/-- An `opq` node of a sequence kind (`opqSeqArgs`): operands of the kinds the table names
give a host value of the node's kind (a chain, or a JavaScript array). -/
theorem seqT_arr (xs : List TVal) : seqT (.arr xs) = some (xs, true) := rfl

theorem hostOf_array_set_arr {x i v t : TVal} (h : hostOf .array_set [x, i, v] = some t) :
    ∃ xs, t = .arr xs := by
  cases i
  case big n =>
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h; exact ⟨_, rfl⟩
  all_goals cases h

/-- `list_range`, `list_replicate`, `string_to_list`, `string_split_on` give a chain. -/
theorem hostOf_chain_ops {op : Prim}
    (hop : op = .list_range ∨ op = .list_replicate ∨ op = .string_to_list ∨ op = .string_split_on)
    {xs : List TVal} {t : TVal} (h : hostOf op xs = some t) : ∃ ys, t = chainOf ys := by
  rcases hop with rfl | rfl | rfl | rfl <;> unfold hostOf at h <;> split at h <;>
    first | (cases h; done) | (cases h; exact ⟨_, rfl⟩) | contradiction | (simp_all; done)

theorem hostOf_seqKind {op : Prim} {k : Kind} {ks : List Kind} (hks : opqSeqArgs op k = some ks)
    {vs : List Val} {tvs : List TVal} (hr : RepKL ty ks vs tvs) {t : TVal}
    (h : hostOf op tvs = some t) : KOk k t := by
  have mapArr : ∀ {o : Option (List TVal × Bool)} {f : List TVal × Bool → List TVal},
      Option.map (fun q => TVal.arr (f q)) o = some t → KOk .jarr t := by
    intro o f h
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h; exact ⟨_, rfl⟩
  unfold opqSeqArgs at hks
  split at hks <;> (try (cases hks; done))
  all_goals
    cases hks
    rcases hr with _ | ⟨⟨-, k1, -⟩, hr⟩
    rcases hr with _ | ⟨⟨-, k2, -⟩, hr⟩ <;> (try rcases hr with _ | ⟨⟨-, k3, -⟩, hr⟩) <;> (try cases hr)
  all_goals
    simp only [KOk] at *
    (repeat' (first | (obtain ⟨_, rfl⟩ := k1) | (obtain ⟨_, rfl⟩ := k2) | (obtain ⟨_, rfl⟩ := k3)))
  -- `list_cons`
  · simp [hostOf, seqT_chainOf, seqValT] at h; subst h; exact ⟨_, rfl⟩
  · simp [hostOf, seqT_arr, seqValT] at h; subst h; exact ⟨_, rfl⟩
  -- `list_reverse`
  · simp [hostOf, seqT_chainOf, seqValT] at h; subst h; exact ⟨_, rfl⟩
  · simp [hostOf, seqT_arr, seqValT] at h; subst h; exact ⟨_, rfl⟩
  -- `list_append`
  · simp only [hostOf, seqT_chainOf, Option.bind_some] at h
    obtain ⟨⟨_, _⟩, -, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_, rfl⟩
  · simp [hostOf, seqT_arr, seqValT] at h; subst h; exact ⟨_, rfl⟩
  -- `array_push`, `array_set`
  · exact mapArr (by simpa only [hostOf] using h)
  · exact hostOf_array_set_arr h
  -- `list_range`, `list_replicate`, `string_to_list`, `string_split_on`
  · exact hostOf_chain_ops (by simp) h
  · exact hostOf_chain_ops (by simp) h
  · exact hostOf_chain_ops (by simp) h
  · exact hostOf_chain_ops (by simp) h
  -- `array_to_list`
  · simp [hostOf, seqT_arr, seqValT] at h; subst h; exact ⟨_, rfl⟩
  · simp [hostOf, seqT_chainOf, seqValT] at h; subst h; exact ⟨_, rfl⟩

/-- The IR value of a primitive of `opqSeqArgs`: a list or an array (`seqVal`). -/
theorem prim_seq_shape {ap : Val → List Val → EvalM Val} {op : Prim} {k : Kind} {ks : List Kind}
    (hks : opqSeqArgs op k = some ks) {vs : List Val} (hlen : vs.length = opArity op)
    {p : Program} {s s' : EvalState} {v : Val} (h : runM (evalPrim ap op vs) p s = .ok (v, s')) :
    ∃ arr l, v = seqVal arr l := by
  have h3 := evalPrim_ok _ _ _ _ _ _ _ h
  unfold opqSeqArgs at hks
  split at hks <;> (try (cases hks; done))
  all_goals
    rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, vs⟩⟩⟩⟩ <;> simp [opArity] at hlen
  all_goals (unfold evalPrimArms at h3; dsimp only at h3)
  -- `list_cons`, `list_reverse`, `list_append`: a sequence of an operand's kind
  · obtain ⟨⟨xs, arr⟩, s1, -, h4⟩ := runM_bind_inv _ _ _ _ _ _ h3
    exact ⟨arr, _, (Prod.mk.inj (Except.ok.inj (show (Except.ok (seqVal arr (a :: xs), s1) : Res Val) = .ok (v, s') from h4))).1.symm⟩
  · obtain ⟨⟨xs, arr⟩, s1, -, h4⟩ := runM_bind_inv _ _ _ _ _ _ h3
    exact ⟨arr, _, (Prod.mk.inj (Except.ok.inj (show (Except.ok (seqVal arr (a :: xs), s1) : Res Val) = .ok (v, s') from h4))).1.symm⟩
  · obtain ⟨⟨xs, arr⟩, s1, -, h4⟩ := runM_bind_inv _ _ _ _ _ _ h3
    exact ⟨arr, _, (Prod.mk.inj (Except.ok.inj (show (Except.ok (seqVal arr xs.reverse, s1) : Res Val) = .ok (v, s') from h4))).1.symm⟩
  · obtain ⟨⟨xs, arr⟩, s1, -, h4⟩ := runM_bind_inv _ _ _ _ _ _ h3
    exact ⟨arr, _, (Prod.mk.inj (Except.ok.inj (show (Except.ok (seqVal arr xs.reverse, s1) : Res Val) = .ok (v, s') from h4))).1.symm⟩
  · obtain ⟨⟨xs, a1⟩, s1, -, h4⟩ := runM_bind_inv _ _ _ _ _ _ h3
    obtain ⟨⟨ys, a2⟩, s2, -, h5⟩ := runM_bind_inv _ _ _ _ _ _ h4
    exact ⟨_, _, (Prod.mk.inj (Except.ok.inj (show (Except.ok (_, s2) : Res Val) = .ok (v, s') from h5))).1.symm⟩
  · obtain ⟨⟨xs, a1⟩, s1, -, h4⟩ := runM_bind_inv _ _ _ _ _ _ h3
    obtain ⟨⟨ys, a2⟩, s2, -, h5⟩ := runM_bind_inv _ _ _ _ _ _ h4
    exact ⟨_, _, (Prod.mk.inj (Except.ok.inj (show (Except.ok (_, s2) : Res Val) = .ok (v, s') from h5))).1.symm⟩
  -- `array_push`, `array_set`: an array
  · obtain ⟨xs, s1, -, h4⟩ := runM_bind_inv _ _ _ _ _ _ h3
    have h5 : (Except.ok (Val.array (xs.push b), s1) : Res Val) = .ok (v, s') := h4
    exact ⟨true, (xs.push b).toList, by
      rw [← (Prod.mk.inj (Except.ok.inj h5)).1]; simp only [seqVal, ite_true, Array.toArray_toList]⟩
  · obtain ⟨xs, s1, -, h4⟩ := runM_bind_inv _ _ _ _ _ _ h3
    obtain ⟨k, s2, -, h5⟩ := runM_bind_inv _ _ _ _ _ _ h4
    obtain ⟨hv, -⟩ := Prod.mk.inj (Except.ok.inj (show (Except.ok (_, s2) : Res Val) = .ok (v, s') from h5))
    exact ⟨true, (if k < xs.size then xs.set! k c else xs).toList, by
      rw [← hv]; simp only [seqVal, ite_true, Array.toArray_toList]⟩
  -- `list_range`, `list_replicate`, `string_to_list`, `string_split_on`: a list
  all_goals
    first
      | (obtain ⟨_, s1, -, h4⟩ := runM_bind_inv _ _ _ _ _ _ h3
         first
           | (obtain ⟨_, s2, -, h5⟩ := runM_bind_inv _ _ _ _ _ _ h4
              obtain ⟨hv, -⟩ := Prod.mk.inj (Except.ok.inj (show (Except.ok (_, s2) : Res Val) = .ok (v, s') from h5))
              exact ⟨false, _, by rw [← hv]; rfl⟩)
           | (obtain ⟨hv, -⟩ := Prod.mk.inj (Except.ok.inj (show (Except.ok (_, s1) : Res Val) = .ok (v, s') from h4))
              exact ⟨false, _, by rw [← hv]; rfl⟩))
      | skip
  -- `array_to_list`
  all_goals
    cases a with
    | array xs => obtain ⟨rfl, -⟩ := runM_pure_ok h3; exact ⟨false, _, rfl⟩
    | list xs => obtain ⟨rfl, -⟩ := runM_pure_ok h3; exact ⟨true, xs, rfl⟩
    | _ => exact (runM_failWith_ne h3).elim

/-- The IR value of an `opq` node of a sequence kind is of that kind: a list where the host
value is a chain (`Rep` is exact, so a list or an array value whose host value is a chain
is a list). -/
theorem prim_seqKind {ap : Val → List Val → EvalM Val} {op : Prim} {k : Kind} {ks : List Kind}
    (hks : opqSeqArgs op k = some ks) {vs : List Val} {tvs : List TVal} (hr : RepKL ty ks vs tvs)
    (hlen : vs.length = opArity op) {p : Program} {s s' : EvalState} {v : Val} {tv : TVal}
    (h : runM (evalPrim ap op vs) p s = .ok (v, s')) (hh : hostOf op tvs = some tv)
    (hrt : Rep ty v tv) : KV k v := by
  obtain ⟨arr, l, rfl⟩ := prim_seq_shape hks hlen h
  have hk := hostOf_seqKind hks hr hh
  cases k with
  | lst =>
    obtain ⟨ts, rfl⟩ := hk
    cases arr with
    | false => exact ⟨l, rfl⟩
    | true =>
      obtain ⟨ts', hts⟩ := (show Rep ty (.array l.toArray) (chainOf ts) by simpa [seqVal] using hrt).inv_array
      exact absurd hts (chainOf_ne_arr _ _)
  | opt => exact absurd hks (by unfold opqSeqArgs; split <;> simp_all)
  | _ => trivial

/-- `rt.some(x)` and `rt.none()` give a tagged option. -/
theorem hostOf_optKind {op : Prim} (hop : op = .option_some ∨ op = .option_none)
    {tvs : List TVal} {t : TVal} (h : hostOf op tvs = some t) : KOk .opt t := by
  rcases hop with rfl | rfl <;> unfold hostOf at h <;> split at h <;>
    first | (cases h; done) | (cases h; exact Or.inr ⟨_, rfl⟩) | (cases h; exact Or.inl rfl) |
      contradiction | (simp_all; done)

/-- The IR value of `option_some` and `option_none`: an option. -/
theorem prim_optKind {ap : Val → List Val → EvalM Val} {op : Prim}
    (hop : op = .option_some ∨ op = .option_none) {vs : List Val} (hlen : vs.length = opArity op)
    {p : Program} {s s' : EvalState} {v : Val} (h : runM (evalPrim ap op vs) p s = .ok (v, s')) :
    KV .opt v := by
  have h3 := evalPrim_ok _ _ _ _ _ _ _ h
  rcases hop with rfl | rfl
  · rcases vs with _ | ⟨a, _ | ⟨b, vs⟩⟩ <;> simp [opArity] at hlen
    unfold evalPrimArms at h3; dsimp only at h3
    obtain ⟨rfl, -⟩ := runM_pure_ok h3
    exact ⟨_, rfl⟩
  · rcases vs with _ | ⟨a, vs⟩ <;> simp [opArity] at hlen
    unfold evalPrimArms at h3; dsimp only at h3
    obtain ⟨rfl, -⟩ := runM_pure_ok h3
    exact ⟨_, rfl⟩

theorem hostOf_solid {op : Prim} (hs : opqSolid op = true) {xs : List TVal} {t : TVal}
    (h : hostOf op xs = some t) : KOk .solid t := by
  unfold hostOf at h
  split at h <;> first
    | (simp [opqSolid] at hs; done)
    | (cases h; exact chainOf_solid _)
    | (cases h; exact ⟨by simp, by simp⟩)
    | (obtain ⟨⟨_, _⟩, -, rfl⟩ := Option.map_eq_some_iff.mp h
       first | exact seqValT_solid _ _ | exact ⟨by simp, by simp⟩)
    | (obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h; exact ⟨by simp, by simp⟩)
    | (obtain ⟨⟨_, _⟩, -, h'⟩ := Option.bind_eq_some_iff.mp h
       first
         | (obtain ⟨⟨_, _⟩, -, rfl⟩ := Option.map_eq_some_iff.mp h'; exact seqValT_solid _ _)
         | (obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h'; exact ⟨by simp, by simp⟩))
    | (split at h <;> first | (cases h; exact ⟨by simp, by simp⟩) | cases h)
    | cases h

/-- An `opq` node: of any kind, or never `null` when its host model never gives `null`. -/
theorem ESimK.of_opq {k : Kind} {op op' : Prim} {xs : List TExpr} {form : TExpr} {e : Expr}
    (hk0 : ((k == .any) || (Kind.solid.le k && opqSolid op)) = true)
    (h : ESim ty Γ tp p ok e (.opq op' xs form)) (hop : op' = op) :
    ESimK ty Γ tp p ok k e (.opq op' xs form) := by
  subst hop
  rcases Bool.or_eq_true _ _ ▸ hk0 with hk0 | hk0
  · exact ESimK.of_any hk0 h
  · rw [Bool.and_eq_true] at hk0
    intro d env tenv s s' v hk hr hrun
    obtain ⟨n, tv, he, hv⟩ := h d env tenv s s' v hk hr hrun
    refine ⟨n, tv, he, RepK.of hv (KOk.mono hk0.1 ?_) (KV.of_solid hk0.1)⟩
    cases n with
    | zero => simp [evalE] at he
    | succ n =>
      simp only [evalE, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
      obtain ⟨x, -, he⟩ := he
      exact hostOf_solid hk0.2 he

theorem RepKL.inv2 {k1 k2 : Kind} {vs : List Val} {a b : TVal} (h : RepKL ty [k1, k2] vs [a, b]) :
    ∃ va vb, vs = [va, vb] ∧ RepK ty k1 va a ∧ RepK ty k2 vb b := by
  cases h with
  | cons ha hr => cases hr with
    | cons hb hr => cases hr; exact ⟨_, _, rfl, ha, hb⟩

theorem evalE_gcall2 {f : String} {w m : Nat} {env : Env} {x : TExpr} {a : TVal}
    (hx : evalE tp m env x = some a) :
    evalE tp (m + 4) env (.gcall f [.num w, x]) = gcallOf f [.num w, a] := by
  have hx2 : evalE tp (m + 1) env x = some a := evalE_mono (by omega) hx
  have hn : evalE tp (m + 2) env (.num w) = some (.num w) := rfl
  have hes : evalEs tp (m + 3) env [.num w, x] = some [.num w, a] := by
    simp only [evalEs, hn, hx2]; rfl
  simp only [evalE]
  rw [hes]; rfl

theorem chkEsK_len {cx : CCx} : ∀ {ks : List Kind} {ts : List TExpr} {es : List Expr},
    chkEsK cx ks ts es = true → ts.length = ks.length
  | [], [], [], _ => rfl
  | _ :: _, _ :: _, _ :: _, h => by
    simp only [chkEsK, Bool.and_eq_true] at h
    simp [chkEsK_len h.2]
  | [], [], _ :: _, h | [], _ :: _, _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by
    simp [chkEsK] at h

theorem chkEsK_len2 {cx : CCx} {k1 k2 : Kind} {xs : List TExpr} {as : List Expr}
    (h : chkEsK cx [k1, k2] xs as = true) : ∃ x y, xs = [x, y] := by
  have := chkEsK_len h
  match xs, this with
  | [x, y], _ => exact ⟨x, y, rfl⟩

theorem RepK.uint_of_le {k : Kind} {w : Nat} (hle : (Kind.ubig w).le k = true) {r : Nat}
    (hr : r < 2 ^ w) : RepK ty k (.uint w r) (.big r) := RepK.mono hle (RepK.uint hr)

theorem RepKL.inv1 {k : Kind} {vs : List Val} {a : TVal} (h : RepKL ty [k] vs [a]) :
    ∃ v, vs = [v] ∧ RepK ty k v a := by
  cases h with
  | cons hv hr => cases hr; exact ⟨_, rfl, hv⟩

theorem arms_option_some {ap : Val → List Val → EvalM Val} {a v : Val} {s s' : EvalState}
    (h : runM (evalPrimArms ap .option_some [a]) p s = .ok (v, s')) :
    v = .opt (some a) ∧ s' = s := by
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨rfl, rfl⟩ := runM_pure_ok h
  exact ⟨rfl, rfl⟩

theorem evalE_strip {n : Nat} {env : Env} {tv : TVal} :
    ∀ (t : TExpr), evalE tp n env (strip t) = some tv → ∃ m, evalE tp m env t = some tv
  | .paren t, h => by
    obtain ⟨m, hm⟩ := evalE_strip t (by simpa [strip] using h)
    exact ⟨m + 1, by simpa [evalE] using hm⟩
  | .cast t _, h => by
    obtain ⟨m, hm⟩ := evalE_strip t (by simpa [strip] using h)
    exact ⟨m + 1, by simpa [evalE] using hm⟩
  | .id .., h | .big .., h | .num .., h | .str .., h | .bool .., h | .undef, h | .null, h
  | .bin .., h | .un .., h | .call .., h | .rt .., h | .member .., h | .prop .., h
  | .method .., h | .index .., h | .arr .., h | .asConst .., h | .obj .., h | .kv1 .., h
  | .inn .., h | .tagOf .., h | .bigintOf .., h | .opq .., h | .gcall .., h | .spread .., h
  | .nonnull .., h | .lam .., h | .lamB .., h | .app .., h | .hof .., h | .cond .., h
  | .keyFn .., h =>
    ⟨n, by simpa [strip] using h⟩

theorem ESimK.of_strip {k : Kind} {e : Expr} {t : TExpr} (h : ESimK ty Γ tp p ok k e (strip t)) :
    ESimK ty Γ tp p ok k e t := by
  intro d env tenv s s' v hk hr hrun
  obtain ⟨n, tv, he, hrv⟩ := h _ _ _ _ _ _ hk hr hrun
  obtain ⟨m, hm⟩ := evalE_strip t he
  exact ⟨m, tv, hm, hrv⟩

/-- Ending in an IR fault, which no successful run does. -/
theorem depth0_expr {env : Eval.Env} {e : Expr} {s s' : EvalState} {v : Val}
    (h : runM (evalExprD 0 env e) p s = .ok (v, s')) : False :=
  runM_failWith_ne (by simpa [evalExprD, depthExhausted] using h)

theorem evalEs_inv1 {n : Nat} {env : Env} {x : TExpr} {tvs : List TVal}
    (h : evalEs tp n env [x] = some tvs) : ∃ m a, tvs = [a] ∧ evalE tp m env x = some a := by
  cases n with
  | zero => simp [evalEs] at h
  | succ n =>
    simp only [evalEs] at h
    cases hx : evalE tp n env x with
    | none => simp [hx] at h
    | some a =>
      cases n with
      | zero => simp [hx, evalEs] at h
      | succ k => simp [hx, evalEs] at h; exact ⟨k + 1, a, h.symm, hx⟩

theorem evalEs_inv2 {n : Nat} {env : Env} {x y : TExpr} {tvs : List TVal}
    (h : evalEs tp n env [x, y] = some tvs) :
    ∃ m a b, tvs = [a, b] ∧ evalE tp m env x = some a ∧ evalE tp m env y = some b := by
  cases n with
  | zero => simp [evalEs] at h
  | succ n =>
    simp only [evalEs] at h
    cases hx : evalE tp n env x with
    | none => simp [hx] at h
    | some a =>
      cases hr : evalEs tp n env [y] with
      | none => simp [hx, hr] at h
      | some r =>
        simp [hx, hr] at h
        obtain ⟨m, b, rfl, hy⟩ := evalEs_inv1 hr
        refine ⟨max n m, a, b, h.symm, evalE_mono (Nat.le_max_left _ _) hx,
          evalE_mono (Nat.le_max_right _ _) hy⟩

theorem _root_.Correctness.Target.TS.RepL.inv1 {vs : List Val} {a : TVal} (h : RepL ty vs [a]) : ∃ v, vs = [v] ∧ Rep ty v a := by
  cases h with
  | cons hv hr => cases hr; exact ⟨_, rfl, hv⟩

theorem _root_.Correctness.Target.TS.RepL.inv2 {vs : List Val} {a b : TVal} (h : RepL ty vs [a, b]) :
    ∃ v w, vs = [v, w] ∧ Rep ty v a ∧ Rep ty w b := by
  cases h with
  | cons hv hr => cases hr with
    | cons hw hr => cases hr; exact ⟨_, _, rfl, hv, hw⟩

/-- An eager primitive: its operands, then the primitive's arm. -/
theorem ir_prim_inv {d : Nat} {env : Eval.Env} {op : Prim} {as : List Expr} {s s' : EvalState} {v : Val}
    (h1 : op ≠ .bool_and) (h2 : op ≠ .bool_or)
    (h : runM (evalExprD (d + 1) env (.prim op as)) p s = .ok (v, s')) :
    ∃ vs s1, runM (as.mapM (evalExprD d env)) p s = .ok (vs, s1) ∧
      runM (evalPrimArms (applyValD d) op vs) p s1 = .ok (v, s') := by
  rw [evalExprD_prim_gen h1 h2] at h
  obtain ⟨vs, s1, hm, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  exact ⟨vs, s1, hm, evalPrim_ok _ _ _ _ _ _ _ h2⟩

/-! ### `===` and `!==` on enum values -/

/-- The IR's `enum_eq`: two constructors, compared by name. -/
theorem arms_enum_eq {ap : Val → List Val → EvalM Val} {s1 s2 : EvalState} {a b v : Val}
    (h : runM (evalPrimArms ap .enum_eq [a, b]) p s1 = .ok (v, s2)) :
    ∃ n c fs n' c' fs', a = .rec_ n c fs ∧ b = .rec_ n' c' fs' ∧ v = .bool (c == c') := by
  unfold evalPrimArms at h; dsimp only at h
  split at h
  · obtain ⟨rfl, -⟩ := runM_pure_ok h
    exact ⟨_, _, _, _, _, _, rfl, rfl, rfl⟩
  · exact (runM_failWith_ne h).elim

/-- A string representing a constructor is the string of an enum's constructor. -/
theorem _root_.Correctness.Target.TS.Rep.enum_str_inv {n : Name} {c : String}
    {fs : List (String × Val)} {s : String} (h : Rep ty (.rec_ n c fs) (.str s)) :
    (c, s, true) ∈ ctorLabels ty := by
  cases h with
  | enum hd hc _ => simpa [isEnumB] using mem_ctorLabels hd (by simpa [ctorNames] using hc)

/-- With the program's enums coherent, two enum constructors have the same name exactly when
they have the same string. -/
theorem enumCoherent_beq (hcoh : enumCoherentC ty = true) {c s c' s' : String}
    (h1 : (c, s, true) ∈ ctorLabels ty) (h2 : (c', s', true) ∈ ctorLabels ty) :
    (c == c') = (s == s') := by
  have hl : ctorLabelsC ty = ctorLabels ty := rfl
  unfold enumCoherentC at hcoh
  rw [hl] at hcoh
  have h3 := List.all_eq_true.mp hcoh _ h1
  simp only [Bool.not_true, Bool.false_or] at h3
  have h4 := List.all_eq_true.mp h3 _ h2
  simpa using h4

/-- `a === b` on two values of kind `estr` evaluates the IR's `enum_eq` of the expressions
they stand for: both are strings, and the strings are equal exactly when the constructors are. -/
theorem enum_eq_core (hcoh : enumCoherentC ty = true) {a b : Expr} {x y : TExpr}
    (hxy : EsSimK ty Γ tp p ok [.estr, .estr] [a, b] [x, y])
    {d : Nat} {env : Eval.Env} {tenv : Env} {s s' : EvalState} {w : Val}
    (hk : CallsOK ty tp p ok d) (hr : REnvK ty Γ env tenv)
    (hrun : runM (evalExprD d env (.prim .enum_eq [a, b])) p s = .ok (w, s')) :
    ∃ m sa sb, evalE tp m tenv x = some (.str sa) ∧ evalE tp m tenv y = some (.str sb) ∧
      w = .bool (sa == sb) := by
  cases d with
  | zero => exact (depth0_expr hrun).elim
  | succ d =>
  obtain ⟨vs, s1, hm, h3⟩ := ir_prim_inv (by decide) (by decide) hrun
  obtain ⟨n, tvs, hes, hrv⟩ := hxy _ _ _ _ _ _ (hk.mono (Nat.le_succ _)) hr hm
  obtain ⟨m, ta, tb, rfl, hxa, hyb⟩ := evalEs_inv2 hes
  obtain ⟨va, vb, rfl, ⟨hra, ⟨sa, rfl⟩, -⟩, ⟨hrb, ⟨sb, rfl⟩, -⟩⟩ := hrv.inv2
  obtain ⟨n1, c1, fs1, n2, c2, fs2, rfl, rfl, rfl⟩ := arms_enum_eq h3
  exact ⟨m, sa, sb, hxa, hyb, by rw [enumCoherent_beq hcoh hra.enum_str_inv hrb.enum_str_inv]⟩

/-- `a === b` is `enum_eq a b`. -/
theorem ESimK.enum_eq {k : Kind} (hsk : Kind.solid.le k = true) (hcoh : enumCoherentC ty = true)
    {a b : Expr} {x y : TExpr} (hxy : EsSimK ty Γ tp p ok [.estr, .estr] [a, b] [x, y]) :
    ESimK ty Γ tp p ok k (.prim .enum_eq [a, b]) (.bin .eqq x y) := by
  intro d env tenv s s' v hk hr hrun
  obtain ⟨m, sa, sb, hxa, hyb, rfl⟩ := enum_eq_core hcoh hxy hk hr hrun
  exact ⟨m + 1, _, evalE_bin_ok ⟨by decide, by decide⟩ hxa hyb (by simp [binOp, strictEq]),
    RepK.of (Rep.bool _) (KOk.mono hsk ⟨by simp, by simp⟩) (KV.of_solid hsk)⟩

/-- `a !== b` is `!(enum_eq a b)`. -/
theorem ESimK.enum_neq {k : Kind} (hsk : Kind.solid.le k = true) (hcoh : enumCoherentC ty = true)
    {a b : Expr} {x y : TExpr} (hxy : EsSimK ty Γ tp p ok [.estr, .estr] [a, b] [x, y]) :
    ESimK ty Γ tp p ok k (.prim .bool_not [.prim .enum_eq [a, b]]) (.bin .neq x y) := by
  intro d env tenv s s' v hk hr hrun
  cases d with
  | zero => exact (depth0_expr hrun).elim
  | succ d =>
  obtain ⟨vs, s1, hm, h3⟩ := ir_prim_inv (by decide) (by decide) hrun
  simp only [List.mapM_cons, List.mapM_nil] at hm
  obtain ⟨w, s2, hw, h4⟩ := runM_bind_inv _ _ _ _ _ _ hm
  obtain ⟨rest, s3, hrest, h5⟩ := runM_bind_inv _ _ _ _ _ _ h4
  obtain ⟨rfl, rfl⟩ := runM_pure_ok hrest
  obtain ⟨rfl, rfl⟩ := runM_pure_ok h5
  obtain ⟨xb, rfl, rfl, -⟩ := arms_bool_not h3
  obtain ⟨m, sa, sb, hxa, hyb, hwb⟩ :=
    enum_eq_core hcoh hxy (hk.mono (Nat.le_succ _)) hr hw
  cases hwb
  exact ⟨m + 1, _, evalE_bin_ok ⟨by decide, by decide⟩ hxa hyb (by simp [binOp, strictEq]),
    RepK.of (Rep.bool _) (KOk.mono hsk ⟨by simp, by simp⟩) (KV.of_solid hsk)⟩

/-! ### `xs[Number(i)]!`: `array_get` -/

/-- The IR's `array_get`: a sequence (`arrayOf`) read at a `Nat` index inside it. -/
theorem arms_array_get {ap : Val → List Val → EvalM Val} {s1 s2 : EvalState} {a i v : Val}
    (h : runM (evalPrimArms ap .array_get [a, i]) p s1 = .ok (v, s2)) :
    ∃ xs n, runM (arrayOf a) p s1 = .ok (xs, s1) ∧ i = .nat n ∧ xs[n]? = some v := by
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨xs, s3, hx, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  obtain ⟨n, s4, hn, h3⟩ := runM_bind_inv _ _ _ _ _ _ h2
  obtain ⟨-, rfl⟩ := arrayOf_ok hx
  obtain ⟨rfl, rfl⟩ := natOf_ok hn
  split at h3
  · rename_i w hw
    obtain ⟨rfl, -⟩ := runM_pure_ok h3
    exact ⟨xs, n, hx, rfl, hw⟩
  · exact (runM_failWith_ne h3).elim

theorem _root_.Correctness.Target.TS.RepL.getElem? {ty : Types} :
    ∀ {vs : List Val} {ts : List TVal}, RepL ty vs ts → ∀ {n : Nat} {w : Val}, vs[n]? = some w →
      ∃ tw, ts[n]? = some tw ∧ Rep ty w tw
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons hv _, 0, _, h => by simp at h; subst h; exact ⟨_, rfl, hv⟩
  | _, _, .cons _ hr, n + 1, _, h => by simpa using hr.getElem? (by simpa using h)

/-- `xs[Number(i)]!` is `array_get xs i`, with `xs` a JavaScript array: the IR reads an
`Array` (a list would be a chain of cons cells, not an array) inside its size, and the host the
same element. -/
theorem ESimK.array_get {a i : Expr} {xs ti : TExpr}
    (hxs : EsSimK ty Γ tp p ok [.jarr, .any] [a, i] [xs, ti]) :
    ESimK ty Γ tp p ok .any (.prim .array_get [a, i]) (.nonnull (.index xs (.gcall "Number" [ti]))) := by
  intro d env tenv s s' v hk hr hrun
  cases d with
  | zero => exact (depth0_expr hrun).elim
  | succ d =>
  obtain ⟨vs, s1, hm, h3⟩ := ir_prim_inv (by decide) (by decide) hrun
  obtain ⟨n, tvs, hes, hrv⟩ := hxs _ _ _ _ _ _ (hk.mono (Nat.le_succ _)) hr hm
  obtain ⟨m, ta, tb, rfl, hxa, hyb⟩ := evalEs_inv2 hes
  obtain ⟨va, vb, rfl, ⟨hra, ⟨txs, rfl⟩, -⟩, ⟨hrb, -, -⟩⟩ := hrv.inv2
  obtain ⟨arr, j, harr, rfl, hj⟩ := arms_array_get h3
  rw [hrb.inv_nat] at hyb
  obtain ⟨hk', -⟩ := arrayOf_ok harr
  rcases hk' with rfl | ⟨l, rfl, rfl⟩
  · cases hra with
    | array hl =>
      obtain ⟨tw, htw, hw⟩ := hl.getElem? (by simpa using hj)
      refine ⟨m + 2, tw, ?_, RepK.any hw⟩
      simp [evalE, hxa, hyb, numIndexOf, htw]
  · obtain ⟨ts, hts⟩ := hra.inv_list
    exact absurd hts.symm (chainOf_ne_arr _ _)

/-! ### The list cursors: `rt.listDone`, `rt.listAt`, `rt.listDrop`, and `0n` -/

theorem chkEsK_two {cx : CCx} {k1 k2 : Kind} {ts : List TExpr} {es : List Expr}
    (h : chkEsK cx [k1, k2] ts es = true) : ∃ t1 t2 e1 e2, ts = [t1, t2] ∧ es = [e1, e2] := by
  rcases ts with _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, ts⟩⟩⟩ <;>
    rcases es with _ | ⟨e1, _ | ⟨e2, _ | ⟨e3, es⟩⟩⟩ <;> simp [chkEsK] at h <;>
    exact ⟨_, _, _, _, rfl, rfl⟩

/-- The IR's cursor primitives on a list and a `Nat`. -/
theorem arms_cursor2 {ap : Val → List Val → EvalM Val} {s1 s2 : EvalState} {op : Prim} {l : List Val}
    {i v : Val} (hop : op = .list_done ∨ op = .list_at ∨ op = .list_drop)
    (h : runM (evalPrimArms ap op [.list l, i]) p s1 = .ok (v, s2)) :
    ∃ n, i = .nat n ∧
      (op = .list_done → v = .bool (decide (l.length ≤ n))) ∧
      (op = .list_at → l[n]? = some v) ∧
      (op = .list_drop → v = .list (l.drop n)) := by
  rcases hop with rfl | rfl | rfl <;> unfold evalPrimArms at h <;> dsimp only at h
  · obtain ⟨l', s3, hl, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
    obtain ⟨n, s4, hn, h3⟩ := runM_bind_inv _ _ _ _ _ _ h2
    simp only [listOf] at hl
    obtain ⟨rfl, rfl⟩ := runM_pure_ok hl
    obtain ⟨rfl, rfl⟩ := natOf_ok hn
    obtain ⟨rfl, -⟩ := runM_pure_ok h3
    exact ⟨n, rfl, fun _ => rfl, by simp, by simp⟩
  · obtain ⟨l', s3, hl, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
    obtain ⟨n, s4, hn, h3⟩ := runM_bind_inv _ _ _ _ _ _ h2
    simp only [listOf] at hl
    obtain ⟨rfl, rfl⟩ := runM_pure_ok hl
    obtain ⟨rfl, rfl⟩ := natOf_ok hn
    split at h3
    · rename_i w hw
      obtain ⟨rfl, -⟩ := runM_pure_ok h3
      exact ⟨n, rfl, by simp, fun _ => hw, by simp⟩
    · exact (runM_failWith_ne h3).elim
  · obtain ⟨l', s3, hl, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
    obtain ⟨n, s4, hn, h3⟩ := runM_bind_inv _ _ _ _ _ _ h2
    simp only [listOf] at hl
    obtain ⟨rfl, rfl⟩ := runM_pure_ok hl
    obtain ⟨rfl, rfl⟩ := natOf_ok hn
    obtain ⟨rfl, -⟩ := runM_pure_ok h3
    exact ⟨n, rfl, by simp, by simp, fun _ => rfl⟩

theorem _root_.Correctness.Target.TS.RepL.drop {ty : Types} :
    ∀ {vs : List Val} {ts : List TVal}, RepL ty vs ts → ∀ n, RepL ty (vs.drop n) (ts.drop n)
  | _, _, .nil, _ => by simpa using RepL.nil
  | _, _, .cons _ _, 0 => by simpa using RepL.cons ‹_› ‹_›
  | _, _, .cons _ hr, n + 1 => by simpa using hr.drop n

/-- `rt.listDone(xs, i)`, `rt.listAt(xs, i)`, `rt.listDrop(xs, i)` are `list_done`, `list_at`,
`list_drop` of a list (a chain: kind `lst`) at a `Nat` cursor (Cursor.lean). -/
theorem ESimK.cursor {k : Kind} {op : Prim} {f : String} {a i : Expr} {x y : TExpr}
    (hop : (op = .list_done ∧ f = "listDone" ∧ Kind.solid.le k = true) ∨
      (op = .list_at ∧ f = "listAt" ∧ k = .any) ∨
      (op = .list_drop ∧ f = "listDrop" ∧ Kind.lst.le k = true))
    (hxs : EsSimK ty Γ tp p ok [.lst, .any] [a, i] [x, y]) :
    ESimK ty Γ tp p ok k (.prim op [a, i]) (.rt f [x, y]) := by
  have hop' : op = .list_done ∨ op = .list_at ∨ op = .list_drop := by
    rcases hop with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  intro d env tenv s s' v hk hr hrun
  cases d with
  | zero => exact (depth0_expr hrun).elim
  | succ d =>
  obtain ⟨vs, s1, hm, h3⟩ := ir_prim_inv (by rcases hop' with rfl | rfl | rfl <;> decide)
    (by rcases hop' with rfl | rfl | rfl <;> decide) hrun
  obtain ⟨n, tvs, hes, hrv⟩ := hxs _ _ _ _ _ _ (hk.mono (Nat.le_succ _)) hr hm
  obtain ⟨m, ta, tb, rfl, -, -⟩ := evalEs_inv2 hes
  obtain ⟨va, vb, rfl, ⟨hra, -, ⟨l, rfl⟩⟩, ⟨hrb, -, -⟩⟩ := hrv.inv2
  obtain ⟨j, rfl, hdone, hat, hdrop⟩ := arms_cursor2 hop' h3
  rw [hrb.inv_nat] at hes
  cases hra with
  | list hl =>
  rename_i ts
  rcases hop with ⟨rfl, rfl, hsk⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, hsk⟩
  · obtain rfl := hdone rfl
    refine ⟨n + 1, .bool (decide (ts.length ≤ j)), by simp [evalE, hes, rtCall, listDoneT_chain], ?_⟩
    rw [← hl.length_eq]
    exact RepK.of (Rep.bool _) (KOk.mono hsk ⟨by simp, by simp⟩) (KV.of_solid hsk)
  · obtain ⟨tw, htw, hw⟩ := hl.getElem? (hat rfl)
    exact ⟨n + 1, tw, by simp [evalE, hes, rtCall, listAtT_chain htw], RepK.any hw⟩
  · obtain rfl := hdrop rfl
    exact ⟨n + 1, _, by simp [evalE, hes, rtCall, listDropT_chain],
      RepK.mono hsk (RepK.of (Rep.list (hl.drop j)) ⟨_, rfl⟩ ⟨_, rfl⟩)⟩

/-- `0n` is `index_zero`. -/
theorem ESimK.index_zero {k : Kind} (hk0 : bigFits k 0 = true) :
    ESimK ty Γ tp p ok k (.prim .index_zero []) (.big 0) := by
  intro d env tenv s s' v hk hr hrun
  cases d with
  | zero => exact (depth0_expr hrun).elim
  | succ d =>
  obtain ⟨vs, s1, hm, h3⟩ := ir_prim_inv (by decide) (by decide) hrun
  simp only [List.mapM_nil] at hm
  obtain ⟨rfl, rfl⟩ := runM_pure_ok hm
  unfold evalPrimArms at h3; dsimp only at h3
  obtain ⟨rfl, -⟩ := runM_pure_ok h3
  refine ⟨1, _, rfl, RepK.of (Rep.nat 0) ?_ (by cases k <;> simp_all [KV, bigFits])⟩
  cases k with
  | any => trivial
  | solid => exact ⟨by simp, by simp⟩
  | ubig b => exact ⟨0, rfl, Int.le_refl _, by exact_mod_cast Nat.two_pow_pos b⟩
  | sbig b =>
    have : (0 : Int) < 2 ^ (b - 1) := by exact_mod_cast Nat.two_pow_pos (b - 1)
    exact ⟨0, rfl, by omega, this⟩
  | _ => simp [bigFits] at hk0

/-- `rt.listMap((x) => body, xs)` is `list_map` of a lambda whose body is `return b`: the
parameter is bound nowhere in the environment (`unbound`), the element is of kind `any` at its
type, and the body's value is of its type's kind (`Hof.lean`). -/
theorem ESimK.list_map {k : Kind} {x : String} {tx r t1 r' : Ty} {b xs : Expr} {body txs : TExpr}
    (hx : Γ x = .unbound) (htx : tyKindOk tx .any = true) (hr : tyKindOk r (tyKind r) = true)
    (hk : Kind.lst.le k = true)
    (hxs : ESimK ty Γ tp p ok .lst xs txs)
    (hb : ESimK ty (fun n => if (n == x) = true then .any else Γ n) tp p ok (tyKind r) b body) :
    ESimK ty Γ tp p ok k (.prim .list_map [.lambda [(x, tx)] r [.return_ b], xs])
      (.hof "listMap" [(x, t1)] [true] r' body [txs]) := by
  intro d env tenv s s' v hc hrenv hrun
  cases d with
  | zero => exact (depth0_expr hrun).elim
  | succ d =>
  obtain ⟨vs, s1, hm, h3⟩ := ir_prim_inv (by decide) (by decide) hrun
  obtain ⟨fv, s2, vs', hf, hvs', rfl⟩ := hof_mapM_cons hm
  obtain ⟨xv, s3, vs'', hxv, hnil, rfl⟩ := hof_mapM_cons hvs'
  obtain rfl := hof_mapM_nil hnil
  obtain ⟨rfl, rfl⟩ := hof_lam_run hf
  obtain ⟨n1, txv, htxs, hrx⟩ := hxs d env tenv _ _ xv (hc.mono (Nat.le_succ _)) hrenv hxv
  obtain ⟨hrep, ⟨tys, rfl⟩, ⟨ys, rfl⟩⟩ := hrx
  have hys := Rep.list_chain hrep
  unfold evalPrimArms at h3
  simp only [seqOf, pure_bind] at h3
  obtain ⟨ws, s4, hws, h5⟩ := runM_bind_inv _ _ _ _ _ _ h3
  obtain ⟨rfl, -⟩ := runM_pure_ok' h5
  obtain ⟨-, hxt⟩ := hrenv.lookup_unbound hx
  have hΓ : ∀ n, (fun n => if (n == x) = true then Kind.any else Γ n) n ≠ Γ n → Γ n = .unbound := by
    intro n hn
    by_cases hnx : n = x
    · subst hnx; exact hx
    · simp [hnx] at hn
  have step : ∀ y th s1 s2 w, Rep ty y th →
      runM (applyValD d (.fn [(x, tx)] r [.return_ b] env) [y]) p s1 = .ok (w, s2) →
      ∃ n tw, evalE tp n ((x, th) :: tenv) body = some tw ∧ Rep ty w tw := by
    intro y th s1 s2 w hy hap
    obtain ⟨d', s5, s6, w0, hd', hrun', rfl⟩ := apply_ret_inv hap
    simp only [List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil] at hrun'
    have hbind : RepB ty ((fun n => if (n == x) = true then Kind.any else Γ n) x) (coerce tx y) th :=
      Or.inr (by simpa using RepK.coerce htx (RepK.any hy))
    have hre := (hrenv.retarget hΓ).append (REnvK.cons hbind REnvK.nil)
    obtain ⟨n, tw, he, hw⟩ := hb d' _ _ _ _ _ (hc.mono (by omega)) hre hrun'
    refine ⟨n, tw, ?_, (RepK.coerce hr hw).rep⟩
    rw [evalE_congr (LkEq.snoc hxt th)]; exact he
  obtain ⟨N, tws, hN, hws'⟩ := map_elems (F := fun m th => evalE tp m ((x, th) :: tenv) body)
    (fun n m th tw hnm h => evalE_mono hnm h) step hys hws
  refine ⟨max n1 N + 1, chainOf tws, ?_, ?_⟩
  · rw [evalE.eq_def]
    simp only [paramName, ite_true, Option.bind_eq_bind]
    rw [evalE_mono (by omega) htxs]
    simp only [Option.bind_some, listMapT_chain, mapCells_chain, hN (max n1 N) (Nat.le_max_right _ _),
      Option.map_some]
  · exact RepK.mono hk ⟨Rep.list hws', ⟨tws, rfl⟩, ⟨ws, rfl⟩⟩

/-- `rt.listFoldl((a, x) => body, init, xs)` is `list_foldl` of a lambda whose body is
`return b`: two distinct parameters bound nowhere in the environment, the accumulator of its
type's kind, the element of kind `any`. -/
theorem ESimK.list_foldl {k : Kind} {a x : String} {ta tx r t1 t2 r' : Ty} {b init xs : Expr}
    {body tinit txs : TExpr}
    (ha : Γ a = .unbound) (hx : Γ x = .unbound) (hax : a ≠ x)
    (htx : tyKindOk tx .any = true) (hta : tyKindOk ta (tyKind ta) = true)
    (hr : tyKindOk r (tyKind ta) = true) (hk : (tyKind ta).le k = true)
    (hi : ESimK ty Γ tp p ok (tyKind ta) init tinit)
    (hxs : ESimK ty Γ tp p ok .lst xs txs)
    (hb : ESimK ty (fun n => if (n == x) = true then .any else if (n == a) = true then tyKind ta else Γ n)
      tp p ok (tyKind ta) b body) :
    ESimK ty Γ tp p ok k (.prim .list_foldl [.lambda [(a, ta), (x, tx)] r [.return_ b], init, xs])
      (.hof "listFoldl" [(a, t1), (x, t2)] [true, true] r' body [tinit, txs]) := by
  intro d env tenv s s' v hc hrenv hrun
  cases d with
  | zero => exact (depth0_expr hrun).elim
  | succ d =>
  obtain ⟨vs, s1, hm, h3⟩ := ir_prim_inv (by decide) (by decide) hrun
  obtain ⟨fv, s2, vs', hf, hvs', rfl⟩ := hof_mapM_cons hm
  obtain ⟨iv, s3, vs'', hiv, hvs'', rfl⟩ := hof_mapM_cons hvs'
  obtain ⟨xv, s4, vs3, hxv, hnil, rfl⟩ := hof_mapM_cons hvs''
  obtain rfl := hof_mapM_nil hnil
  obtain ⟨rfl, rfl⟩ := hof_lam_run hf
  obtain ⟨n0, tiv, htiv, hri⟩ := hi d env tenv _ _ iv (hc.mono (Nat.le_succ _)) hrenv hiv
  obtain ⟨n1, txv, htxs, hrx⟩ := hxs d env tenv _ _ xv (hc.mono (Nat.le_succ _)) hrenv hxv
  obtain ⟨hrep, ⟨tys, rfl⟩, ⟨ys, rfl⟩⟩ := hrx
  have hys := Rep.list_chain hrep
  unfold evalPrimArms at h3
  simp only [seqOf, pure_bind] at h3
  obtain ⟨-, hat⟩ := hrenv.lookup_unbound ha
  obtain ⟨-, hxt⟩ := hrenv.lookup_unbound hx
  have hΓ : ∀ n, (fun n => if (n == x) = true then Kind.any else if (n == a) = true then tyKind ta else Γ n) n
      ≠ Γ n → Γ n = .unbound := by
    intro n hn
    by_cases hnx : n = x
    · subst hnx; exact hx
    · by_cases hna : n = a
      · subst hna; exact ha
      · simp [hnx, hna] at hn
  have step : ∀ acc tacc y th s1 s2 w, RepK ty (tyKind ta) acc tacc → Rep ty y th →
      runM (applyValD d (.fn [(a, ta), (x, tx)] r [.return_ b] env) [acc, y]) p s1 = .ok (w, s2) →
      ∃ n tw, evalE tp n ((x, th) :: (a, tacc) :: tenv) body = some tw ∧ RepK ty (tyKind ta) w tw := by
    intro acc tacc y th s1 s2 w hacc hy hap
    obtain ⟨d', s5, s6, w0, hd', hrun', rfl⟩ := apply_ret_inv hap
    simp only [List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil] at hrun'
    have hba : RepB ty ((fun n => if (n == x) = true then Kind.any else if (n == a) = true then tyKind ta
        else Γ n) a) (coerce ta acc) tacc :=
      Or.inr (by simpa [hax] using RepK.coerce hta hacc)
    have hbx : RepB ty ((fun n => if (n == x) = true then Kind.any else if (n == a) = true then tyKind ta
        else Γ n) x) (coerce tx y) th :=
      Or.inr (by simpa using RepK.coerce htx (RepK.any hy))
    have hre := (hrenv.retarget hΓ).append (REnvK.cons hba (REnvK.cons hbx REnvK.nil))
    obtain ⟨n, tw, he, hw⟩ := hb d' _ _ _ _ _ (hc.mono (by omega)) hre hrun'
    refine ⟨n, tw, ?_, RepK.coerce hr hw⟩
    rw [evalE_congr (LkEq.snoc2 hat hxt hax tacc th)]; exact he
  obtain ⟨N, tv, hN, hv⟩ := fold_elems (F := fun m tacc th => evalE tp m ((x, th) :: (a, tacc) :: tenv) body)
    (fun n m _ th tw hnm h => evalE_mono hnm h) step hys hri h3
  refine ⟨max (max n0 n1) N + 1, tv, ?_, RepK.mono hk hv⟩
  rw [evalE.eq_def]
  simp only [paramName, ite_true, Option.bind_eq_bind]
  rw [evalE_mono (by omega) htiv, evalE_mono (by omega) htxs]
  have hne : (a == x) = false := by simpa using hax
  simp only [Option.bind_some, hne, Bool.false_eq_true, ite_false, listFoldlT_chain, foldCells_chain]
  exact hN _ (by omega)

theorem Rep.opt_kok {o : Option Val} {t : TVal} (h : Rep ty (.opt o) t) : KOk .opt t := by
  generalize hv : Val.opt o = v at h
  cases h <;> first | exact Or.inl rfl | exact Or.inr ⟨_, rfl⟩ | cases hv

/-- One application of a one-parameter lambda whose body is `return b`, its parameter bound
nowhere in the environment: the arrow's body, run with the parameter bound first, gives a value
of the body's kind (the step of every loop below). -/
theorem hof_step {kb : Kind} {x : String} {tx r : Ty} {b : Expr} {body : TExpr} {d : Nat}
    {env : Eval.Env} {tenv : Env}
    (hx : Γ x = .unbound) (htx : tyKindOk tx .any = true) (hr : tyKindOk r kb = true)
    (hc : CallsOK ty tp p ok (d + 1)) (hrenv : REnvK ty Γ env tenv)
    (hb : ESimK ty (fun n => if (n == x) = true then .any else Γ n) tp p ok kb b body) :
    ∀ y th s1 s2 w, Rep ty y th →
      runM (applyValD d (.fn [(x, tx)] r [.return_ b] env) [y]) p s1 = .ok (w, s2) →
      ∃ n tw, evalE tp n ((x, th) :: tenv) body = some tw ∧ RepK ty kb w tw := by
  obtain ⟨-, hxt⟩ := hrenv.lookup_unbound hx
  have hΓ : ∀ n, (fun n => if (n == x) = true then Kind.any else Γ n) n ≠ Γ n → Γ n = .unbound := by
    intro n hn
    by_cases hnx : n = x
    · subst hnx; exact hx
    · simp [hnx] at hn
  intro y th s1 s2 w hy hap
  obtain ⟨d', s5, s6, w0, hd', hrun', rfl⟩ := apply_ret_inv hap
  simp only [List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil] at hrun'
  have hbind : RepB ty ((fun n => if (n == x) = true then Kind.any else Γ n) x) (coerce tx y) th :=
    Or.inr (by simpa using RepK.coerce htx (RepK.any hy))
  have hre := (hrenv.retarget hΓ).append (REnvK.cons hbind REnvK.nil)
  obtain ⟨n, tw, he, hw⟩ := hb d' _ _ _ _ _ (hc.mono (by omega)) hre hrun'
  refine ⟨n, tw, ?_, RepK.coerce hr hw⟩
  rw [evalE_congr (LkEq.snoc hxt th)]; exact he

/-- `rt.listFilter((x) => body, xs)` is `list_filter` of a lambda whose body is `return b`
(`listFilterT`: `elems`, `Array.prototype.filter`, `sameKind`). -/
theorem ESimK.list_filter {k : Kind} {x : String} {tx r t1 r' : Ty} {b xs : Expr} {body txs : TExpr}
    (hx : Γ x = .unbound) (htx : tyKindOk tx .any = true) (hr : tyKindOk r .any = true)
    (hk : Kind.lst.le k = true)
    (hxs : ESimK ty Γ tp p ok .lst xs txs)
    (hb : ESimK ty (fun n => if (n == x) = true then .any else Γ n) tp p ok .any b body) :
    ESimK ty Γ tp p ok k (.prim .list_filter [.lambda [(x, tx)] r [.return_ b], xs])
      (.hof "listFilter" [(x, t1)] [true] r' body [txs]) := by
  intro d env tenv s s' v hc hrenv hrun
  cases d with
  | zero => exact (depth0_expr hrun).elim
  | succ d =>
  obtain ⟨vs, s1, hm, h3⟩ := ir_prim_inv (by decide) (by decide) hrun
  obtain ⟨fv, s2, vs', hf, hvs', rfl⟩ := hof_mapM_cons hm
  obtain ⟨xv, s3, vs'', hxv, hnil, rfl⟩ := hof_mapM_cons hvs'
  obtain rfl := hof_mapM_nil hnil
  obtain ⟨rfl, rfl⟩ := hof_lam_run hf
  obtain ⟨n1, txv, htxs, hrx⟩ := hxs d env tenv _ _ xv (hc.mono (Nat.le_succ _)) hrenv hxv
  obtain ⟨hrep, ⟨tys, rfl⟩, ⟨ys, rfl⟩⟩ := hrx
  have hys := Rep.list_chain hrep
  unfold evalPrimArms at h3
  simp only [seqOf, pure_bind] at h3
  obtain ⟨bs, s4, hbs, h5⟩ := runM_bind_inv _ _ _ _ _ _ h3
  obtain ⟨rfl, -⟩ := runM_pure_ok' h5
  unfold decideAll at hbs
  have step := hof_step hx htx hr hc hrenv hb
  obtain ⟨N, tws, hN, hpw⟩ := post_elems (F := fun m th => evalE tp m ((x, th) :: tenv) body)
    (R := fun b tw => tw = TVal.bool b)
    (fun n m th tw hnm h => evalE_mono hnm h)
    (fun y th s1 s2 w hy hap => (step y th s1 s2 w hy hap).imp fun _ ⟨tw, he, hw⟩ => ⟨tw, he, hw.rep⟩)
    (fun w tw _ _ b hw hp => by rw [boolOf_inv hp] at hw; exact Rep.bool_inv hw) hys hbs
  obtain rfl := pw_bool hpw
  obtain ⟨tzs, hz, hrz⟩ := filterL_bools _ hys bs (hN (max n1 N) (Nat.le_max_right _ _))
  refine ⟨max n1 N + 1, chainOf tzs, ?_, ?_⟩
  · rw [evalE.eq_def]
    simp only [paramName, ite_true, Option.bind_eq_bind]
    rw [evalE_mono (by omega) htxs]
    simp only [Option.bind_some, listFilterT_chain, hz, Option.map_some]
  · exact RepK.mono hk ⟨Rep.list hrz, ⟨tzs, rfl⟩, ⟨_, rfl⟩⟩

/-- `rt.listFind((x) => body, xs)` is `list_find` of a lambda whose body is `return b`. -/
theorem ESimK.list_find {k : Kind} {x : String} {tx r t1 r' : Ty} {b xs : Expr} {body txs : TExpr}
    (hx : Γ x = .unbound) (htx : tyKindOk tx .any = true) (hr : tyKindOk r .any = true)
    (hk : Kind.opt.le k = true)
    (hxs : ESimK ty Γ tp p ok .lst xs txs)
    (hb : ESimK ty (fun n => if (n == x) = true then .any else Γ n) tp p ok .any b body) :
    ESimK ty Γ tp p ok k (.prim .list_find [.lambda [(x, tx)] r [.return_ b], xs])
      (.hof "listFind" [(x, t1)] [true] r' body [txs]) := by
  intro d env tenv s s' v hc hrenv hrun
  cases d with
  | zero => exact (depth0_expr hrun).elim
  | succ d =>
  obtain ⟨vs, s1, hm, h3⟩ := ir_prim_inv (by decide) (by decide) hrun
  obtain ⟨fv, s2, vs', hf, hvs', rfl⟩ := hof_mapM_cons hm
  obtain ⟨xv, s3, vs'', hxv, hnil, rfl⟩ := hof_mapM_cons hvs'
  obtain rfl := hof_mapM_nil hnil
  obtain ⟨rfl, rfl⟩ := hof_lam_run hf
  obtain ⟨n1, txv, htxs, hrx⟩ := hxs d env tenv _ _ xv (hc.mono (Nat.le_succ _)) hrenv hxv
  obtain ⟨hrep, ⟨tys, rfl⟩, ⟨ys, rfl⟩⟩ := hrx
  have hys := Rep.list_chain hrep
  unfold evalPrimArms at h3
  simp only [seqOf, pure_bind] at h3
  obtain ⟨bs, s4, hbs, h5⟩ := runM_bind_inv _ _ _ _ _ _ h3
  obtain ⟨rfl, -⟩ := runM_pure_ok' h5
  unfold decideAll at hbs
  have step := hof_step hx htx hr hc hrenv hb
  obtain ⟨N, tws, hN, hpw⟩ := post_elems (F := fun m th => evalE tp m ((x, th) :: tenv) body)
    (R := fun b tw => tw = TVal.bool b)
    (fun n m th tw hnm h => evalE_mono hnm h)
    (fun y th s1 s2 w hy hap => (step y th s1 s2 w hy hap).imp fun _ ⟨tw, he, hw⟩ => ⟨tw, he, hw.rep⟩)
    (fun w tw _ _ b hw hp => by rw [boolOf_inv hp] at hw; exact Rep.bool_inv hw) hys hbs
  obtain rfl := pw_bool hpw
  obtain ⟨tv, hz, hrz⟩ := findCells_bools _ hys bs (hN (max n1 N) (Nat.le_max_right _ _))
  refine ⟨max n1 N + 1, tv, ?_, ?_⟩
  · rw [evalE.eq_def]
    simp only [paramName, ite_true, Option.bind_eq_bind]
    rw [evalE_mono (by omega) htxs]
    simp only [Option.bind_some, listFindT_chain, hz]
  · exact RepK.mono hk ⟨hrz, Rep.opt_kok hrz, ⟨_, rfl⟩⟩

/-- `rt.listFilterMap((x) => body, xs)` is `list_filter_map` of a lambda whose body is
`return b`, of an `Option` type read at kind `opt`. -/
theorem ESimK.list_filter_map {k : Kind} {x : String} {tx r t1 r' : Ty} {b xs : Expr} {body txs : TExpr}
    (hx : Γ x = .unbound) (htx : tyKindOk tx .any = true) (hr : tyKindOk r .opt = true)
    (hk : Kind.lst.le k = true)
    (hxs : ESimK ty Γ tp p ok .lst xs txs)
    (hb : ESimK ty (fun n => if (n == x) = true then .any else Γ n) tp p ok .opt b body) :
    ESimK ty Γ tp p ok k (.prim .list_filter_map [.lambda [(x, tx)] r [.return_ b], xs])
      (.hof "listFilterMap" [(x, t1)] [true] r' body [txs]) := by
  intro d env tenv s s' v hc hrenv hrun
  cases d with
  | zero => exact (depth0_expr hrun).elim
  | succ d =>
  obtain ⟨vs, s1, hm, h3⟩ := ir_prim_inv (by decide) (by decide) hrun
  obtain ⟨fv, s2, vs', hf, hvs', rfl⟩ := hof_mapM_cons hm
  obtain ⟨xv, s3, vs'', hxv, hnil, rfl⟩ := hof_mapM_cons hvs'
  obtain rfl := hof_mapM_nil hnil
  obtain ⟨rfl, rfl⟩ := hof_lam_run hf
  obtain ⟨n1, txv, htxs, hrx⟩ := hxs d env tenv _ _ xv (hc.mono (Nat.le_succ _)) hrenv hxv
  obtain ⟨hrep, ⟨tys, rfl⟩, ⟨ys, rfl⟩⟩ := hrx
  have hys := Rep.list_chain hrep
  unfold evalPrimArms at h3
  simp only [seqOf, pure_bind] at h3
  obtain ⟨rs, s4, hrs, h5⟩ := runM_bind_inv _ _ _ _ _ _ h3
  obtain ⟨rfl, -⟩ := runM_pure_ok' h5
  have step := hof_step hx htx hr hc hrenv hb
  obtain ⟨N, tws, hN, hpw⟩ := post_elems (F := fun m th => evalE tp m ((x, th) :: tenv) body)
    (R := fun o tw => Rep ty (.opt o) tw)
    (fun n m th tw hnm h => evalE_mono hnm h)
    (fun y th s1 s2 w hy hap => (step y th s1 s2 w hy hap).imp fun _ ⟨tw, he, hw⟩ => ⟨tw, he, hw.rep⟩)
    (fun w tw _ _ o hw hp => by rw [optOf_inv hp] at hw; exact hw) hys hrs
  obtain ⟨tzs, hz, hrz⟩ := filterMapL_opts _ tys hpw (hN (max n1 N) (Nat.le_max_right _ _))
  refine ⟨max n1 N + 1, chainOf tzs, ?_, ?_⟩
  · rw [evalE.eq_def]
    simp only [paramName, ite_true, Option.bind_eq_bind]
    rw [evalE_mono (by omega) htxs]
    simp only [Option.bind_some, listFilterMapT_chain, hz, Option.map_some]
  · exact RepK.mono hk ⟨Rep.list hrz, ⟨tzs, rfl⟩, ⟨_, rfl⟩⟩

/-- `rt.optionMapT((x) => body, o)` is `option_map` of a lambda whose body is `return b`, the
option read at kind `opt` (a tagged object). -/
theorem ESimK.option_map {k : Kind} {x : String} {tx r t1 r' : Ty} {b o : Expr} {body to : TExpr}
    (hx : Γ x = .unbound) (htx : tyKindOk tx .any = true) (hr : tyKindOk r (tyKind r) = true)
    (hk : Kind.opt.le k = true)
    (ho : ESimK ty Γ tp p ok .opt o to)
    (hb : ESimK ty (fun n => if (n == x) = true then .any else Γ n) tp p ok (tyKind r) b body) :
    ESimK ty Γ tp p ok k (.prim .option_map [.lambda [(x, tx)] r [.return_ b], o])
      (.hof "optionMapT" [(x, t1)] [true] r' body [to]) := by
  intro d env tenv s s' v hc hrenv hrun
  cases d with
  | zero => exact (depth0_expr hrun).elim
  | succ d =>
  obtain ⟨vs, s1, hm, h3⟩ := ir_prim_inv (by decide) (by decide) hrun
  obtain ⟨fv, s2, vs', hf, hvs', rfl⟩ := hof_mapM_cons hm
  obtain ⟨ov, s3, vs'', hov, hnil, rfl⟩ := hof_mapM_cons hvs'
  obtain rfl := hof_mapM_nil hnil
  obtain ⟨rfl, rfl⟩ := hof_lam_run hf
  obtain ⟨n1, tov, htov, hro⟩ := ho d env tenv _ _ ov (hc.mono (Nat.le_succ _)) hrenv hov
  obtain ⟨hrep, -, ⟨oo, rfl⟩⟩ := hro
  unfold evalPrimArms at h3
  simp only [optOf, pure_bind] at h3
  have step := hof_step hx htx hr hc hrenv hb
  cases hrep with
  | optNone =>
    obtain ⟨rfl, -⟩ := runM_pure_ok' h3
    refine ⟨n1 + 1, .obj (some "none") [], ?_, RepK.mono hk ⟨Rep.optNone, Or.inl rfl, ⟨_, rfl⟩⟩⟩
    rw [evalE.eq_def]
    simp only [paramName, ite_true, Option.bind_eq_bind, htov, Option.bind_some, optionMapTT]
  | optSome ha =>
    rename_i a ta
    dsimp only at h3
    obtain ⟨w, s4, hw, h5⟩ := runM_bind_inv _ _ _ _ _ _ h3
    obtain ⟨rfl, -⟩ := runM_pure_ok' h5
    obtain ⟨n2, tw, he, hrw⟩ := step a ta _ _ w ha hw
    refine ⟨max n1 n2 + 1, .obj (some "some") [("val", tw)], ?_,
      RepK.mono hk ⟨Rep.optSome hrw.rep, Or.inr ⟨_, rfl⟩, ⟨_, rfl⟩⟩⟩
    rw [evalE.eq_def]
    simp only [paramName, ite_true, Option.bind_eq_bind]
    rw [evalE_mono (by omega) htov]
    simp only [Option.bind_some, optionMapTT, evalE_mono (Nat.le_max_right n1 n2) he]
    rfl

/-- `rt.listAll(xs, (x) => body)` and `rt.listAny(xs, (x) => body)`: `list_all` and
`list_any` of a lambda whose body is `return b` (the runtime stops at the first element that
decides; the IR applies the lambda to every element, so where the IR succeeds every application
the runtime makes succeeds). -/
theorem ESimK.list_all_any {k : Kind} {x : String} {tx r t1 r' : Ty} {b xs : Expr} {body txs : TExpr}
    {op : Prim} {f : String} (hop : (op = .list_all ∧ f = "listAll") ∨ (op = .list_any ∧ f = "listAny"))
    (hx : Γ x = .unbound) (htx : tyKindOk tx .any = true) (hr : tyKindOk r .any = true)
    (hk : Kind.any.le k = true)
    (hxs : ESimK ty Γ tp p ok .lst xs txs)
    (hb : ESimK ty (fun n => if (n == x) = true then .any else Γ n) tp p ok .any b body) :
    ESimK ty Γ tp p ok k (.prim op [xs, .lambda [(x, tx)] r [.return_ b]])
      (.hof f [(x, t1)] [true] r' body [txs]) := by
  intro d env tenv s s' v hc hrenv hrun
  cases d with
  | zero => exact (depth0_expr hrun).elim
  | succ d =>
  have hnb : op ≠ .bool_and ∧ op ≠ .bool_or := by rcases hop with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  obtain ⟨vs, s1, hm, h3⟩ := ir_prim_inv hnb.1 hnb.2 hrun
  obtain ⟨xv, s2, vs', hxv, hvs', rfl⟩ := hof_mapM_cons hm
  obtain ⟨fv, s3, vs'', hf, hnil, rfl⟩ := hof_mapM_cons hvs'
  obtain rfl := hof_mapM_nil hnil
  obtain ⟨rfl, rfl⟩ := hof_lam_run hf
  obtain ⟨n1, txv, htxs, hrx⟩ := hxs d env tenv _ _ xv (hc.mono (Nat.le_succ _)) hrenv hxv
  obtain ⟨hrep, ⟨tys, rfl⟩, ⟨ys, rfl⟩⟩ := hrx
  have hys := Rep.list_chain hrep
  have step := hof_step hx htx hr hc hrenv hb
  have post : ∀ {s s' : EvalState} {bs : List Bool},
      runM (decideAll (applyValD d) (.fn [(x, tx)] r [.return_ b] env) ys) p s = .ok (bs, s') →
      ∃ N, ∀ m, N ≤ m → tys.mapM (fun th => evalE tp m ((x, th) :: tenv) body) = some (bs.map .bool) := by
    intro s s' bs hbs
    unfold decideAll at hbs
    obtain ⟨N, tws, hN, hpw⟩ := post_elems (F := fun m th => evalE tp m ((x, th) :: tenv) body)
      (R := fun b tw => tw = TVal.bool b)
      (fun n m th tw hnm h => evalE_mono hnm h)
      (fun y th s1 s2 w hy hap => (step y th s1 s2 w hy hap).imp fun _ ⟨tw, he, hw⟩ => ⟨tw, he, hw.rep⟩)
      (fun w tw _ _ b hw hp => by rw [boolOf_inv hp] at hw; exact Rep.bool_inv hw) hys hbs
    obtain rfl := pw_bool hpw
    exact ⟨N, hN⟩
  rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · unfold evalPrimArms at h3
    simp only [seqOf, pure_bind] at h3
    obtain ⟨bs, s4, hbs, h5⟩ := runM_bind_inv _ _ _ _ _ _ h3
    obtain ⟨rfl, -⟩ := runM_pure_ok' h5
    obtain ⟨N, hN⟩ := post hbs
    refine ⟨max n1 N + 1, .bool (bs.all id), ?_, RepK.mono hk (RepK.any (Rep.bool _))⟩
    rw [evalE.eq_def]
    simp only [paramName, ite_true, Option.bind_eq_bind]
    rw [evalE_mono (by omega) htxs]
    simp only [Option.bind_some, listAllT_chain,
      allCells_bools _ tys bs (hN (max n1 N) (Nat.le_max_right _ _)), Option.map_some]
  · unfold evalPrimArms at h3
    simp only [seqOf, pure_bind] at h3
    obtain ⟨bs, s4, hbs, h5⟩ := runM_bind_inv _ _ _ _ _ _ h3
    obtain ⟨rfl, -⟩ := runM_pure_ok' h5
    obtain ⟨N, hN⟩ := post hbs
    refine ⟨max n1 N + 1, .bool (bs.any id), ?_, RepK.mono hk (RepK.any (Rep.bool _))⟩
    rw [evalE.eq_def]
    simp only [paramName, ite_true, Option.bind_eq_bind]
    rw [evalE_mono (by omega) htxs]
    simp only [Option.bind_some, listAnyT_chain,
      anyCells_bools _ tys bs (hN (max n1 N) (Nat.le_max_right _ _)), Option.map_some]

theorem chkEs_len {cx : CCx} : ∀ {ts : List TExpr} {es : List Expr}, chkEs cx ts es = true →
    ts.length = es.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [chkEs, Bool.and_eq_true] at h
    simp [chkEs_len h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [chkEs] at h

theorem len0_inv {cx : CCx} {x y : TExpr} {as : List Expr}
    (h : (match x, y with
         | .prop x' "length", .num 0 => chkEs cx [x'] as
         | _, _ => false) = true) :
    ∃ x', x = .prop x' "length" ∧ y = .num 0 ∧ chkEs cx [x'] as = true := by
  split at h
  · exact ⟨_, rfl, rfl, h⟩
  · cases h

theorem arms_list_is_empty {ap : Val → List Val → EvalM Val} {a v : Val} {s s' : EvalState}
    (h : runM (evalPrimArms ap .list_is_empty [a]) p s = .ok (v, s')) :
    ∃ l, (a = .list l ∨ a = .array l.toArray) ∧ v = .bool l.isEmpty ∧ s' = s := by
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, s1, hx, rfl, rfl⟩ := un_arm h
  cases a with
  | list xs =>
    simp only [seqOf] at hx
    obtain ⟨rfl, rfl⟩ := runM_pure_ok' hx
    exact ⟨xs, Or.inl rfl, rfl, rfl⟩
  | array xs =>
    simp only [seqOf] at hx
    obtain ⟨rfl, rfl⟩ := runM_pure_ok' hx
    exact ⟨xs.toList, Or.inr (by simp), rfl, rfl⟩
  | _ => simp only [seqOf] at hx; exact (runM_failWith_ne hx).elim

-- The expression simulation is one mutual declaration over every construct of the
-- checker; the fixed-width cases took it past the default budget.
set_option maxHeartbeats 400000
mutual
theorem chkE_sim {cx : CCx} (hT : cx.types = ty) (hG : SigOk p cx) :
    ∀ (k : Kind) (e : Expr) (t : TExpr), chkE cx k t e = true →
      ESimK ty cx.kind tp p (fun f => cx.ok f = true) k e t
  | k, .var y, t, h => by
    apply ESimK.of_strip
    simp only [chkE] at h
    split at h
    · rename_i x hx
      rw [hx]
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨hxy, hle⟩ := h
      subst hxy
      intro d env tenv s s' v hk hr hrun
      cases d with
      | zero => exact (depth0_expr hrun).elim
      | succ d =>
        simp only [evalExprD, lookupVar] at hrun
        cases hl : env.lookup x with
        | none => rw [hl] at hrun; exact (runM_failWith_ne hrun).elim
        | some w =>
          rw [hl] at hrun
          cases w <;> first
            | (exact (runM_failWith_ne hrun).elim)
            | (obtain ⟨t, ht, hw⟩ := hr.lookup hl
               have h' : (Except.ok (_, s) : Res Val) = .ok (v, s') := hrun
               have h5 := Except.ok.inj h'
               obtain ⟨rfl, rfl⟩ := Prod.mk.inj h5
               rcases hw with ⟨hu, -, -⟩ | hw
               · cases hu
               exact ⟨1, t, by simpa [evalE] using ht, RepK.mono hle hw⟩)
    · cases h
  | k, .lit l, t, h => by
    apply ESimK.of_strip
    simp only [chkE] at h
    intro d env tenv s s' v hk hr hrun
    cases d with
    | zero => exact (depth0_expr hrun).elim
    | succ d =>
      simp only [evalExprD] at hrun
      obtain ⟨rfl, rfl⟩ := runM_pure_ok hrun
      split at h
      · rename_i n m hx
        rw [hx]
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨rfl, hfit⟩ := h
        refine ⟨1, _, rfl, RepK.of (Rep.nat n) ?_ ?_⟩
        rotate_left
        · cases k <;> simp_all [KV, bigFits]
        cases k with
        | any => trivial
        | solid => exact ⟨by simp, by simp⟩
        | ubig b =>
          simp only [bigFits, Bool.and_eq_true, decide_eq_true_eq] at hfit
          exact ⟨_, rfl, hfit.1, hfit.2⟩
        | sbig b =>
          simp only [bigFits, Bool.and_eq_true, decide_eq_true_eq] at hfit
          exact ⟨_, rfl, hfit.1, hfit.2⟩
        | lst => simp [bigFits] at hfit
        | jarr => simp [bigFits] at hfit
        | opt => simp [bigFits] at hfit
        | unbound => simp [bigFits] at hfit
        | estr => simp [bigFits] at hfit
      · rename_i s1 s2 hx
        rw [hx]
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨rfl, hsk⟩ := h
        exact ⟨1, _, rfl, RepK.of (Rep.str _) (KOk.mono hsk ⟨by simp, by simp⟩) (KV.of_solid hsk)⟩
      · rename_i s1 c hx
        rw [hx]
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨rfl, hsk⟩ := h
        exact ⟨1, _, rfl, RepK.of (Rep.char c) (KOk.mono hsk ⟨by simp, by simp⟩) (KV.of_solid hsk)⟩
      · rename_i b b' hx
        rw [hx]
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨rfl, hsk⟩ := h
        exact ⟨1, _, rfl, RepK.of (Rep.bool b) (KOk.mono hsk ⟨by simp, by simp⟩) (KV.of_solid hsk)⟩
      · rename_i hx
        rw [hx]
        have : k = .any := by simpa using h
        subst this
        exact ⟨1, _, rfl, RepK.any Rep.unit⟩
      · cases h
  | k, .call f as, t, h => by
    apply ESimK.of_strip
    simp only [chkE] at h
    split at h
    · rename_i g ts hx
      rw [hx]
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, hf⟩, hts⟩ := h
      cases hsig : cx.sig f with
      | none => rw [hsig] at hts; cases hts
      | some kr =>
      obtain ⟨ks, rk⟩ := kr
      rw [hsig] at hts
      simp only [Bool.and_eq_true] at hts
      obtain ⟨hrk, hts⟩ := hts
      have hargs : EsSimK ty _ tp p _ _ _ _ := chkEsK_sim hT hG ks as ts hts
      intro d env tenv s s' v hk hr hrun
      cases d with
      | zero => exact (depth0_expr hrun).elim
      | succ d =>
        simp only [evalExprD] at hrun
        obtain ⟨vs, s1, hm, h2⟩ := runM_bind_inv _ _ _ _ _ _ hrun
        obtain ⟨p', s2, hrd, h3⟩ := runM_bind_inv _ _ _ _ _ _ h2
        have hp' : p' = p ∧ s2 = s1 := by
          have : (Except.ok (p, s1) : Res Program) = .ok (p', s2) := hrd
          have h5 := Except.ok.inj this
          exact ⟨(congrArg Prod.fst h5).symm, (congrArg Prod.snd h5).symm⟩
        obtain ⟨rfl, rfl⟩ := hp'
        obtain ⟨n1, tvs, hes, hrv⟩ := hargs _ _ _ _ _ _ (hk.mono (Nat.le_succ _)) hr hm
        cases hdec : p'.fns[f]? with
        | none =>
          rw [hdec] at h3
          simp only at h3
          exact (runM_throw_ne h3).elim
        | some dec =>
          rw [hdec] at h3
          simp only at h3
          have hsd := hG f dec hf hdec
          rw [hsig] at hsd
          simp only [sigOf, Option.some.injEq, Prod.mk.injEq] at hsd
          obtain ⟨rfl, rfl⟩ := hsd
          obtain ⟨n2, tv, hcl, hrv2⟩ := hk.calls d (Nat.lt_succ_self d) f hf hdec hrv h3
          refine ⟨max n1 n2 + 1, tv, ?_, RepK.mono hrk hrv2⟩
          have a1 := evalEs_mono (Nat.le_max_left n1 n2) hes
          have a2 := callF_mono (Nat.le_max_right n1 n2) hcl
          show (do let vs ← evalEs tp (max n1 n2) tenv ts; callF tp (max n1 n2) f vs) = _
          rw [a1]; exact a2
    · cases h
  | k, .field e f, t, h => by
    apply ESimK.of_strip
    simp only [chkE] at h
    split at h
    · rename_i t' g hx
      rw [hx]
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
      obtain ⟨⟨⟨⟨⟨rfl, hf1⟩, hf2⟩, hf3⟩, hf4⟩, hk0, he⟩ := h
      have ih : ESim ty _ tp p _ _ _ := (chkE_sim hT hG .any e t' he).rep
      intro d env tenv s s' v hk hr hrun
      cases d with
      | zero => exact (depth0_expr hrun).elim
      | succ d =>
        simp only [evalExprD] at hrun
        obtain ⟨a, s1, ha, h2⟩ := runM_bind_inv _ _ _ _ _ _ hrun
        obtain ⟨n, c, fs, rfl, hlk, rfl⟩ := fieldOf_inv hf1 hf2 hf3 h2
        obtain ⟨n1, ta, he1, hra⟩ := ih _ _ _ _ _ _ (hk.mono (Nat.le_succ _)) hr ha
        obtain ⟨tag, tfs, tw, rfl, hlk', hrw, hkw, hvw⟩ := hra.recK_inv hlk hf4
        rw [← hT] at hkw hvw
        refine ⟨n1 + 1, tw, ?_, RepK.mono hk0 ⟨hrw, hkw, hvw⟩⟩
        show (do let r ← evalE tp n1 tenv t'; memberOf r (Leanto.Backend.Common.fieldId f)) = _
        rw [he1]
        simpa [memberOf] using hlk'
    · cases h
  | k, .construct tn c fs, t, h => by
    apply ESimK.of_strip
    simp only [chkE] at h
    split at h
    · rename_i tag ps hx
      rw [hx]
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨hsk, hc⟩, hfs⟩ := h
      apply ESimK.of_solid hsk rfl
      have ihf : FsSim ty _ tp p _ _ _ := chkFs_sim hT hG fs ps hfs
      intro d env tenv s s' v hk hr hrun
      cases d with
      | zero => exact (depth0_expr hrun).elim
      | succ d =>
        simp only [evalExprD] at hrun
        obtain ⟨fv, s1, hm, h2⟩ := runM_bind_inv _ _ _ _ _ _ hrun
        obtain ⟨rfl, rfl⟩ := runM_pure_ok h2
        obtain ⟨n, tfs, hev, hrf⟩ := ihf _ _ _ _ _ _ (hk.mono (Nat.le_succ _)) hr hm
        unfold consOk at hc
        rw [hT] at hc
        cases hd : ty.get? tn with
        | none => rw [hd] at hc; cases hc
        | some dcl =>
          rw [hd] at hc
          cases dcl with
          | enum => cases hc
          | struct nm ps' fl =>
            simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hc
            obtain ⟨rfl, rfl⟩ := hc
            exact ⟨n + 1, _, by simp [evalE, hev], Rep.struct hd rfl hrf⟩
          | union nm ps' cts =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hc
            obtain ⟨⟨rfl, hcn⟩, htd⟩ := hc
            exact ⟨n + 1, _, by simp [evalE, hev], Rep.union hd (by simpa [ctorNames] using hcn) htd hrf⟩
    · rename_i s0 hx
      rw [hx]
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨hsk, hc⟩, hfs⟩ := h
      have hfs0 : fs = [] := by cases fs <;> simp_all [chkFs]
      subst hfs0
      intro d env tenv s s' v hk hr hrun
      cases d with
      | zero => exact (depth0_expr hrun).elim
      | succ d =>
        simp only [evalExprD, List.mapM_nil] at hrun
        obtain ⟨fv, s1, hm, h2⟩ := runM_bind_inv _ _ _ _ _ _ hrun
        obtain ⟨rfl, rfl⟩ := runM_pure_ok h2
        obtain ⟨rfl, rfl⟩ := runM_pure_ok hm
        unfold enumOk at hc
        rw [hT] at hc
        cases hd : ty.get? tn with
        | none => rw [hd] at hc; cases hc
        | some dcl =>
          rw [hd] at hc
          cases dcl with
          | enum nm cs ts =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hc
            obtain ⟨⟨rfl, hcn⟩, htd⟩ := hc
            exact ⟨1, _, by simp [evalE], RepK.mono hsk
              (RepK.of (Rep.enum hd (by simpa [ctorNames] using hcn) htd) ⟨_, rfl⟩ (by simp [KV]))⟩
          | struct => cases hc
          | union => cases hc
    · cases h
  | k, .prim op as, t, h => by
    rw [chkE.eq_def] at h; simp only at h
    split at h
    -- an unsigned fixed-width primitive
    · rename_i w o
      simp only [Bool.and_eq_true] at h
      obtain ⟨hw, h⟩ := h
      have hnb : Prim.uint w o ≠ .bool_and ∧ Prim.uint w o ≠ .bool_or :=
        ⟨(by intro e; cases e), (by intro e; cases e)⟩
      by_cases hto : o = "to_nat"
      · subst hto
        simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true] at h
        obtain ⟨hle, hxs⟩ := h
        have ih : EsSimK ty _ tp p _ _ _ _ := chkEsK_sim hT hG [.ubig w] as [t] hxs
        intro d env tenv s s' v hk hr hrun
        cases d with
        | zero => exact (depth0_expr hrun).elim
        | succ d =>
        obtain ⟨vs, s1, hm, h3⟩ := ir_prim_inv hnb.1 hnb.2 hrun
        obtain ⟨n, tvs, hes, hrv⟩ := ih _ _ _ _ _ _ (hk.mono (Nat.le_succ _)) hr hm
        obtain ⟨m, a, rfl, ha⟩ := evalEs_inv1 hes
        obtain ⟨u, rfl, hu⟩ := hrv.inv1
        obtain ⟨x, rfl, hx, rfl⟩ := uint_to_nat_sem hu h3
        exact ⟨m, _, ha, RepK.mono hle ⟨Rep.nat x, ⟨x, rfl, by omega, by exact_mod_cast hx⟩, trivial⟩⟩
      have hto' : (o == "to_nat") = false := by simpa using hto
      simp only [hto', Bool.false_eq_true, ↓reduceIte] at h
      apply ESimK.of_strip
      split at h
      -- `BigInt.asUintN(w, …)`
      · rename_i w' inner hx
        rw [hx]
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨hw', hle⟩, h⟩ := h
        subst w'
        by_cases hof : o = "of_nat"
        · subst hof
          simp only [↓reduceIte] at h
          have ih : EsSimK ty _ tp p _ _ _ _ := chkEsK_sim hT hG [.any] as [inner] h
          intro d env tenv s s' v hk hr hrun
          cases d with
          | zero => exact (depth0_expr hrun).elim
          | succ d =>
          obtain ⟨vs, s1, hm, h3⟩ := ir_prim_inv hnb.1 hnb.2 hrun
          obtain ⟨n, tvs, hes, hrv⟩ := ih _ _ _ _ _ _ (hk.mono (Nat.le_succ _)) hr hm
          obtain ⟨m, a, rfl, ha⟩ := evalEs_inv1 hes
          obtain ⟨u, rfl, hu⟩ := hrv.inv1
          obtain ⟨x, rfl, rfl⟩ := uint_of_nat_sem hw hu.rep h3
          refine ⟨m + 4, _, ?_, RepK.uint_of_le hle (Nat.mod_lt x (Nat.two_pow_pos w))⟩
          rw [evalE_gcall2 ha, asUintN_nat]
        · simp only [hof, ↓reduceIte] at h
          split at h
          · rename_i bo x y
            simp only [Bool.and_eq_true] at h
            obtain ⟨hob, hxs⟩ := h
            have ih : EsSimK ty _ tp p _ _ _ _ := chkEsK_sim hT hG [.ubig w, .ubig w] as [x, y] hxs
            intro d env tenv s s' v hk hr hrun
            cases d with
            | zero => exact (depth0_expr hrun).elim
            | succ d =>
            obtain ⟨vs, s1, hm, h3⟩ := ir_prim_inv hnb.1 hnb.2 hrun
            obtain ⟨n, tvs, hes, hrv⟩ := ih _ _ _ _ _ _ (hk.mono (Nat.le_succ _)) hr hm
            obtain ⟨m, ta, tb, rfl, hxa, hyb⟩ := evalEs_inv2 hes
            obtain ⟨va, vb, rfl, ha, hb⟩ := hrv.inv2
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hob
            rcases hob with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
            · obtain ⟨a, b, rfl, rfl, -, -, hres⟩ := uint_arith_sem hw ha hb (Or.inl rfl) h3
              obtain ⟨-, rfl⟩ := hres.resolve_right (by simp)
              have hbin := evalE_bin_ok (o := .add) ⟨by decide, by decide⟩ hxa hyb rfl
              refine ⟨m + 1 + 4, _, ?_, RepK.uint_of_le hle (Nat.mod_lt _ (Nat.two_pow_pos w))⟩
              rw [evalE_gcall2 hbin, show ((a : Int) + b) = ((a + b : Nat) : Int) by push_cast; rfl,
                asUintN_nat]
            · obtain ⟨a, b, rfl, rfl, -, hb', hres⟩ := uint_arith_sem hw ha hb (Or.inr (Or.inl rfl)) h3
              obtain ⟨-, rfl⟩ := (hres.resolve_left (by simp)).resolve_right (by simp)
              have hbin := evalE_bin_ok (o := .sub) ⟨by decide, by decide⟩ hxa hyb rfl
              refine ⟨m + 1 + 4, _, ?_, RepK.uint_of_le hle (Nat.mod_lt _ (Nat.two_pow_pos w))⟩
              rw [evalE_gcall2 hbin, asUintN_sub w a b hb']
            · obtain ⟨a, b, rfl, rfl, -, -, hres⟩ := uint_arith_sem hw ha hb (Or.inr (Or.inr (Or.inl rfl))) h3
              obtain ⟨-, rfl⟩ := ((hres.resolve_left (by simp)).resolve_left (by simp)).resolve_right (by simp)
              have hbin := evalE_bin_ok (o := .mul) ⟨by decide, by decide⟩ hxa hyb rfl
              refine ⟨m + 1 + 4, _, ?_, RepK.uint_of_le hle (Nat.mod_lt _ (Nat.two_pow_pos w))⟩
              rw [evalE_gcall2 hbin, show ((a : Int) * b) = ((a * b : Nat) : Int) by push_cast; rfl,
                asUintN_nat]
          · cases h
      -- `a === b`, `a < b`, `a <= b`
      · rename_i bo x y hx
        rw [hx]
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hsk, hob⟩, hxs⟩ := h
        have ih : EsSimK ty _ tp p _ _ _ _ := chkEsK_sim hT hG [.ubig w, .ubig w] as [x, y] hxs
        intro d env tenv s s' v hk hr hrun
        cases d with
        | zero => exact (depth0_expr hrun).elim
        | succ d =>
        obtain ⟨vs, s1, hm, h3⟩ := ir_prim_inv hnb.1 hnb.2 hrun
        obtain ⟨n, tvs, hes, hrv⟩ := ih _ _ _ _ _ _ (hk.mono (Nat.le_succ _)) hr hm
        obtain ⟨m, ta, tb, rfl, hxa, hyb⟩ := evalEs_inv2 hes
        obtain ⟨va, vb, rfl, ha, hb⟩ := hrv.inv2
        have hsol : ∀ c : Bool, KOk k (.bool c) := fun c => KOk.mono hsk ⟨by simp, by simp⟩
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hob
        rcases hob with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
        · obtain ⟨a, b, rfl, rfl, hres⟩ := uint_cmp_sem hw ha hb (Or.inl rfl) h3
          obtain ⟨-, rfl⟩ := hres.resolve_right (by simp)
          refine ⟨m + 1, .bool (decide (a = b)), evalE_bin_ok ⟨by decide, by decide⟩ hxa hyb
            (by simp [binOp, strictEq]; omega), RepK.of (Rep.bool _) (hsol _) (KV.of_solid hsk)⟩
        · obtain ⟨a, b, rfl, rfl, hres⟩ := uint_cmp_sem hw ha hb (Or.inr (Or.inl rfl)) h3
          obtain ⟨-, rfl⟩ := (hres.resolve_left (by simp)).resolve_right (by simp)
          refine ⟨m + 1, .bool (decide (a < b)), evalE_bin_ok ⟨by decide, by decide⟩ hxa hyb
            (by simp [binOp]), RepK.of (Rep.bool _) (hsol _) (KV.of_solid hsk)⟩
        · obtain ⟨a, b, rfl, rfl, hres⟩ := uint_cmp_sem hw ha hb (Or.inr (Or.inr rfl)) h3
          obtain ⟨-, rfl⟩ := (hres.resolve_left (by simp)).resolve_left (by simp)
          refine ⟨m + 1, .bool (decide (a ≤ b)), evalE_bin_ok ⟨by decide, by decide⟩ hxa hyb
            (by simp [binOp]), RepK.of (Rep.bool _) (hsol _) (KV.of_solid hsk)⟩
      -- `rt.natDiv(a, b)`, `rt.natMod(a, b)`
      · rename_i f xs hx
        rw [hx]
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hle, hof⟩, hxs⟩ := h
        obtain ⟨x, y, rfl⟩ := chkEsK_len2 hxs
        have ih : EsSimK ty _ tp p _ _ _ _ := chkEsK_sim hT hG [.ubig w, .ubig w] as [x, y] hxs
        intro d env tenv s s' v hk hr hrun
        cases d with
        | zero => exact (depth0_expr hrun).elim
        | succ d =>
        obtain ⟨vs, s1, hm, h3⟩ := ir_prim_inv hnb.1 hnb.2 hrun
        obtain ⟨n, tvs, hes, hrv⟩ := ih _ _ _ _ _ _ (hk.mono (Nat.le_succ _)) hr hm
        obtain ⟨m, ta, tb, rfl, -, -⟩ := evalEs_inv2 hes
        obtain ⟨va, vb, rfl, ha, hb⟩ := hrv.inv2
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hof
        rcases hof with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · obtain ⟨a, b, rfl, rfl, ha', -, hres⟩ := uint_arith_sem hw ha hb (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) h3
          obtain ⟨-, rfl⟩ := (((hres.resolve_left (by simp)).resolve_left (by simp)).resolve_left (by simp)).resolve_right (by simp)
          refine ⟨n + 1, _, by simp [evalE, hes, rtCall, Correctness.Runtime.TS.natDiv_correct],
            RepK.uint_of_le hle (Nat.lt_of_le_of_lt (Nat.div_le_self a b) ha')⟩
        · obtain ⟨a, b, rfl, rfl, ha', -, hres⟩ := uint_arith_sem hw ha hb (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) h3
          obtain ⟨-, rfl⟩ := (((hres.resolve_left (by simp)).resolve_left (by simp)).resolve_left (by simp)).resolve_left (by simp)
          refine ⟨n + 1, _, by simp [evalE, hes, rtCall, Correctness.Runtime.TS.natMod_correct],
            RepK.uint_of_le hle (Nat.lt_of_le_of_lt (Nat.mod_le a b) ha')⟩
      · cases h
    -- a signed fixed-width primitive
    · rename_i w o
      simp only [Bool.and_eq_true] at h
      obtain ⟨hw, h⟩ := h
      have hnb : Prim.sint w o ≠ .bool_and ∧ Prim.sint w o ≠ .bool_or :=
        ⟨(by intro e; cases e), (by intro e; cases e)⟩
      by_cases hto : o = "to_int"
      · subst hto
        simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true] at h
        obtain ⟨hle, hxs⟩ := h
        have ih : EsSimK ty _ tp p _ _ _ _ := chkEsK_sim hT hG [.sbig w] as [t] hxs
        intro d env tenv s s' v hk hr hrun
        cases d with
        | zero => exact (depth0_expr hrun).elim
        | succ d =>
        obtain ⟨vs, s1, hm, h3⟩ := ir_prim_inv hnb.1 hnb.2 hrun
        obtain ⟨n, tvs, hes, hrv⟩ := ih _ _ _ _ _ _ (hk.mono (Nat.le_succ _)) hr hm
        obtain ⟨m, a, rfl, ha⟩ := evalEs_inv1 hes
        obtain ⟨u, rfl, hu⟩ := hrv.inv1
        obtain ⟨x, rfl, -, rfl⟩ := sint_to_int_sem hw hu h3
        exact ⟨m, _, ha, RepK.mono hle ⟨Rep.int x, hu.2⟩⟩
      have hto' : (o == "to_int") = false := by simpa using hto
      simp only [hto', Bool.false_eq_true, ↓reduceIte] at h
      apply ESimK.of_strip
      split at h
      -- `BigInt.asIntN(w', …)`
      · rename_i w' inner hx
        rw [hx]
        simp only [Bool.and_eq_true] at h
        obtain ⟨hle, h⟩ := h
        by_cases hof : (o == "of_nat" || o == "of_int") = true
        · simp only [hof, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨rfl, h⟩ := h
          have ih : EsSimK ty _ tp p _ _ _ _ := chkEsK_sim hT hG [.any] as [inner] h
          intro d env tenv s s' v hk hr hrun
          cases d with
          | zero => exact (depth0_expr hrun).elim
          | succ d =>
          obtain ⟨vs, s1, hm, h3⟩ := ir_prim_inv hnb.1 hnb.2 hrun
          obtain ⟨n, tvs, hes, hrv⟩ := ih _ _ _ _ _ _ (hk.mono (Nat.le_succ _)) hr hm
          obtain ⟨m, a, rfl, ha⟩ := evalEs_inv1 hes
          obtain ⟨u, rfl, hu⟩ := hrv.inv1
          have ho : o = "of_nat" ∨ o = "of_int" := by simpa using hof
          obtain ⟨x, rfl, rfl⟩ := sint_of_sem hw ho hu.rep h3
          exact ⟨m + 4, _, by rw [evalE_gcall2 ha]; rfl, RepK.mono hle (RepK.sint hw x)⟩
        simp only [Bool.not_eq_true] at hof
        simp only [hof, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hts : (o == "to_sint" ++ toString w') = true
        · simp only [hts, ↓reduceIte, Bool.and_eq_true] at h
          obtain ⟨hw', h⟩ := h
          have ho : o = "to_sint" ++ toString w' := by simpa using hts
          subst ho
          have ih : EsSimK ty _ tp p _ _ _ _ := chkEsK_sim hT hG [.sbig w] as [inner] h
          intro d env tenv s s' v hk hr hrun
          cases d with
          | zero => exact (depth0_expr hrun).elim
          | succ d =>
          obtain ⟨vs, s1, hm, h3⟩ := ir_prim_inv hnb.1 hnb.2 hrun
          obtain ⟨n, tvs, hes, hrv⟩ := ih _ _ _ _ _ _ (hk.mono (Nat.le_succ _)) hr hm
          obtain ⟨m, a, rfl, ha⟩ := evalEs_inv1 hes
          obtain ⟨u, rfl, hu⟩ := hrv.inv1
          obtain ⟨x, rfl, rfl⟩ := sint_to_sint_sem hw hw' hu h3
          exact ⟨m + 4, _, by rw [evalE_gcall2 ha]; rfl, RepK.mono hle (RepK.sint hw' x)⟩
        simp only [Bool.not_eq_true] at hts
        simp only [hts, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨rfl, h⟩ := h
        split at h
        · rename_i bo x y
          simp only [Bool.and_eq_true] at h
          obtain ⟨hob, hxs⟩ := h
          have ih : EsSimK ty _ tp p _ _ _ _ := chkEsK_sim hT hG [.sbig w', .sbig w'] as [x, y] hxs
          intro d env tenv s s' v hk hr hrun
          cases d with
          | zero => exact (depth0_expr hrun).elim
          | succ d =>
          obtain ⟨vs, s1, hm, h3⟩ := ir_prim_inv hnb.1 hnb.2 hrun
          obtain ⟨n, tvs, hes, hrv⟩ := ih _ _ _ _ _ _ (hk.mono (Nat.le_succ _)) hr hm
          obtain ⟨m, ta, tb, rfl, hxa, hyb⟩ := evalEs_inv2 hes
          obtain ⟨va, vb, rfl, ha, hb⟩ := hrv.inv2
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hob
          rcases hob with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
          · obtain ⟨a, b, rfl, rfl, -, -, hres, -⟩ := sint_bin_sem hw ha hb (by simp) h3
            obtain rfl := hres rfl
            have hbin := evalE_bin_ok (o := .add) ⟨by decide, by decide⟩ hxa hyb rfl
            exact ⟨m + 1 + 4, _, by rw [evalE_gcall2 hbin]; rfl, RepK.mono hle (RepK.sint hw _)⟩
          · obtain ⟨a, b, rfl, rfl, -, -, -, hres, -⟩ := sint_bin_sem hw ha hb (by simp) h3
            obtain rfl := hres rfl
            have hbin := evalE_bin_ok (o := .sub) ⟨by decide, by decide⟩ hxa hyb rfl
            exact ⟨m + 1 + 4, _, by rw [evalE_gcall2 hbin]; rfl, RepK.mono hle (RepK.sint hw _)⟩
          · obtain ⟨a, b, rfl, rfl, -, -, -, -, hres, -⟩ := sint_bin_sem hw ha hb (by simp) h3
            obtain rfl := hres rfl
            have hbin := evalE_bin_ok (o := .mul) ⟨by decide, by decide⟩ hxa hyb rfl
            exact ⟨m + 1 + 4, _, by rw [evalE_gcall2 hbin]; rfl, RepK.mono hle (RepK.sint hw _)⟩
        · rename_i f xs
          simp only [Bool.and_eq_true] at h
          obtain ⟨hof, hxs⟩ := h
          obtain ⟨x, y, rfl⟩ := chkEsK_len2 hxs
          have ih : EsSimK ty _ tp p _ _ _ _ := chkEsK_sim hT hG [.sbig w', .sbig w'] as [x, y] hxs
          intro d env tenv s s' v hk hr hrun
          cases d with
          | zero => exact (depth0_expr hrun).elim
          | succ d =>
          obtain ⟨vs, s1, hm, h3⟩ := ir_prim_inv hnb.1 hnb.2 hrun
          obtain ⟨n, tvs, hes, hrv⟩ := ih _ _ _ _ _ _ (hk.mono (Nat.le_succ _)) hr hm
          obtain ⟨m, ta, tb, rfl, -, -⟩ := evalEs_inv2 hes
          obtain ⟨va, vb, rfl, ha, hb⟩ := hrv.inv2
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hof
          rcases hof with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · obtain ⟨a, b, rfl, rfl, -, -, -, -, -, hres, -⟩ := sint_bin_sem hw ha hb (by simp) h3
            obtain rfl := hres rfl
            have hrt : evalE tp (n + 1) tenv (.rt "sintDiv" [x, y]) =
                some (.big (Correctness.Runtime.TS.sintDiv a b)) := by simp [evalE, hes, rtCall]
            exact ⟨n + 1 + 4, _, by rw [evalE_gcall2 hrt]; rfl, RepK.mono hle (RepK.sint hw _)⟩
          · obtain ⟨a, b, rfl, rfl, -, -, -, -, -, -, hres, -⟩ := sint_bin_sem hw ha hb (by simp) h3
            obtain rfl := hres rfl
            have hrt : evalE tp (n + 1) tenv (.rt "sintMod" [x, y]) =
                some (.big (Correctness.Runtime.TS.sintMod a b)) := by simp [evalE, hes, rtCall]
            exact ⟨n + 1 + 4, _, by rw [evalE_gcall2 hrt]; rfl, RepK.mono hle (RepK.sint hw _)⟩
        · cases h
      -- `a === b`, `a < b`, `a <= b`
      · rename_i bo x y hx
        rw [hx]
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hsk, hob⟩, hxs⟩ := h
        have ih : EsSimK ty _ tp p _ _ _ _ := chkEsK_sim hT hG [.sbig w, .sbig w] as [x, y] hxs
        intro d env tenv s s' v hk hr hrun
        cases d with
        | zero => exact (depth0_expr hrun).elim
        | succ d =>
        obtain ⟨vs, s1, hm, h3⟩ := ir_prim_inv hnb.1 hnb.2 hrun
        obtain ⟨n, tvs, hes, hrv⟩ := ih _ _ _ _ _ _ (hk.mono (Nat.le_succ _)) hr hm
        obtain ⟨m, ta, tb, rfl, hxa, hyb⟩ := evalEs_inv2 hes
        obtain ⟨va, vb, rfl, ha, hb⟩ := hrv.inv2
        have hsol : ∀ c : Bool, KOk k (.bool c) := fun c => KOk.mono hsk ⟨by simp, by simp⟩
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hob
        rcases hob with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
        · obtain ⟨a, b, rfl, rfl, -, -, -, -, -, -, -, hres, -⟩ := sint_bin_sem hw ha hb (by simp) h3
          obtain rfl := hres rfl
          exact ⟨m + 1, .bool (decide (a = b)), evalE_bin_ok ⟨by decide, by decide⟩ hxa hyb
            (by simp [binOp, strictEq]), RepK.of (Rep.bool _) (hsol _) (KV.of_solid hsk)⟩
        · obtain ⟨a, b, rfl, rfl, -, -, -, -, -, -, -, -, hres, -⟩ := sint_bin_sem hw ha hb (by simp) h3
          obtain rfl := hres rfl
          exact ⟨m + 1, .bool (decide (a < b)), evalE_bin_ok ⟨by decide, by decide⟩ hxa hyb
            (by simp [binOp]), RepK.of (Rep.bool _) (hsol _) (KV.of_solid hsk)⟩
        · obtain ⟨a, b, rfl, rfl, -, -, -, -, -, -, -, -, -, hres⟩ := sint_bin_sem hw ha hb (by simp) h3
          obtain rfl := hres rfl
          exact ⟨m + 1, .bool (decide (a ≤ b)), evalE_bin_ok ⟨by decide, by decide⟩ hxa hyb
            (by simp [binOp]), RepK.of (Rep.bool _) (hsol _) (KV.of_solid hsk)⟩
      -- `rt.sintToNat(a)`
      · rename_i f xs hx
        rw [hx]
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨⟨hsk, rfl⟩, rfl⟩, hxs⟩ := h
        obtain ⟨x, rfl⟩ : ∃ x, xs = [x] := by
          have := chkEsK_len hxs
          match xs, this with
          | [x], _ => exact ⟨x, rfl⟩
        have ih : EsSimK ty _ tp p _ _ _ _ := chkEsK_sim hT hG [.sbig w] as [x] hxs
        intro d env tenv s s' v hk hr hrun
        cases d with
        | zero => exact (depth0_expr hrun).elim
        | succ d =>
        obtain ⟨vs, s1, hm, h3⟩ := ir_prim_inv hnb.1 hnb.2 hrun
        obtain ⟨n, tvs, hes, hrv⟩ := ih _ _ _ _ _ _ (hk.mono (Nat.le_succ _)) hr hm
        obtain ⟨m, a, rfl, -⟩ := evalEs_inv1 hes
        obtain ⟨u, rfl, hu⟩ := hrv.inv1
        obtain ⟨y, rfl, rfl⟩ := sint_to_nat_sem hw hu h3
        have he : Correctness.Runtime.TS.sintToNat y = ((y.toNat : Nat) : Int) := by
          unfold Correctness.Runtime.TS.sintToNat; split <;> omega
        refine ⟨n + 1, _, by simp [evalE, hes, rtCall, he], RepK.of (Rep.nat _) ?_ (KV.of_solid hsk)⟩
        exact KOk.mono hsk ⟨by simp, by simp⟩
      · cases h
    -- the other primitives
    · rename_i hnu
      by_cases hon : op = .int_of_nat
      · subst hon
        simp only [decide_true, ite_true] at h
        have ih : EsSimK ty _ tp p _ _ _ _ := chkEsK_sim hT hG [k] as [t] h
        intro d env tenv s s' v hk hr hrun
        cases d with
        | zero => exact (depth0_expr hrun).elim
        | succ d =>
          obtain ⟨vs, s1, hm, h3⟩ := ir_prim_inv (by decide) (by decide) hrun
          obtain ⟨n, tvs, hes, hrv⟩ := ih _ _ _ _ _ _ (hk.mono (Nat.le_succ _)) hr hm
          obtain ⟨m, a, rfl, ha⟩ := evalEs_inv1 hes
          obtain ⟨w, rfl, hw⟩ := hrv.inv1
          obtain ⟨x, rfl, rfl, -⟩ := arms_int_of_nat h3
          have hkk := hw.2.1
          have hkv := hw.2.2
          have hwa := hw.rep.inv_nat
          subst hwa
          exact ⟨m, _, ha, RepK.of (Rep.int _) hkk (by cases k <;> simp_all [KV])⟩
      simp only [hon, decide_false, Bool.false_eq_true, ite_false] at h
      apply ESimK.of_strip
      split at h
      -- a binary operator
      · rename_i o x y hx
        rw [hx]
        rw [Bool.and_eq_true] at h
        obtain ⟨hsk, h⟩ := h
        rw [Bool.or_eq_true] at h
        rcases h with h | h
        rotate_left
        -- `a === b`, `a !== b` on enum values
        · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
          obtain ⟨hcoh, h⟩ := h
          rw [hT] at hcoh
          rcases h with ⟨⟨rfl, rfl⟩, hxy⟩ | ⟨⟨rfl, rfl⟩, hm⟩
          · obtain ⟨a1, a2, rfl⟩ : ∃ a b, as = [a, b] := by
              match as, hxy with
              | [a, b], _ => exact ⟨a, b, rfl⟩
              | [], h => simp [chkEsK] at h
              | [_], h => simp [chkEsK] at h
              | _ :: _ :: _ :: _, h => simp [chkEsK] at h
            exact ESimK.enum_eq hsk hcoh (chkEsK_sim hT hG [.estr, .estr] [a1, a2] [x, y] hxy)
          · split at hm
            · rename_i ab
              obtain ⟨a1, a2, rfl⟩ : ∃ a b, ab = [a, b] := by
                match ab, hm with
                | [a, b], _ => exact ⟨a, b, rfl⟩
                | [], h => simp [chkEsK] at h
                | [_], h => simp [chkEsK] at h
                | _ :: _ :: _ :: _, h => simp [chkEsK] at h
              exact ESimK.enum_neq hsk hcoh (chkEsK_sim hT hG [.estr, .estr] [a1, a2] [x, y] hm)
            · cases hm
        apply ESimK.of_solid hsk rfl
        simp only [Bool.and_eq_true, Bool.or_eq_true] at h
        obtain ⟨hop, hxy⟩ := h
        have ih : EsSim ty _ tp p _ _ _ := chkEs_sim hT hG as [x, y] hxy
        intro d env tenv s s' v hk hr hrun
        cases d with
        | zero => exact (depth0_expr hrun).elim
        | succ d =>
        rcases hop with (hb | hand) | hor
        · rw [binPrim_eq] at hb
          have hb : binOf op = some o := by simpa using hb
          have hns := binOf_not_bool hb
          obtain ⟨vs, s1, hm, h3⟩ := ir_prim_inv hns.1 hns.2 hrun
          obtain ⟨n, tvs, hes, hrv⟩ := ih _ _ _ _ _ _ (hk.mono (Nat.le_succ _)) hr hm
          obtain ⟨m, ta, tb, rfl, hxa, hyb⟩ := evalEs_inv2 hes
          obtain ⟨va, vb, rfl, hra, hrb⟩ := hrv.inv2
          obtain ⟨tv, hbin, hrv', -⟩ := prim_sem hb hra hrb h3
          exact ⟨m + 1, tv, evalE_bin_ok (binOf_strict hb) hxa hyb hbin, hrv'⟩
        · simp only [decide_eq_true_eq] at hand
          obtain ⟨rfl, rfl⟩ := hand
          obtain ⟨as1, as2, rfl⟩ : ∃ a b, as = [a, b] := by
            have := chkEs_len hxy
            match as, this with
            | [a, b], _ => exact ⟨a, b, rfl⟩
          have iha : ESim ty _ tp p _ _ _ := (chkE_sim hT hG .any as1 x (by simp [chkEs] at hxy; exact hxy.1)).rep
          have ihb : ESim ty _ tp p _ _ _ := (chkE_sim hT hG .any as2 y (by simp [chkEs] at hxy; exact hxy.2)).rep
          obtain ⟨xb, s1, hva, hcase⟩ := ir_and_inv hrun
          obtain ⟨na, tva, hea, hra⟩ := iha _ _ _ _ _ _ (hk.mono (Nat.le_succ _)) hr hva
          have htva := hra.inv_bool
          subst htva
          rcases hcase with ⟨rfl, yb, s3, hvb, rfl⟩ | ⟨rfl, rfl⟩
          · obtain ⟨nb, tvb, heb, hrb⟩ := ihb _ _ _ _ _ _ (hk.mono (Nat.le_succ _)) hr hvb
            have htvb := hrb.inv_bool
            subst htvb
            have hx' := evalE_mono (Nat.le_max_left na nb) hea
            have hy' := evalE_mono (Nat.le_max_right na nb) heb
            exact ⟨max na nb + 1, _, by simp [evalE, hx', hy'], Rep.bool yb⟩
          · exact ⟨na + 1, _, by simp [evalE, hea], Rep.bool false⟩
        · simp only [decide_eq_true_eq] at hor
          obtain ⟨rfl, rfl⟩ := hor
          obtain ⟨as1, as2, rfl⟩ : ∃ a b, as = [a, b] := by
            have := chkEs_len hxy
            match as, this with
            | [a, b], _ => exact ⟨a, b, rfl⟩
          have iha : ESim ty _ tp p _ _ _ := (chkE_sim hT hG .any as1 x (by simp [chkEs] at hxy; exact hxy.1)).rep
          have ihb : ESim ty _ tp p _ _ _ := (chkE_sim hT hG .any as2 y (by simp [chkEs] at hxy; exact hxy.2)).rep
          obtain ⟨xb, s1, hva, hcase⟩ := ir_or_inv hrun
          obtain ⟨na, tva, hea, hra⟩ := iha _ _ _ _ _ _ (hk.mono (Nat.le_succ _)) hr hva
          have htva := hra.inv_bool
          subst htva
          rcases hcase with ⟨rfl, yb, s3, hvb, rfl⟩ | ⟨rfl, rfl⟩
          · obtain ⟨nb, tvb, heb, hrb⟩ := ihb _ _ _ _ _ _ (hk.mono (Nat.le_succ _)) hr hvb
            have htvb := hrb.inv_bool
            subst htvb
            have hx' := evalE_mono (Nat.le_max_left na nb) hea
            have hy' := evalE_mono (Nat.le_max_right na nb) heb
            exact ⟨max na nb + 1, _, by simp [evalE, hx', hy'], Rep.bool yb⟩
          · exact ⟨na + 1, _, by simp [evalE, hea], Rep.bool true⟩
      -- `!`
      · rename_i x hx
        rw [hx]
        rw [Bool.and_eq_true] at h
        obtain ⟨hsk, h⟩ := h
        apply ESimK.of_solid hsk rfl
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨rfl, hxs⟩ := h
        have ih : EsSim ty _ tp p _ _ _ := chkEs_sim hT hG as [x] hxs
        intro d env tenv s s' v hk hr hrun
        cases d with
        | zero => exact (depth0_expr hrun).elim
        | succ d =>
          obtain ⟨vs, s1, hm, h3⟩ := ir_prim_inv (by decide) (by decide) hrun
          obtain ⟨n, tvs, hes, hrv⟩ := ih _ _ _ _ _ _ (hk.mono (Nat.le_succ _)) hr hm
          obtain ⟨m, a, rfl, ha⟩ := evalEs_inv1 hes
          obtain ⟨w, rfl, hw⟩ := hrv.inv1
          obtain ⟨x, rfl, rfl, -⟩ := arms_bool_not h3
          rw [hw.inv_bool] at ha
          exact ⟨m + 1, _, by simp [evalE, ha, unOp], Rep.bool _⟩
      -- a runtime call
      · rename_i f xs hx
        rw [hx]
        rw [Bool.or_eq_true] at h
        rcases h with h | h
        -- the list cursors
        · rw [Bool.and_eq_true] at h
          obtain ⟨hop, hxs⟩ := h
          obtain ⟨x, y, a1, a2, rfl, rfl⟩ := chkEsK_two hxs
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hop
          exact ESimK.cursor (by rcases hop with (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩
                                 <;> simp_all)
            (chkEsK_sim hT hG [.lst, .any] [a1, a2] [x, y] hxs)
        rw [Bool.and_eq_true] at h
        obtain ⟨hsk, h⟩ := h
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
        obtain ⟨hop, hxs⟩ := h
        rw [Bool.or_eq_true] at hsk
        rcases hsk with hsk | hsk
        rotate_left
        -- `rt.nil()` at the kind of a chain
        · simp only [Bool.and_eq_true, beq_iff_eq] at hsk
          obtain ⟨rfl, rfl⟩ := hsk
          have hnil : op = .list_nil ∧ xs = [] := by
            rcases hop with (⟨hb, -⟩ | ⟨hop1, -⟩) | ⟨⟨hop, -⟩, hl⟩
            · exfalso; revert hb; cases op <;> simp [rtPrim]
            · rcases hop1 with ⟨-, h1⟩ | ⟨-, h1⟩ <;> simp at h1
            · exact ⟨hop, List.eq_nil_of_length_eq_zero hl⟩
          obtain ⟨rfl, rfl⟩ := hnil
          have has : as = [] := by cases as <;> simp_all [chkEs]
          subst has
          intro d env tenv s s' v hk hr hrun
          cases d with
          | zero => exact (depth0_expr hrun).elim
          | succ d =>
          obtain ⟨vs, s1, hm, h3⟩ := ir_prim_inv (by decide) (by decide) hrun
          simp only [List.mapM_nil] at hm
          obtain ⟨rfl, rfl⟩ := runM_pure_ok hm
          obtain ⟨rfl, -⟩ := arms_list_nil h3
          exact ⟨2, _, by simp [evalE, evalEs, rtCall], RepK.of (Rep.list RepL.nil) ⟨[], rfl⟩ ⟨[], rfl⟩⟩
        have hsol : solidT (.rt f xs) = true := by
          rcases hop with (⟨hb, -⟩ | ⟨hop1, -⟩) | ⟨⟨-, rfl⟩, -⟩
          · cases op <;> simp [rtPrim] at hb <;> subst hb <;> simp [solidT]
          · rcases hop1 with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [solidT]
          · simp [solidT]
        apply ESimK.of_solid hsk hsol
        have ih : EsSim ty _ tp p _ _ _ := chkEs_sim hT hG as xs hxs
        intro d env tenv s s' v hk hr hrun
        cases d with
        | zero => exact (depth0_expr hrun).elim
        | succ d =>
        rcases hop with (⟨hb, hl⟩ | ⟨hop1, hl⟩) | ⟨⟨rfl, rfl⟩, hl⟩
        rotate_right
        -- `rt.nil()`
        · obtain rfl : xs = [] := List.eq_nil_of_length_eq_zero hl
          have has : as = [] := by cases as <;> simp_all [chkEs]
          subst has
          obtain ⟨vs, s1, hm, h3⟩ := ir_prim_inv (by decide) (by decide) hrun
          simp only [List.mapM_nil] at hm
          obtain ⟨rfl, rfl⟩ := runM_pure_ok hm
          obtain ⟨rfl, -⟩ := arms_list_nil h3
          exact ⟨2, _, by simp [evalE, evalEs, rtCall], Rep.list RepL.nil⟩
        · rw [rtPrim_eq] at hb
          have hns := rtOf_not_bool hb
          obtain ⟨vs, s1, hm, h3⟩ := ir_prim_inv hns.1 hns.2 hrun
          obtain ⟨n, tvs, hes, hrv⟩ := ih _ _ _ _ _ _ (hk.mono (Nat.le_succ _)) hr hm
          obtain ⟨x1, x2, rfl⟩ : ∃ a b, xs = [a, b] := by
            match xs, hl with
            | [a, b], _ => exact ⟨a, b, rfl⟩
          obtain ⟨m, ta, tb, rfl, -, -⟩ := evalEs_inv2 hes
          obtain ⟨va, vb, rfl, hra, hrb⟩ := hrv.inv2
          obtain ⟨tv, hrt, hrv', -⟩ := rt2_sem hb hra hrb h3
          exact ⟨n + 1, tv, by simp [evalE, hes, hrt], hrv'⟩
        · obtain ⟨x1, rfl⟩ : ∃ a, xs = [a] := by
            match xs, hl with
            | [a], _ => exact ⟨a, rfl⟩
          rcases hop1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · obtain ⟨vs, s1, hm, h3⟩ := ir_prim_inv (by decide) (by decide) hrun
            obtain ⟨n, tvs, hes, hrv⟩ := ih _ _ _ _ _ _ (hk.mono (Nat.le_succ _)) hr hm
            obtain ⟨m, a, rfl, ha⟩ := evalEs_inv1 hes
            obtain ⟨w, rfl, hw⟩ := hrv.inv1
            obtain ⟨x, hxv, rfl, -⟩ := arms_int_to_nat h3
            rw [hw.big_of_intV hxv] at hes
            exact ⟨n + 1, _, by simp [evalE, hes, rtCall, Correctness.Runtime.TS.intToNat_correct], Rep.nat _⟩
          · obtain ⟨vs, s1, hm, h3⟩ := ir_prim_inv (by decide) (by decide) hrun
            obtain ⟨n, tvs, hes, hrv⟩ := ih _ _ _ _ _ _ (hk.mono (Nat.le_succ _)) hr hm
            obtain ⟨m, a, rfl, ha⟩ := evalEs_inv1 hes
            obtain ⟨w, rfl, hw⟩ := hrv.inv1
            obtain ⟨x, hxv, rfl, -⟩ := arms_int_nat_abs h3
            rw [hw.big_of_intV hxv] at hes
            exact ⟨n + 1, _, by simp [evalE, hes, rtCall, Correctness.Runtime.TS.intNatAbs_correct], Rep.nat _⟩
      -- an `opq` node
      · rename_i op' xs form hx
        rw [hx]
        rw [Bool.and_eq_true, Bool.or_eq_true] at h
        obtain ⟨h, hor⟩ := h
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
        obtain ⟨⟨rfl, hmem⟩, hlen⟩ := h
        have hop := opqPrims_opq hmem
        rcases hor with hAB | hC
        rotate_left
        -- `rt.some(x)`, `rt.none()`: a tagged option of an IR option
        · simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at hC
          obtain ⟨⟨rfl, hop2⟩, hxs⟩ := hC
          have ih : EsSim ty _ tp p _ _ _ := chkEs_sim hT hG as xs hxs
          intro d env tenv s s' v hk hr hrun
          cases d with
          | zero => exact (depth0_expr hrun).elim
          | succ d =>
            have hb := opq_eager hop
            rw [evalExprD_prim_gen hb.1 hb.2] at hrun
            obtain ⟨vs, s1, hm, h2⟩ := runM_bind_inv _ _ _ _ _ _ hrun
            obtain ⟨n, tvs, hes, hrep⟩ := ih _ _ _ _ _ _ (hk.mono (Nat.le_succ _)) hr hm
            have hvl : vs.length = opArity op := by
              rw [mapM_eval_length hm, ← opqArity_eq]; simpa using hlen
            obtain ⟨tv, hhost, hrt⟩ := hostGood_opq ty hop _ p s1 s' vs tvs v hvl hrep h2
            exact ⟨n + 1, tv, by simp [evalE, hes, hhost], RepK.of hrt (hostOf_optKind hop2 hhost)
              (prim_optKind hop2 hvl h2)⟩
        rw [Bool.or_eq_true] at hAB
        rcases hAB with hA | hB
        rotate_left
        -- a sequence kind: the operands' kinds give the node's (`opqSeqArgs`)
        · split at hB
          · rename_i ks hks
            have ih : EsSimK ty _ tp p _ _ _ _ := chkEsK_sim hT hG ks as xs hB
            intro d env tenv s s' v hk hr hrun
            cases d with
            | zero => exact (depth0_expr hrun).elim
            | succ d =>
              have hb := opq_eager hop
              rw [evalExprD_prim_gen hb.1 hb.2] at hrun
              obtain ⟨vs, s1, hm, h2⟩ := runM_bind_inv _ _ _ _ _ _ hrun
              obtain ⟨n, tvs, hes, hrep⟩ := ih _ _ _ _ _ _ (hk.mono (Nat.le_succ _)) hr hm
              have hvl : vs.length = opArity op := by
                rw [mapM_eval_length hm, ← opqArity_eq]; simpa using hlen
              obtain ⟨tv, hhost, hrt⟩ := hostGood_opq ty hop _ p s1 s' vs tvs v hvl hrep.rep h2
              exact ⟨n + 1, tv, by simp [evalE, hes, hhost], RepK.of hrt (hostOf_seqKind hks hrep hhost)
                (prim_seqKind hks hrep hvl h2 hhost hrt)⟩
          · cases hB
        rw [Bool.and_eq_true] at hA
        obtain ⟨hk0, hxs⟩ := hA
        refine ESimK.of_opq hk0 ?_ rfl
        have ih : EsSim ty _ tp p _ _ _ := chkEs_sim hT hG as xs hxs
        intro d env tenv s s' v hk hr hrun
        cases d with
        | zero => exact (depth0_expr hrun).elim
        | succ d =>
          have hb := opq_eager hop
          rw [evalExprD_prim_gen hb.1 hb.2] at hrun
          obtain ⟨vs, s1, hm, h2⟩ := runM_bind_inv _ _ _ _ _ _ hrun
          obtain ⟨n, tvs, hes, hrep⟩ := ih _ _ _ _ _ _ (hk.mono (Nat.le_succ _)) hr hm
          have hvl : vs.length = opArity op := by
            rw [mapM_eval_length hm, ← opqArity_eq]; simpa using hlen
          obtain ⟨tv, hhost, hrt⟩ := hostGood_opq ty hop _ p s1 s' vs tvs v hvl hrep h2
          exact ⟨n + 1, tv, by simp [evalE, hes, hhost], hrt⟩
      -- `p[0]`, `p[1]`
      · rename_i x i hx
        rw [hx]
        rw [Bool.and_eq_true] at h
        obtain ⟨hk0, h⟩ := h
        apply ESimK.of_any hk0
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
        obtain ⟨hop, hxs⟩ := h
        have ih : EsSim ty _ tp p _ _ _ := chkEs_sim hT hG as [x] hxs
        intro d env tenv s s' v hk hr hrun
        cases d with
        | zero => exact (depth0_expr hrun).elim
        | succ d =>
        have hi : ∀ k, isNum k i = true → i = .num k := by
          intro k hk'; unfold isNum at hk'; split at hk' <;> simp_all
        rcases hop with ⟨rfl, h0⟩ | ⟨rfl, h1⟩
        · obtain ⟨vs, s1, hm, h3⟩ := ir_prim_inv (by decide) (by decide) hrun
          obtain ⟨n, tvs, hes, hrv⟩ := ih _ _ _ _ _ _ (hk.mono (Nat.le_succ _)) hr hm
          obtain ⟨m, a, rfl, ha⟩ := evalEs_inv1 hes
          obtain ⟨w, rfl, hw⟩ := hrv.inv1
          obtain ⟨x1, y1, rfl, rfl, -⟩ := arms_prod_fst h3
          rw [hi 0 h0]
          cases hw with
          | prod hx1 hy1 =>
            have ha' := evalE_mono (Nat.le_succ m) ha
            refine ⟨m + 2, _, ?_, hx1⟩
            show (do let r ← evalE tp (m + 1) tenv x
                     let i ← evalE tp (m + 1) tenv (.num 0)
                     indexOf r i) = _
            rw [ha']
            simp [evalE, indexOf]
        · obtain ⟨vs, s1, hm, h3⟩ := ir_prim_inv (by decide) (by decide) hrun
          obtain ⟨n, tvs, hes, hrv⟩ := ih _ _ _ _ _ _ (hk.mono (Nat.le_succ _)) hr hm
          obtain ⟨m, a, rfl, ha⟩ := evalEs_inv1 hes
          obtain ⟨w, rfl, hw⟩ := hrv.inv1
          obtain ⟨x1, y1, rfl, rfl, -⟩ := arms_prod_snd h3
          rw [hi 1 h1]
          cases hw with
          | prod hx1 hy1 =>
            have ha' := evalE_mono (Nat.le_succ m) ha
            refine ⟨m + 2, _, ?_, hy1⟩
            show (do let r ← evalE tp (m + 1) tenv x
                     let i ← evalE tp (m + 1) tenv (.num 1)
                     indexOf r i) = _
            rw [ha']
            simp [evalE, indexOf]
      -- `[]`
      · rename_i hx
        rw [hx]
        rw [Bool.and_eq_true] at h
        obtain ⟨hsk, h⟩ := h
        refine ESimK.of_solid_or (k' := .jarr) hsk (fun _ n _ he => ?_) (fun _ => trivial) rfl ?_
        · cases n <;> simp only [evalE, Option.bind_eq_bind] at he
          · cases he
          · obtain ⟨_, -, he⟩ := Option.bind_eq_some_iff.mp he
            cases he; exact ⟨_, rfl⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨hop, hxs⟩ := h
        have has : as = [] := by cases as <;> simp_all [chkEs]
        subst has
        intro d env tenv s s' v hk hr hrun
        cases d with
        | zero => exact (depth0_expr hrun).elim
        | succ d =>
        have hnb : op ≠ .bool_and ∧ op ≠ .bool_or := by rcases hop with rfl | rfl <;> decide
        obtain ⟨vs, s1, hm, h3⟩ := ir_prim_inv hnb.1 hnb.2 hrun
        simp only [List.mapM_nil] at hm
        obtain ⟨rfl, rfl⟩ := runM_pure_ok hm
        subst hop
        obtain ⟨rfl, -⟩ := arms_array_empty h3
        exact ⟨2, .arr [], by simp [evalE, evalEs], Rep.array (by simpa using RepL.nil)⟩
      -- `[a, b] as const`
      · rename_i x y hx
        rw [hx]
        rw [Bool.and_eq_true] at h
        obtain ⟨hsk, h⟩ := h
        apply ESimK.of_solid hsk rfl
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨rfl, hxs⟩ := h
        have ih : EsSim ty _ tp p _ _ _ := chkEs_sim hT hG as [x, y] hxs
        intro d env tenv s s' v hk hr hrun
        cases d with
        | zero => exact (depth0_expr hrun).elim
        | succ d =>
        obtain ⟨vs, s1, hm, h3⟩ := ir_prim_inv (by decide) (by decide) hrun
        obtain ⟨n, tvs, hes, hrv⟩ := ih _ _ _ _ _ _ (hk.mono (Nat.le_succ _)) hr hm
        obtain ⟨m, ta, tb, rfl, -, -⟩ := evalEs_inv2 hes
        obtain ⟨va, vb, rfl, hra, hrb⟩ := hrv.inv2
        obtain ⟨rfl, -⟩ := arms_prod_mk h3
        exact ⟨n + 2, .arr [ta, tb], by simp [evalE, hes], Rep.prod hra hrb⟩
      -- `{ ok: x }`, `{ error: x }`
      · rename_i k x hx
        rw [hx]
        rw [Bool.and_eq_true] at h
        obtain ⟨hsk, h⟩ := h
        apply ESimK.of_solid hsk rfl
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
        obtain ⟨hop, hxs⟩ := h
        have ih : EsSim ty _ tp p _ _ _ := chkEs_sim hT hG as [x] hxs
        intro d env tenv s s' v hk hr hrun
        cases d with
        | zero => exact (depth0_expr hrun).elim
        | succ d =>
        have hnb : op ≠ .bool_and ∧ op ≠ .bool_or := by rcases hop with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
        obtain ⟨vs, s1, hm, h3⟩ := ir_prim_inv hnb.1 hnb.2 hrun
        obtain ⟨n, tvs, hes, hrv⟩ := ih _ _ _ _ _ _ (hk.mono (Nat.le_succ _)) hr hm
        obtain ⟨m, a, rfl, ha⟩ := evalEs_inv1 hes
        obtain ⟨w, rfl, hw⟩ := hrv.inv1
        rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · obtain ⟨rfl, -⟩ := arms_except_ok h3
          exact ⟨m + 1, _, by simp [evalE, ha], Rep.exOk hw⟩
        · obtain ⟨rfl, -⟩ := arms_except_error h3
          exact ⟨m + 1, _, by simp [evalE, ha], Rep.exErr hw⟩
      -- a runtime function with an arrow written in place (`Hof.lean`)
      · rename_i f ps us rt body targs hx
        rw [hx]
        split at h
        · rename_i x tx r b xs x' t1 txs
          simp only [Bool.and_eq_true, Bool.or_eq_true] at h
          obtain ⟨⟨⟨⟨hus, hxx⟩, hxk⟩, htx⟩, h⟩ := h
          simp only [beq_iff_eq] at hus hxx hxk
          subst hus hxx
          rcases h with ((((h | h) | h) | h) | h) <;>
            obtain ⟨⟨⟨⟨⟨hop, hf⟩, hr⟩, hk⟩, hxs⟩, hb⟩ := h <;>
            simp only [decide_eq_true_eq] at hop <;> simp only [beq_iff_eq] at hf <;> subst hop hf
          · exact ESimK.list_map hxk htx hr hk (chkE_sim hT hG .lst xs txs hxs)
              (chkE_sim (cx := { cx with kind := fun n => if n == x then .any else cx.kind n }) hT hG _ b body hb)
          · exact ESimK.list_filter hxk htx hr hk (chkE_sim hT hG .lst xs txs hxs)
              (chkE_sim (cx := { cx with kind := fun n => if n == x then .any else cx.kind n }) hT hG _ b body hb)
          · exact ESimK.list_find hxk htx hr hk (chkE_sim hT hG .lst xs txs hxs)
              (chkE_sim (cx := { cx with kind := fun n => if n == x then .any else cx.kind n }) hT hG _ b body hb)
          · exact ESimK.list_filter_map hxk htx hr hk (chkE_sim hT hG .lst xs txs hxs)
              (chkE_sim (cx := { cx with kind := fun n => if n == x then .any else cx.kind n }) hT hG _ b body hb)
          · exact ESimK.option_map hxk htx hr hk (chkE_sim hT hG .opt xs txs hxs)
              (chkE_sim (cx := { cx with kind := fun n => if n == x then .any else cx.kind n }) hT hG _ b body hb)
        · rename_i xs x tx r b x' t1 txs _
          simp only [Bool.and_eq_true] at h
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨hus, hxx⟩, hxk⟩, htx⟩, hr⟩, hk⟩, hxs⟩, hb⟩, hop⟩ := h
          simp only [beq_iff_eq] at hus hxx hxk
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hop
          subst hus hxx
          exact ESimK.list_all_any hop hxk htx hr hk (chkE_sim hT hG .lst xs txs hxs)
            (chkE_sim (cx := { cx with kind := fun n => if n == x then .any else cx.kind n }) hT hG _ b body hb)
        · rename_i a ta x tx r b init xs a' t1 x' t2 tinit txs
          simp only [Bool.and_eq_true] at h
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hop, hf⟩, hus⟩, haa⟩, hxx⟩, hax⟩, hak⟩, hxk⟩, htx⟩, hta⟩, hr⟩, hk⟩, hi⟩, hxs⟩, hb⟩ := h
          simp only [decide_eq_true_eq] at hop
          simp only [beq_iff_eq] at hf hus haa hxx hak hxk
          simp only [bne_iff_ne, ne_eq] at hax
          subst hop hf hus haa hxx
          exact ESimK.list_foldl hak hxk hax htx hta hr hk (chkE_sim hT hG _ init tinit hi)
            (chkE_sim hT hG .lst xs txs hxs)
            (chkE_sim (cx := { cx with kind := fun n => if n == x then .any else if n == a then tyKind ta else cx.kind n })
              hT hG _ b body hb)
        · cases h
      -- `xs[Number(i)]!`
      · rename_i xs i hx
        rw [hx]
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
        obtain ⟨⟨rfl, rfl⟩, hxs⟩ := h
        obtain ⟨a1, a2, rfl⟩ : ∃ a b, as = [a, b] := by
          match as, hxs with
          | [a, b], _ => exact ⟨a, b, rfl⟩
          | [], h => simp [chkEsK] at h
          | [_], h => simp [chkEsK] at h
          | _ :: _ :: _ :: _, h => simp [chkEsK] at h
        exact ESimK.array_get (chkEsK_sim hT hG [.jarr, .any] [a1, a2] [xs, i] hxs)
      -- `0n`
      · rename_i n hx
        rw [hx]
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.isEmpty_iff] at h
        obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hk0⟩ := h
        exact ESimK.index_zero hk0
      · cases h
  | _, .apply .., _, h | _, .lambda .., _, h => by simp [chkE] at h
termination_by _ e _ _ => sizeOf e

theorem chkEs_sim {cx : CCx} (hT : cx.types = ty) (hG : SigOk p cx) :
    ∀ (es : List Expr) (ts : List TExpr), chkEs cx ts es = true →
      EsSim ty cx.kind tp p (fun f => cx.ok f = true) es ts
  | [], [], _ => by
    intro d env tenv s s' vs hk hr h
    simp only [List.mapM_nil] at h
    obtain ⟨rfl, rfl⟩ := runM_pure_ok h
    exact ⟨1, [], rfl, RepL.nil⟩
  | e :: es, t :: ts, h => by
    simp only [chkEs, Bool.and_eq_true] at h
    have ih1 : ESim ty _ tp p _ _ _ := (chkE_sim hT hG .any e t h.1).rep
    have ih2 : EsSim ty _ tp p _ _ _ := chkEs_sim hT hG es ts h.2
    intro d env tenv s s' vs hk hr hrun
    simp only [List.mapM_cons] at hrun
    obtain ⟨va, s1, hva, h2⟩ := runM_bind_inv _ _ _ _ _ _ hrun
    obtain ⟨rest, s2, hrest, h3⟩ := runM_bind_inv _ _ _ _ _ _ h2
    obtain ⟨rfl, rfl⟩ := runM_pure_ok h3
    obtain ⟨n1, tv, he1, hrv⟩ := ih1 _ _ _ _ _ _ hk hr hva
    obtain ⟨n2, tvs, hes, hrs⟩ := ih2 _ _ _ _ _ _ hk hr hrest
    have a1 := evalE_mono (Nat.le_max_left n1 n2) he1
    have a2 := evalEs_mono (Nat.le_max_right n1 n2) hes
    refine ⟨max n1 n2 + 1, tv :: tvs, ?_, RepL.cons hrv hrs⟩
    simp [evalEs, a1, a2]
  | [], _ :: _, h | _ :: _, [], h => by simp [chkEs] at h
termination_by es _ _ => sizeOf es

theorem chkEsK_sim {cx : CCx} (hT : cx.types = ty) (hG : SigOk p cx) :
    ∀ (ks : List Kind) (es : List Expr) (ts : List TExpr), chkEsK cx ks ts es = true →
      EsSimK ty cx.kind tp p (fun f => cx.ok f = true) ks es ts
  | [], [], [], _ => by
    intro d env tenv s s' vs hk hr h
    simp only [List.mapM_nil] at h
    obtain ⟨rfl, rfl⟩ := runM_pure_ok h
    exact ⟨1, [], rfl, RepKL.nil⟩
  | k :: ks, e :: es, t :: ts, h => by
    simp only [chkEsK, Bool.and_eq_true] at h
    have ih1 : ESimK ty _ tp p _ _ _ _ := chkE_sim hT hG k e t h.1
    have ih2 : EsSimK ty _ tp p _ _ _ _ := chkEsK_sim hT hG ks es ts h.2
    intro d env tenv s s' vs hk hr hrun
    simp only [List.mapM_cons] at hrun
    obtain ⟨va, s1, hva, h2⟩ := runM_bind_inv _ _ _ _ _ _ hrun
    obtain ⟨rest, s2, hrest, h3⟩ := runM_bind_inv _ _ _ _ _ _ h2
    obtain ⟨rfl, rfl⟩ := runM_pure_ok h3
    obtain ⟨n1, tv, he1, hrv⟩ := ih1 _ _ _ _ _ _ hk hr hva
    obtain ⟨n2, tvs, hes, hrs⟩ := ih2 _ _ _ _ _ _ hk hr hrest
    have a1 := evalE_mono (Nat.le_max_left n1 n2) he1
    have a2 := evalEs_mono (Nat.le_max_right n1 n2) hes
    refine ⟨max n1 n2 + 1, tv :: tvs, ?_, RepKL.cons hrv hrs⟩
    simp [evalEs, a1, a2]
  | [], [], _ :: _, h | [], _ :: _, _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by
    simp [chkEsK] at h
termination_by _ es _ _ => sizeOf es

theorem chkFs_sim {cx : CCx} (hT : cx.types = ty) (hG : SigOk p cx) :
    ∀ (fs : List (String × Expr)) (ps : List (String × TExpr)), chkFs cx ps fs = true →
      FsSim ty cx.kind tp p (fun f => cx.ok f = true) fs ps
  | [], [], _ => by
    intro d env tenv s s' vs hk hr h
    simp only [List.mapM_nil] at h
    obtain ⟨rfl, rfl⟩ := runM_pure_ok h
    exact ⟨1, [], rfl, RepF.nil⟩
  | (m, e) :: fs, (n, t) :: ps, h => by
    simp only [chkFs, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
    obtain ⟨⟨⟨rfl, hnt⟩, he⟩, hfs⟩ := h
    have ih1 : ESimK ty _ tp p _ _ _ _ := chkE_sim hT hG _ e t he
    have ih2 : FsSim ty _ tp p _ _ _ := chkFs_sim hT hG fs ps hfs
    intro d env tenv s s' vs hk hr hrun
    simp only [List.mapM_cons] at hrun
    obtain ⟨a, s1, ha, h2⟩ := runM_bind_inv _ _ _ _ _ _ hrun
    obtain ⟨v, s2, hv, ha'⟩ := runM_bind_inv _ _ _ _ _ _ ha
    obtain ⟨rfl, rfl⟩ := runM_pure_ok ha'
    obtain ⟨rest, s3, hrest, h3⟩ := runM_bind_inv _ _ _ _ _ _ h2
    obtain ⟨rfl, rfl⟩ := runM_pure_ok h3
    obtain ⟨n1, tv, he1, hrv⟩ := ih1 _ _ _ _ _ _ hk hr hv
    obtain ⟨n2, tfs, hps, hrf⟩ := ih2 _ _ _ _ _ _ hk hr hrest
    have a1 := evalE_mono (Nat.le_max_left n1 n2) he1
    have a2 := evalProps_mono (Nat.le_max_right n1 n2) hps
    obtain ⟨hrv, hkv, hvv⟩ := hrv
    rw [hT] at hkv hvv
    refine ⟨max n1 n2 + 1, _, ?_, RepF.cons hnt hrv hkv hvv hrf⟩
    simp [evalProps, a1, a2]
  | [], _ :: _, h | _ :: _, [], h => by simp [chkFs] at h
termination_by fs _ _ => sizeOf fs
end
set_option maxHeartbeats 200000

/-! ## Statements -/

/-- A simultaneous assignment: the names are the IR's, the values simulated in order. -/
theorem chkAs_sim {cx : CCx} (hT : cx.types = ty) (hG : SigOk p cx) :
    ∀ (ts : List (String × Expr)) (ns : List String) (vs : List TExpr), chkAs cx ns vs ts = true →
      ns = ts.map (·.1) ∧
      ∀ (d : Nat) (env : Eval.Env) (tenv : Env) (s s' : EvalState) (ws : List (String × Val)),
        CallsOK ty tp p (fun f => cx.ok f = true) d → REnvK ty cx.kind env tenv →
        runM (ts.mapM fun q => do pure (q.1, ← evalExprD d env q.2) : EvalM (List (String × Val))) p s
          = .ok (ws, s') →
        ∃ n tvs, evalEs tp n tenv vs = some tvs ∧
          RepKL ty (ws.map fun q => cx.kind q.1) (ws.map (·.2)) tvs
  | [], [], [], _ => by
    refine ⟨rfl, ?_⟩
    intro d env tenv s s' ws hk hr h
    simp only [List.mapM_nil] at h
    obtain ⟨rfl, rfl⟩ := runM_pure_ok h
    exact ⟨1, [], rfl, RepKL.nil⟩
  | (m, e) :: ts, n :: ns, v :: vs, h => by
    simp only [chkAs, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, he⟩, hrest⟩ := h
    have ih1 : ESimK ty _ tp p _ _ _ _ := chkE_sim hT hG _ e v he
    obtain ⟨hns, ih2⟩ := chkAs_sim hT hG ts ns vs hrest
    refine ⟨by simp [hns], ?_⟩
    intro d env tenv s s' ws hk hr hrun
    simp only [List.mapM_cons] at hrun
    obtain ⟨a, s1, ha, h2⟩ := runM_bind_inv _ _ _ _ _ _ hrun
    obtain ⟨w, s2, hw, ha'⟩ := runM_bind_inv _ _ _ _ _ _ ha
    obtain ⟨rfl, rfl⟩ := runM_pure_ok ha'
    obtain ⟨rest, s3, hrest, h3⟩ := runM_bind_inv _ _ _ _ _ _ h2
    obtain ⟨rfl, rfl⟩ := runM_pure_ok h3
    obtain ⟨n1, tv, he1, hrv⟩ := ih1 _ _ _ _ _ _ hk hr hw
    obtain ⟨n2, tvs, hes, hrs⟩ := ih2 _ _ _ _ _ _ hk hr hrest
    have a1 := evalE_mono (Nat.le_max_left n1 n2) he1
    have a2 := evalEs_mono (Nat.le_max_right n1 n2) hes
    exact ⟨max n1 n2 + 1, tv :: tvs, by simp [evalEs, a1, a2], RepKL.cons hrv hrs⟩
  | [], _ :: _, _, h | [], [], _ :: _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by
    simp [chkAs] at h

theorem assign_core {cx : CCx} (hT : cx.types = ty) (hG : SigOk p cx) {ts : List (String × Expr)}
    {ns : List String} {vs : List TExpr} (h : chkAs cx ns vs ts = true)
    {d : Nat} {env : Eval.Env} {tenv : Env} {s s' : EvalState} {fl : Eval.Flow}
    (hk : CallsOK ty tp p (fun f => cx.ok f = true) (d + 1)) (hr : REnvK ty cx.kind env tenv)
    (hrun : runM (execStmtD (d + 1) env (.assign ts)) p s = .ok (fl, s')) :
    ∃ n tvs env' tenv', evalEs tp n tenv vs = some tvs ∧ ns.length = tvs.length ∧
      (ns.zip tvs).foldlM (fun env (q : String × TVal) => setVar env q.1 q.2) tenv = some tenv' ∧
      REnvK ty cx.kind env' tenv' ∧ fl = .next env' := by
  obtain ⟨hns, hsim⟩ := chkAs_sim hT hG ts ns vs h
  obtain ⟨ws, env', s0, s1, hmap, hfold, rfl⟩ := ir_assign_inv hrun
  obtain ⟨n1, tvs, hes, hrv⟩ := hsim _ _ _ _ _ _ (hk.mono (Nat.le_succ _)) hr hmap
  have hnames : ws.map (·.1) = ns := by rw [mapM_fst ts hmap, hns]
  obtain ⟨tenv', hfold', hr'⟩ := assign_fold ws tvs hrv hr hfold
  rw [hnames] at hfold'
  refine ⟨n1, tvs, env', tenv', hes, ?_, hfold', hr', rfl⟩
  rw [← hnames]
  simpa using hrv.length_eq.2

/-- An `if` whose condition the tree simulates. -/
theorem sim_if_tree {c : Expr} {tc : TExpr} (hc : ESim ty Γ tp p ok c tc) {t e : List Stmt}
    {tt : List TStmt} {te : TElse} (hth : ScopedSim ty Γ r tp p ok t tt) (hel : ElseSim ty Γ r tp p ok e te) :
    StmtSim ty Γ r tp p ok (.if_ c t e) [.ifS tc tt te] := by
  refine StmtSim.single ?_
  intro d env tenv s s' fl hk hr h
  cases d with
  | zero => exact (runM_failWith_ne (by simpa [execStmtD, depthExhausted] using h)).elim
  | succ d =>
  obtain ⟨b, s0, s1, hcv, hbr⟩ := ir_if_inv h
  obtain ⟨n1, tv, hev, hrep⟩ := hc _ _ _ _ _ _ (hk.mono (Nat.le_succ _)) hr hcv
  have hb := hrep.inv_bool
  subst hb
  cases b
  · obtain ⟨n2, tfl, hbo, hrf⟩ := hel (hk.mono (Nat.le_succ _)) hr (by simpa using hbr)
    have hev2 := evalE_mono (Nat.le_max_left n1 n2) hev
    have hse := execElse_mono (Nat.le_max_right n1 n2) hbo
    exact ⟨max n1 n2 + 1, tfl, by simp [execStmt, hev2, hse], hrf⟩
  · obtain ⟨n2, tfl, hbo, hrf⟩ := hth (hk.mono (Nat.le_succ _)) hr (by simpa using hbr)
    have hev2 := evalE_mono (Nat.le_max_left n1 n2) hev
    have hse := scopedB_mono (Nat.le_max_right n1 n2) hbo
    exact ⟨max n1 n2 + 1, tfl, by simp [execStmt, hev2, hse], hrf⟩

/-- The negated shape `if (!(c)) { e }`, the then-branch writing nothing. -/
theorem sim_if_not_tree {c : Expr} {x : TExpr} (hc : ESim ty Γ tp p ok c x) {t e : List Stmt}
    {ee : List TStmt} (hth : ElseSim ty Γ r tp p ok t .none) (hel : ScopedSim ty Γ r tp p ok e ee) :
    StmtSim ty Γ r tp p ok (.if_ c t e) [.ifS (.un .not (.paren x)) ee .none] := by
  refine StmtSim.single ?_
  intro d env tenv s s' fl hk hr h
  cases d with
  | zero => exact (runM_failWith_ne (by simpa [execStmtD, depthExhausted] using h)).elim
  | succ d =>
  obtain ⟨b, s0, s1, hcv, hbr⟩ := ir_if_inv h
  obtain ⟨n1, tv, hev, hrep⟩ := hc _ _ _ _ _ _ (hk.mono (Nat.le_succ _)) hr hcv
  have hb := hrep.inv_bool
  subst hb
  cases b
  · obtain ⟨n2, tfl, hbo, hrf⟩ := hel (hk.mono (Nat.le_succ _)) hr (by simpa using hbr)
    have hev2 : evalE tp (max n1 n2 + 2) tenv (.un .not (.paren x)) = some (.bool true) := by
      have := evalE_mono (Nat.le_max_left n1 n2) hev
      simp [evalE, this, unOp]
    have hse := scopedB_mono (Nat.le_trans (Nat.le_max_right n1 n2) (Nat.le_add_right _ 2)) hbo
    exact ⟨max n1 n2 + 2 + 1, tfl, by simp [execStmt, hev2, hse], hrf⟩
  · obtain ⟨n2, tfl, hbo, hrf⟩ := hth (hk.mono (Nat.le_succ _)) hr (by simpa using hbr)
    have hev2 : evalE tp (max n1 n2 + 2) tenv (.un .not (.paren x)) = some (.bool false) := by
      have := evalE_mono (Nat.le_max_left n1 n2) hev
      simp [evalE, this, unOp]
    have hse := execElse_mono (Nat.le_trans (Nat.le_max_right n1 n2) (Nat.le_add_right _ 2)) hbo
    exact ⟨max n1 n2 + 2 + 1, tfl, by simp [execStmt, hev2, hse], hrf⟩

theorem isBind_eq {x f l : String} {u : Bool} {s : TStmt} (h : isBind x f l u s = true) :
    s = .const l u none (.member (.id x) f) := by
  unfold isBind at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h
    rfl
  · cases h

theorem bindsOk_eq {x : String} {b : List Stmt} :
    ∀ (bs : List (String × String)) (pre : List TStmt), bindsOk x b bs pre = true →
      pre = lowerBinds x b bs
  | [], [], _ => rfl
  | (f, l) :: bs, s :: ss, h => by
    simp only [bindsOk, Bool.and_eq_true] at h
    rw [isBind_eq h.1, bindsOk_eq bs ss h.2]
    simp [lowerBinds]
  | [], _ :: _, h | _ :: _, [], h => by simp [bindsOk] at h

theorem negIf_inv {cx : CCx} {tc : TExpr} {te : TElse} {c : Expr} {t e : List Stmt} {tt : List TStmt}
    (h : (match tc, te with
       | .un .not (.paren x), .none => chkE cx .any x c && chkB cx [] t && chkB cx tt e
       | _, _ => false) = true) :
    ∃ x, tc = .un .not (.paren x) ∧ te = .none ∧ chkE cx .any x c = true ∧ chkB cx [] t = true ∧
      chkB cx tt e = true := by
  split at h
  · simp only [Bool.and_eq_true] at h
    exact ⟨_, rfl, rfl, h.1.1, h.1.2, h.2⟩
  · cases h

theorem disc_eq {d : TypeDecl} {disc : TExpr} {x : String}
    (h : (match d, disc with
         | .enum .., .id z => z == x
         | .union .., .tagOf (.id z) => z == x
         | _, _ => false) = true) : disc = discOf d x := by
  split at h <;> simp_all [discOf]

theorem match_inv {cx : CCx} {sc : Expr} {mty : Ty} {arms : List Arm} {dflt : Option (List Stmt)}
    {s : TStmt} (hs : ¬ ∃ c t1 te, s = .ifS c t1 te) (h : chkS cx s (.match_ sc mty arms dflt) = true) :
    ∃ x n as d cs, sc = .var x ∧ mty = .named n as ∧ dflt = none ∧
      s = .switch (discOf d x) cs (.bad n.toString (.id x)) ∧ cx.types.get? n = some d ∧
      armsOk d x arms = true ∧ armsCoherentC cx.types d arms = true ∧
      (∀ c bs b, Arm.mk c bs b ∈ arms → ∀ q ∈ bs, cx.kind q.2 = .any) ∧
      chkArms cx x d cs arms = true := by
  cases s with
  | ifS c t1 te => exact (hs ⟨_, _, _, rfl⟩).elim
  | switch disc cs dd =>
    obtain ⟨tn, y, rfl⟩ : ∃ tn y, dd = .bad tn (.id y) := by
      cases dd with
      | bad tn e => cases e <;> first | exact ⟨_, _, rfl⟩ | simp [chkS] at h
      | _ => simp [chkS] at h
    simp only [chkS] at h
    · split at h
      · rename_i x n as
        cases hdn : cx.types.get? n with
        | none => rw [hdn] at h; cases h
        | some d =>
          rw [hdn] at h
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, harms⟩, hcoh⟩, hkinds⟩, hdisc⟩, rfl⟩, hy⟩, hcs⟩ := h
          subst y
          rw [disc_eq hdisc]
          refine ⟨x, n, as, d, cs, rfl, rfl, rfl, rfl, hdn, harms, hcoh, ?_, hcs⟩
          intro c bs b hm q hq
          rw [List.all_eq_true] at hkinds
          have := hkinds _ hm
          simp only [List.all_eq_true, beq_iff_eq] at this
          exact this q hq
      · cases h
  | _ => simp [chkS] at h

/-- An arm of each name, if `any` says there is one, is what `find?` finds. -/
theorem any_find_none (nm : String) : ∀ (arms : List Arm),
    arms.any (armIs nm) = true →
    arms.find? (fun | .mk ctor _ _ => ctor == nm) = none → False
  | [], h, _ => by simp at h
  | .mk c bs b :: arms, h, hf => by
    simp only [List.any_cons, Bool.or_eq_true, armIs] at h
    simp only [List.find?_cons] at hf
    by_cases hc : (c == nm) = true
    · simp [hc] at hf
    · simp only [hc, Bool.false_eq_true, false_or] at h
      simp only [hc, Bool.false_eq_true, ite_false] at hf
      exact any_find_none nm arms h hf

/-- The check of a `match` written as an `if` on a list's tag (`listBranches`). -/
theorem match_list_inv {cx : CCx} {sc : Expr} {mty : Ty} {arms : List Arm} {dflt : Option (List Stmt)}
    {c : TExpr} {t1 : List TStmt} {te : TElse}
    (h : chkS cx (.ifS c t1 te) (.match_ sc mty arms dflt) = true) :
    (∃ x et o tn tc, sc = .var x ∧ mty = .list et ∧ c = .bin o (.tagOf (.id x)) (.str "nil") ∧
      listBranches o t1 te = some (tn, tc) ∧ cx.kind x = .lst ∧
      chkListArms cx x tn tc false false arms = true ∧
      (∀ db, dflt = some db →
        (arms.any (armIs "nil") = true ∨ chkB cx tn db = true) ∧
        (arms.any (armIs "cons") = true ∨ chkB cx tc db = true))) ∨
    (∃ x et o tn tc, sc = .var x ∧ mty = .option et ∧ c = .bin o (.tagOf (.id x)) (.str "none") ∧
      listBranches o t1 te = some (tn, tc) ∧ cx.kind x = .opt ∧
      chkOptArms cx x tn tc false false arms = true ∧
      (∀ db, dflt = some db →
        (arms.any (armIs "none") = true ∨ chkB cx tn db = true) ∧
        (arms.any (armIs "some") = true ∨ chkB cx tc db = true))) := by
  rw [chkS.eq_def] at h
  simp only at h
  cases hls : listShape sc mty c with
  | some q =>
    left
    obtain ⟨x, o⟩ := q
    simp only [hls] at h
    obtain ⟨rfl, ⟨et, rfl⟩, rfl⟩ : sc = .var x ∧ (∃ et, mty = .list et) ∧
        c = .bin o (.tagOf (.id x)) (.str "nil") := by
      unfold listShape at hls
      split at hls
      · rename_i x' et o' y
        by_cases hy : y = x'
        · subst hy; simp at hls; obtain ⟨rfl, rfl⟩ := hls; exact ⟨rfl, ⟨et, rfl⟩, rfl⟩
        · simp [hy] at hls
      · cases hls
    cases hlb : listBranches o t1 te with
    | none => cases dflt <;> (simp only [hlb] at h; cases h)
    | some q =>
      obtain ⟨tn, tc⟩ := q
      refine ⟨x, et, o, tn, tc, rfl, rfl, rfl, hlb, ?_⟩
      cases dflt with
      | none =>
        simp only [hlb, Bool.and_eq_true, beq_iff_eq] at h
        exact ⟨h.1, h.2, fun db hdb => by cases hdb⟩
      | some db =>
        simp only [hlb, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
        obtain ⟨⟨⟨hk, hla⟩, hdn⟩, hdc⟩ := h
        exact ⟨hk, hla, fun db' hdb => by cases hdb; exact ⟨hdn, hdc⟩⟩
  | none =>
    right
    simp only [hls] at h
    cases hos : optShape sc mty c with
    | none => simp only [hos] at h; cases h
    | some q =>
      obtain ⟨x, o⟩ := q
      simp only [hos] at h
      obtain ⟨rfl, ⟨et, rfl⟩, rfl⟩ : sc = .var x ∧ (∃ et, mty = .option et) ∧
          c = .bin o (.tagOf (.id x)) (.str "none") := by
        unfold optShape at hos
        split at hos
        · rename_i x' et o' y
          by_cases hy : y = x'
          · subst hy; simp at hos; obtain ⟨rfl, rfl⟩ := hos; exact ⟨rfl, ⟨et, rfl⟩, rfl⟩
          · simp [hy] at hos
        · cases hos
      cases hlb : listBranches o t1 te with
      | none => cases dflt <;> (simp only [hlb] at h; cases h)
      | some q =>
        obtain ⟨tn, tc⟩ := q
        refine ⟨x, et, o, tn, tc, rfl, rfl, rfl, hlb, ?_⟩
        cases dflt with
        | none =>
          simp only [hlb, Bool.and_eq_true, beq_iff_eq] at h
          exact ⟨h.1, h.2, fun db hdb => by cases hdb⟩
        | some db =>
          simp only [hlb, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
          obtain ⟨⟨⟨hk, hla⟩, hdn⟩, hdc⟩ := h
          exact ⟨hk, hla, fun db' hdb => by cases hdb; exact ⟨hdn, hdc⟩⟩

mutual
theorem chkS_sim {cx : CCx} (hT : cx.types = ty) (hG : SigOk p cx) :
    ∀ (st : Stmt) (s : TStmt), chkS cx s st = true →
      StmtSim ty cx.kind cx.ret tp p (fun f => cx.ok f = true) st [s]
  | .let_ n t0 e, s, h => by
    cases s with
    | const m u a v =>
      simp only [chkS, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨rfl, -⟩, hsafe⟩, he⟩ := h
      have ih : ESimK ty _ tp p _ _ _ _ := chkE_sim hT hG _ e v he
      refine StmtSim.single ?_
      intro d env tenv s s' fl hk hr hrun
      cases d with
      | zero => exact (runM_failWith_ne (by simpa [execStmtD, depthExhausted] using hrun)).elim
      | succ d =>
        obtain ⟨w, s0, s2, hv, rfl⟩ := ir_let_inv hrun
        obtain ⟨n1, tv, hen, hrv⟩ := ih _ _ _ _ _ _ (hk.mono (Nat.le_succ _)) hr hv
        exact ⟨n1 + 1, _, by simp [execStmt, hen], RFlowK.next (REnvK.cons (Or.inr (RepK.coerce hsafe hrv)) hr)⟩
    | _ => simp [chkS] at h
  | .var_ n t0 e, s, h => by
    cases s with
    | «letI» m t' v =>
      simp only [chkS, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, hsafe⟩, he⟩ := h
      have ih : ESimK ty _ tp p _ _ _ _ := chkE_sim hT hG _ e v he
      refine StmtSim.single ?_
      intro d env tenv s s' fl hk hr hrun
      cases d with
      | zero => exact (runM_failWith_ne (by simpa [execStmtD, depthExhausted] using hrun)).elim
      | succ d =>
        obtain ⟨w, s0, s2, hv, rfl⟩ := ir_varS_inv hrun
        obtain ⟨n1, tv, hen, hrv⟩ := ih _ _ _ _ _ _ (hk.mono (Nat.le_succ _)) hr hv
        exact ⟨n1 + 1, _, by simp [execStmt, hen], RFlowK.next (REnvK.cons (Or.inr (RepK.coerce hsafe hrv)) hr)⟩
    | _ => simp [chkS] at h
  | .declare n t0, s, h => by
    cases s with
    | letD m t' =>
      simp only [chkS, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
      obtain ⟨rfl, hn⟩ := h
      refine StmtSim.single ?_
      intro d env tenv s s' fl hk hr hrun
      cases d with
      | zero => exact (runM_failWith_ne (by simpa [execStmtD, depthExhausted] using hrun)).elim
      | succ d =>
        simp only [execStmtD] at hrun
        obtain ⟨u, s0, htick, h2⟩ := runM_bind_inv _ _ _ _ _ _ hrun
        obtain ⟨rfl, rfl⟩ := runM_pure_ok h2
        exact ⟨1, _, rfl, RFlowK.next (REnvK.cons (Or.inl ⟨rfl, rfl, hn⟩) hr)⟩
    | _ => simp [chkS] at h
  | .assign ts, s, h => by
    cases s with
    | assign m v =>
      simp only [chkS] at h
      refine StmtSim.single ?_
      intro d env tenv s s' fl hk hr hrun
      cases d with
      | zero => exact (runM_failWith_ne (by simpa [execStmtD, depthExhausted] using hrun)).elim
      | succ d =>
        obtain ⟨n1, tvs, env', tenv', hes, hlen, hfold, hr', rfl⟩ := assign_core hT hG h hk hr hrun
        obtain ⟨k, a, rfl, hk1⟩ := evalEs_inv1 hes
        simp only [List.zip_cons_cons, List.zip_nil_right, List.foldlM_cons, List.foldlM_nil] at hfold
        cases hset : setVar tenv m a with
        | none => simp [hset] at hfold
        | some t1 =>
          simp only [hset] at hfold
          have hfold' : t1 = tenv' := Option.some.inj hfold
          subst hfold'
          exact ⟨k + 1, _, by simp [execStmt, hk1, hset], RFlowK.next hr'⟩
    | assignMany ns vs =>
      simp only [chkS] at h
      refine StmtSim.single ?_
      intro d env tenv s s' fl hk hr hrun
      cases d with
      | zero => exact (runM_failWith_ne (by simpa [execStmtD, depthExhausted] using hrun)).elim
      | succ d =>
        obtain ⟨n1, tvs, env', tenv', hes, hlen, hfold, hr', rfl⟩ := assign_core hT hG h hk hr hrun
        refine ⟨n1 + 1, _, ?_, RFlowK.next hr'⟩
        simp only [execStmt, hes]
        simp [hlen, hfold]
    | _ => simp [chkS] at h
  | .return_ e, s, h => by
    cases s with
    | ret v =>
      simp only [chkS] at h
      have ih : ESimK ty _ tp p _ _ _ _ := chkE_sim hT hG _ e v h
      refine StmtSim.single ?_
      intro d env tenv s s' fl hk hr hrun
      cases d with
      | zero => exact (runM_failWith_ne (by simpa [execStmtD, depthExhausted] using hrun)).elim
      | succ d =>
        obtain ⟨w, s1, hv, rfl⟩ := ir_return_inv hrun
        obtain ⟨n1, tv, hen, hrv⟩ := ih _ _ _ _ _ _ (hk.mono (Nat.le_succ _)) hr hv
        exact ⟨n1 + 1, .ret tv, by simp [execStmt, hen], RFlowK.ret hrv⟩
    | _ => simp [chkS] at h
  | .unreachable_, s, h => by
    refine StmtSim.single ?_
    intro d env tenv s s' fl hk hr hrun
    cases d with
    | zero => exact (runM_failWith_ne (by simpa [execStmtD, depthExhausted] using hrun)).elim
    | succ d => exact (runM_failWith_ne (by simpa [execStmtD] using hrun)).elim
  | .continue_, s, h => by
    cases s with
    | cont => exact sim_continue
    | _ => simp [chkS] at h
  | .loop b, s, h => by
    cases s with
    | loop tb =>
      simp only [chkS] at h
      exact sim_loop (BlockSim.scoped (chkB_sim hT hG b tb h))
    | _ => simp [chkS] at h
  | .if_ c t e, s, h => by
    cases s with
    | ifS tc tt te =>
      simp only [chkS, Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ⟨⟨hc, ht⟩, he⟩ | h2
      · have ihc : ESim ty _ tp p _ _ _ := (chkE_sim hT hG .any c tc hc).rep
        have iht : BlockSim ty _ _ tp p _ t tt := chkB_sim hT hG t tt ht
        cases te with
        | none => exact sim_if_tree ihc (BlockSim.scoped iht) (BlockSim.nil_else (chkB_sim hT hG e [] he))
        | blk b => exact sim_if_tree ihc (BlockSim.scoped iht) (BlockSim.elseBlk (chkB_sim hT hG e b he))
        | elif c2 t2 e2 => exact sim_if_tree ihc (BlockSim.scoped iht) (BlockSim.elif (chkB_sim hT hG e _ he))
      · obtain ⟨x, rfl, rfl, hc, ht, he⟩ := negIf_inv h2
        have ihc : ESim ty _ tp p _ _ _ := (chkE_sim hT hG .any c x hc).rep
        exact sim_if_not_tree ihc (BlockSim.nil_else (chkB_sim hT hG t [] ht))
          (BlockSim.scoped (chkB_sim hT hG e tt he))
    | _ => simp [chkS] at h
  | .match_ sc mty arms dflt, s, h => by
    by_cases hif : ∃ c t1 te, s = .ifS c t1 te
    · -- a list: an `if` on its tag
      obtain ⟨c, t1, te, rfl⟩ := hif
      rcases match_list_inv h with
        ⟨x, et, o, tn, tc, rfl, rfl, rfl, hlb, hkx, hla, hdf⟩ | ⟨x, et, o, tn, tc, rfl, rfl, rfl, hlb, hkx, hla, hdf⟩
      rotate_left
      · -- an option: an `if` on its tag
        have hl := chkOptArms_sim hT hG x tn tc arms false false hla
        match dflt, hdf with
        | none, _ =>
          exact sim_opt_match hlb hkx (hl.1 rfl) (hl.2 rfl) (fun _ _ hdb => by cases hdb)
            (fun _ _ hdb => by cases hdb)
        | some db, hdf =>
          have hd := hdf db rfl
          have kN : chkB cx tn db = true → _ := chkB_sim hT hG db tn
          have kS : chkB cx tc db = true → _ := chkB_sim hT hG db tc
          refine sim_opt_match hlb hkx (hl.1 rfl) (hl.2 rfl) ?_ ?_
          · intro b hf hdb
            cases hdb
            rcases hd.1 with hany | hb
            · exact (any_find_none "none" arms hany hf).elim
            · exact kN hb
          · intro b hf hdb
            cases hdb
            rcases hd.2 with hany | hb
            · exact (any_find_none "some" arms hany hf).elim
            · exact kS hb
      have hl := chkListArms_sim hT hG x tn tc arms false false hla
      match dflt, hdf with
      | none, _ =>
        exact sim_list_match hlb hkx (hl.1 rfl) (hl.2 rfl) (fun _ _ hdb => by cases hdb)
          (fun _ _ hdb => by cases hdb)
      | some db, hdf =>
        have hd := hdf db rfl
        have kN : chkB cx tn db = true → _ := chkB_sim hT hG db tn
        have kC : chkB cx tc db = true → _ := chkB_sim hT hG db tc
        refine sim_list_match hlb hkx (hl.1 rfl) (hl.2 rfl) ?_ ?_
        · intro b hf hdb
          cases hdb
          rcases hd.1 with hany | hb
          · exact (any_find_none "nil" arms hany hf).elim
          · exact kN hb
        · intro b hf hdb
          cases hdb
          rcases hd.2 with hany | hb
          · exact (any_find_none "cons" arms hany hf).elim
          · exact kC hb
    obtain ⟨x, n, as, d, cs, hsc, hty, hdf, hs, hdn, harms, hcoh, hkinds, hcs⟩ := match_inv hif h
    subst hsc hty hdf hs
    rw [hT] at hdn
    rw [armsCoherentC_eq, hT] at hcoh
    have hcsim : ArmsSim ty _ _ tp p _ x d arms cs := chkArms_sim hT hG x d arms cs hcs
    refine StmtSim.single ?_
    intro D env tenv s s' fl hk hr hrun
    exact sim_match_core hdn harms hcoh hcsim hkinds hk hr hrun

theorem chkB_sim {cx : CCx} (hT : cx.types = ty) (hG : SigOk p cx) :
    ∀ (b : List Stmt) (tb : List TStmt), chkB cx tb b = true →
      BlockSim ty cx.kind cx.ret tp p (fun f => cx.ok f = true) b tb
  | [], tb, h => by
    simp only [chkB, List.isEmpty_iff] at h
    subst h
    exact fun hk hr h => BlockSim.nil hk hr h
  | st :: rest, tb, h => by
    simp only [chkB, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h1 | ⟨h1, h2⟩
    · cases tb with
      | nil => cases h1
      | cons s tb' =>
        simp only [Bool.and_eq_true] at h1
        have : BlockSim ty _ _ tp p _ (st :: rest) ([s] ++ tb') :=
          BlockSim.cons (chkS_sim hT hG st s h1.1) (chkB_sim hT hG rest tb' h1.2)
        simpa using this
    · have : BlockSim ty _ _ tp p _ (st :: rest) ([] ++ tb) :=
        BlockSim.cons (emptyIf_sim hT hG st h1) (chkB_sim hT hG rest tb h2)
      simpa using this

theorem emptyIf_sim {cx : CCx} (hT : cx.types = ty) (hG : SigOk p cx) :
    ∀ (st : Stmt), emptyIf cx st = true → StmtSim ty cx.kind cx.ret tp p (fun f => cx.ok f = true) st []
  | .if_ c t e, h => by
    simp only [emptyIf, Bool.and_eq_true] at h
    have hth : BlockSim ty _ _ tp p _ t [] := chkB_sim hT hG t [] h.1
    have hel : BlockSim ty _ _ tp p _ e [] := chkB_sim hT hG e [] h.2
    intro hk hr hrun
    rename_i d env tenv s s' fl
    cases d with
    | zero => exact (runM_failWith_ne (by simpa [execStmtD, depthExhausted] using hrun)).elim
    | succ d =>
      obtain ⟨b, s0, s1, hcv, hbr⟩ := ir_if_inv hrun
      cases b
      · exact ⟨0, _, execBlock_nil, BlockSim.nil_flow hel (hk.mono (Nat.le_succ _)) hr (by simpa using hbr)⟩
      · exact ⟨0, _, execBlock_nil, BlockSim.nil_flow hth (hk.mono (Nat.le_succ _)) hr (by simpa using hbr)⟩
  | .let_ .., h | .var_ .., h | .declare .., h | .assign .., h | .return_ .., h
  | .unreachable_, h | .continue_, h | .loop .., h | .match_ .., h => by simp [emptyIf] at h

theorem chkListArms_sim {cx : CCx} (hT : cx.types = ty) (hG : SigOk p cx) (x : String)
    (tn tc : List TStmt) :
    ∀ (arms : List Arm) (sN sC : Bool), chkListArms cx x tn tc sN sC arms = true →
      (sN = false → ∀ c bs b, arms.find? (fun | .mk ctor _ _ => ctor == "nil") = some (.mk c bs b) →
        bs = [] ∧ BlockSim ty cx.kind cx.ret tp p (fun f => cx.ok f = true) b tn) ∧
      (sC = false → ∀ c bs b, arms.find? (fun | .mk ctor _ _ => ctor == "cons") = some (.mk c bs b) →
        (∀ q ∈ bs, q.2 ≠ x ∧ (cx.kind q.2 = .any ∨ (q.1 = "tail" ∧ cx.kind q.2 = .lst))) ∧
        ∃ rest, tc = lowerBinds x b bs ++ rest ∧
          BlockSim ty cx.kind cx.ret tp p (fun f => cx.ok f = true) b rest)
  | [], _, _, _ => ⟨fun _ _ _ _ h => by simp at h, fun _ _ _ _ h => by simp at h⟩
  | .mk c bs b :: arms, sN, sC, h => by
    simp only [chkListArms, Bool.and_eq_true] at h
    obtain ⟨hhead, hrest⟩ := h
    have ih := chkListArms_sim hT hG x tn tc arms _ _ hrest
    constructor
    · intro hsN c' bs' b' hf
      subst hsN
      simp only [List.find?_cons] at hf
      by_cases hc : c = "nil"
      · subst hc
        simp only [beq_self_eq_true, ite_true, Option.some.injEq, Arm.mk.injEq] at hf
        obtain ⟨h1, h2, h3⟩ := hf
        subst h1 h2 h3
        simp at hhead
        exact ⟨hhead.1, chkB_sim hT hG b tn hhead.2⟩
      · have hc' : (c == "nil") = false := by simpa using hc
        simp only [hc', Bool.false_eq_true, ite_false] at hf
        exact ih.1 (by simp [hc']) c' bs' b' hf
    · intro hsC c' bs' b' hf
      subst hsC
      simp only [List.find?_cons] at hf
      by_cases hc : c = "cons"
      · subst hc
        simp only [beq_self_eq_true, ite_true, Option.some.injEq, Arm.mk.injEq] at hf
        obtain ⟨h1, h2, h3⟩ := hf
        subst h1 h2 h3
        have hnn : ("cons" == "nil") = false := by decide
        rw [if_neg (by simp [hnn]), if_pos (by simp)] at hhead
        simp only [Bool.and_eq_true] at hhead
        obtain ⟨⟨hall, hpre⟩, hbody⟩ := hhead
        refine ⟨?_, tc.drop bs.length, ?_, chkB_sim hT hG b _ hbody⟩
        · intro q hq
          have := List.all_eq_true.mp hall q hq
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, beq_iff_eq] at this
          exact ⟨this.1, this.2⟩
        · rw [← bindsOk_eq bs _ hpre, List.take_append_drop]
      · have hc' : (c == "cons") = false := by simpa using hc
        simp only [hc', Bool.false_eq_true, ite_false] at hf
        exact ih.2 (by simp [hc']) c' bs' b' hf

theorem chkOptArms_sim {cx : CCx} (hT : cx.types = ty) (hG : SigOk p cx) (x : String)
    (tn tc : List TStmt) :
    ∀ (arms : List Arm) (sN sS : Bool), chkOptArms cx x tn tc sN sS arms = true →
      (sN = false → ∀ c bs b, arms.find? (fun | .mk ctor _ _ => ctor == "none") = some (.mk c bs b) →
        bs = [] ∧ BlockSim ty cx.kind cx.ret tp p (fun f => cx.ok f = true) b tn) ∧
      (sS = false → ∀ c bs b, arms.find? (fun | .mk ctor _ _ => ctor == "some") = some (.mk c bs b) →
        (∀ q ∈ bs, q.2 ≠ x ∧ cx.kind q.2 = .any) ∧
        ∃ rest, tc = lowerBinds x b bs ++ rest ∧
          BlockSim ty cx.kind cx.ret tp p (fun f => cx.ok f = true) b rest)
  | [], _, _, _ => ⟨fun _ _ _ _ h => by simp at h, fun _ _ _ _ h => by simp at h⟩
  | .mk c bs b :: arms, sN, sC, h => by
    simp only [chkOptArms, Bool.and_eq_true] at h
    obtain ⟨hhead, hrest⟩ := h
    have ih := chkOptArms_sim hT hG x tn tc arms _ _ hrest
    constructor
    · intro hsN c' bs' b' hf
      subst hsN
      simp only [List.find?_cons] at hf
      by_cases hc : c = "none"
      · subst hc
        simp only [beq_self_eq_true, ite_true, Option.some.injEq, Arm.mk.injEq] at hf
        obtain ⟨h1, h2, h3⟩ := hf
        subst h1 h2 h3
        simp at hhead
        exact ⟨hhead.1, chkB_sim hT hG b tn hhead.2⟩
      · have hc' : (c == "none") = false := by simpa using hc
        simp only [hc', Bool.false_eq_true, ite_false] at hf
        exact ih.1 (by simp [hc']) c' bs' b' hf
    · intro hsS c' bs' b' hf
      subst hsS
      simp only [List.find?_cons] at hf
      by_cases hc : c = "some"
      · subst hc
        simp only [beq_self_eq_true, ite_true, Option.some.injEq, Arm.mk.injEq] at hf
        obtain ⟨h1, h2, h3⟩ := hf
        subst h1 h2 h3
        have hnn : ("some" == "none") = false := by decide
        rw [if_neg (by simp [hnn]), if_pos (by simp)] at hhead
        simp only [Bool.and_eq_true] at hhead
        obtain ⟨⟨hall, hpre⟩, hbody⟩ := hhead
        refine ⟨?_, tc.drop bs.length, ?_, chkB_sim hT hG b _ hbody⟩
        · intro q hq
          have := List.all_eq_true.mp hall q hq
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, beq_iff_eq] at this
          exact ⟨this.1, this.2⟩
        · rw [← bindsOk_eq bs _ hpre, List.take_append_drop]
      · have hc' : (c == "some") = false := by simpa using hc
        simp only [hc', Bool.false_eq_true, ite_false] at hf
        exact ih.2 (by simp [hc']) c' bs' b' hf

theorem chkArms_sim {cx : CCx} (hT : cx.types = ty) (hG : SigOk p cx) (x : String) (d : TypeDecl) :
    ∀ (arms : List Arm) (cs : List (String × List TStmt)), chkArms cx x d cs arms = true →
      ArmsSim ty cx.kind cx.ret tp p (fun f => cx.ok f = true) x d arms cs
  | [], [], _ => ArmsSim.nil
  | .mk c bs b :: arms, (lab, body) :: cs, h => by
    simp only [chkArms, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, hpre, hbody⟩, hrest⟩ := h
    have hpre' := bindsOk_eq bs _ hpre
    have hsplit : body = lowerBinds x b bs ++ body.drop bs.length := by
      rw [← hpre', List.take_append_drop]
    have hr : ArmsSim ty _ _ tp p _ x d arms cs := chkArms_sim hT hG x d arms cs hrest
    by_cases ht : terminates b = true
    · simp only [ht, ↓reduceIte] at hbody
      have hb : BlockSim ty _ _ tp p _ b _ := chkB_sim hT hG b _ hbody
      have := ArmsSim.cons (c := c) (bs := bs) (x := x) (d := d) hb hr
      simp only [ht, ↓reduceIte, List.append_nil] at this
      rw [hsplit]; exact this
    · simp only [ht, ↓reduceIte, Bool.false_eq_true] at hbody
      simp only [Bool.and_eq_true] at hbody
      obtain ⟨hl, hbody⟩ := hbody
      have hb : BlockSim ty _ _ tp p _ b _ := chkB_sim hT hG b _ hbody
      have := ArmsSim.cons (c := c) (bs := bs) (x := x) (d := d) hb hr
      simp only [ht, ↓reduceIte, Bool.false_eq_true] at this
      have hlast : (body.drop bs.length).dropLast ++ [TStmt.brk] = body.drop bs.length := by
        revert hl
        cases hg : (body.drop bs.length).getLast? with
        | none => intro hl; cases hl
        | some a =>
          intro hl
          cases a <;> try cases hl
          rw [List.getLast?_eq_some_iff] at hg
          obtain ⟨l', hl'⟩ := hg
          rw [hl']; simp
      rw [hsplit]
      rw [List.append_assoc, hlast] at this
      exact this
  | [], _ :: _, h | _ :: _, [], h => by simp [chkArms] at h
end

/-! ## Functions: induction on the call depth -/

/-- The functions `okB` names have trees in `tp` that `chkFn` accepts against their
declarations in `p`, checking calls against `okB` itself, with the callees' kinds `sig`
read from their declarations. -/
def Checked (ty : Types) (tp : TProg) (p : Program) (okB : Name → Bool)
    (sig : Name → Option (List Kind × Kind)) : Prop :=
  ∀ f, okB f = true → ∃ dec tf, p.fns[f]? = some dec ∧ tp.fns[f]? = some tf ∧
    sig f = some (sigOf dec) ∧ chkFn { types := ty, ok := okB, sig := sig } tf dec = true

theorem chkFn_inv {cx : CCx} {tf : TFn} {dec : FnDecl} (h : chkFn cx tf dec = true) :
    tf.decl.params.map (·.1) = dec.params.map (·.1) ∧
      (∀ pt ∈ dec.params, kindsOf cx.types dec pt.1 = paramKindIn dec.body pt.1 pt.2 ∧
        tyKindOk pt.2 (paramKindIn dec.body pt.1 pt.2) = true) ∧
      tyKindOk dec.ret (tyKind dec.ret) = true ∧
      chkB { cx with kind := kindsOf cx.types dec, ret := tyKind dec.ret } tf.body dec.body = true := by
  simp only [chkFn, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨h1, fun pt hpt => by simpa using h2 pt hpt, h3, h4⟩

theorem check_calls {okB : Name → Bool} {sig : Name → Option (List Kind × Kind)}
    (hS : Checked ty tp p okB sig) :
    ∀ d f, okB f = true → CalleeSim ty tp p f d := by
  have hG : ∀ (cx : CCx), cx.ok = okB → cx.sig = sig → SigOk p cx := by
    intro cx hok hsig f dec hf hdec
    rw [hok] at hf
    obtain ⟨dec', tf, hp, -, hs, -⟩ := hS f hf
    rw [hdec] at hp; cases hp
    rw [hsig]; exact hs
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro f hf dec args targs s s' v hdec hr h
    obtain ⟨dec', tf, hp, ht, -, hchk⟩ := hS f hf
    rw [hdec] at hp
    cases hp
    obtain ⟨hnames, hkinds, hret, hbody⟩ := chkFn_inv hchk
    have hk : ∀ D, D ≤ d → CallsOK ty tp p (fun f => okB f = true) D :=
      fun D hD => ⟨fun k hk' f' hf' => ih k (Nat.lt_of_lt_of_le hk' hD) f' hf',
        fun op hop => hostGood_opq ty hop⟩
    cases d with
    | zero => exact (runM_failWith_ne (by simpa [callFnD, depthExhausted] using h)).elim
    | succ d =>
      simp only [callFnD] at h
      obtain ⟨u, s0, htk, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
      by_cases hcnd : (dec.params.length != args.length) = true
      · simp only [hcnd, ↓reduceIte] at h2
        obtain ⟨u2, s1, hc, -⟩ := runM_bind_inv _ _ _ _ _ _ h2
        exact (runM_failWith_ne hc).elim
      have hlen : dec.params.length = args.length := by simpa using hcnd
      simp only [hcnd, ↓reduceIte, Bool.false_eq_true] at h2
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
          have hlenT : targs.length = args.length := hr.length_eq.2.symm
          have henv := renv_params (Γ := kindsOf ty dec) (paramKindIn dec.body) dec.params args targs
            hkinds hr
          let cx' : CCx := { types := ty, ok := okB, sig := sig, kind := kindsOf ty dec, ret := tyKind dec.ret }
          have hbs : BlockSim ty (kindsOf ty dec) (tyKind dec.ret) tp p (fun f => okB f = true)
              dec.body tf.body :=
            chkB_sim (cx := cx') rfl (hG cx' rfl rfl) dec.body tf.body hbody
          obtain ⟨n, tfl, hex, hrf⟩ := hbs (hk d (Nat.le_trans (Nat.le_succ d) (Nat.le_succ _))) henv hb
          cases hrf with
          | @ret _ tv0 hrv =>
            refine ⟨n + 1, tv0, ?_, ?_⟩
            · simp only [callF, ht, hnames]
              have : (dec.params.map (·.1)).length = targs.length := by simp [hlen, hlenT]
              simp [this, hex]
            · rw [hr0]; exact RepK.coerce hret hrv

/-- Link 3 with kinds: arguments of the parameters' kinds give a result of the return
type's kind. -/
theorem ts_call_repK {okB : Name → Bool} {sig : Name → Option (List Kind × Kind)}
    (hS : Checked ty tp p okB sig) {f : Name} (hf : okB f = true) {dec : FnDecl}
    (hp : p.fns[f]? = some dec)
    {args : List Val} {targs : List TVal} (hr : RepKL ty (sigKinds dec) args targs) {fuel : Nat}
    {v : Val} (h : evalCall p f args fuel = .ok v) :
    ∃ n tv, tsCall tp n f targs = some tv ∧ RepK ty (tyKind dec.ret) v tv := by
  unfold evalCall at h
  rw [hp] at h
  dsimp only at h
  cases hres : ((callFnD (depthBound p fuel) dec args).run p).run { fuel := fuel } with
  | error e => rw [hres] at h; cases h
  | ok r =>
    rw [hres] at h
    have hv : r.1 = v := Except.ok.inj h
    have hres' : runM (callFnD (depthBound p fuel) dec args) p { fuel := fuel } = .ok r := hres
    obtain ⟨n, tv, hc, hrv⟩ := check_calls hS (depthBound p fuel) f hf hp hr (v := r.1) (s' := r.2)
      (by rw [← hv] at *; simpa using hres')
    exact ⟨n, tv, hc, by rw [← hv]; exact hrv⟩

theorem RepKL.of_any {ks : List Kind} (hks : ∀ k ∈ ks, k = .any) :
    ∀ {vs : List Val} {ts : List TVal}, RepL ty vs ts → ks.length = vs.length → RepKL ty ks vs ts := by
  induction ks with
  | nil => intro vs ts h hl; cases vs with
    | nil => cases h; exact RepKL.nil
    | cons => simp at hl
  | cons k ks ih =>
    intro vs ts h hl
    cases h with
    | nil => simp at hl
    | cons hv hrest =>
      rw [hks k (by simp)]
      exact RepKL.cons (RepK.any hv)
        (ih (fun k' hk' => hks k' (List.mem_cons_of_mem _ hk')) hrest (by simpa using hl))

end Correctness.Target.TS.K

namespace Correctness.Target.TS
open Leanto.IR Leanto.IR.Eval Leanto.Backend.TS.Ast Leanto.Backend.TS.Check
open Lean (Name)

/-- **Link 3, TypeScript, for every checked function.** `okB` names functions whose trees
`chkFn` accepts (`K.Checked`; calls only of functions `okB` names). If the IR evaluator returns
`v` from `f` on `args`, with any fuel, the tree evaluator returns, at some depth, a host value
representing `v`, on representing arguments of the kinds of `f`'s parameters (a `uintN` or
`sintN` argument a `bigint` in the width's range: `K.sigKinds`). No hypothesis about the
host beyond the models of `Sem.lean` and `Host.lean`. -/
theorem ts_call_rep {ty : Types} {tp : TProg} {p : Program} {okB : Name → Bool}
    {sig : Name → Option (List Kind × Kind)} (hS : K.Checked ty tp p okB sig) {f : Name}
    (hf : okB f = true) {dec : FnDecl} (hp : p.fns[f]? = some dec)
    {args : List Val} {targs : List TVal} (hr : K.RepKL ty (K.sigKinds dec) args targs) {fuel : Nat}
    {v : Val} (h : evalCall p f args fuel = .ok v) :
    ∃ n tv, tsCall tp n f targs = some tv ∧ Rep ty v tv := by
  obtain ⟨n, tv, hc, hrv⟩ := K.ts_call_repK hS hf hp hr h
  exact ⟨n, tv, hc, hrv.rep⟩

/-- The same for a function none of whose parameters is fixed-width: representing
arguments (`RepL`) are enough. -/
theorem ts_call_rep_any {ty : Types} {tp : TProg} {p : Program} {okB : Name → Bool}
    {sig : Name → Option (List Kind × Kind)} (hS : K.Checked ty tp p okB sig) {f : Name}
    (hf : okB f = true) {dec : FnDecl} (hp : p.fns[f]? = some dec)
    (hany : ∀ pt ∈ dec.params, paramKindIn dec.body pt.1 pt.2 = .any)
    {args : List Val} {targs : List TVal} (hr : RepL ty args targs)
    (hl : args.length = dec.params.length) {fuel : Nat}
    {v : Val} (h : evalCall p f args fuel = .ok v) :
    ∃ n tv, tsCall tp n f targs = some tv ∧ Rep ty v tv :=
  ts_call_rep hS hf hp (K.RepKL.of_any (by
    intro k hk
    simp only [K.sigKinds, sigOf, List.mem_map] at hk
    obtain ⟨pt, hpt, rfl⟩ := hk
    exact hany pt hpt) hr (by simp [K.sigKinds, sigOf, hl])) h

end Correctness.Target.TS

/-- info: 'Correctness.Target.TS.ts_call_rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Correctness.Target.TS.ts_call_rep
