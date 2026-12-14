import Correctness.Target.TS.Rep
import Correctness.Target.TS.IRInv

/-!
# Link 3, TypeScript: the tree means what the IR means (proofs-0.8)

What is proved here is a *fragment*, not the whole translator:

* `sim_pure`: an IR expression that is a variable, a literal (`Nat`, `String`,
  `Bool`) or a binary primitive among `nat_add`, `nat_mul`, `nat_eq`, `nat_lt`,
  `nat_le`, `string_append`, `string_eq` of two such (`Pure`): if the IR
  evaluator returns `v`, the tree the translator wrote evaluates, at some depth,
  to a host value that represents `v` (`Rep`), and the IR run left its state as
  it was.
* `sim_straight`: the same for a block of `let`s of pure expressions ended by a
  `return` of one (`Straight`).
* `sim_call`: for a function of the program whose body is `Straight`, and which
  `lowerFn` takes: if `evalCall` (the entry point of the IR evaluator,
  `Leanto/IR/Eval.lean`) returns `v` on `args`, `tsCall` (the call of the tree
  evaluator, `Sem.lean`) returns a host value representing `v` on the
  representing arguments.

Added 2026-12-14: structure/enum/union constructs and field reads (`Pure.construct`,
`Pure.field`), and `if` (`Straight.ite`: both branches returning, `else` not a
chain; `Straight.guard`: `if c then ..` and the rest).

Not proved: `else if` chains, `match`, `loop`, assignments, calls inside
expressions, the primitives outside the fragment (subtraction, division, lists,
pairs, `Except`, ...). The translator accepts all of those, so
the end-to-end claim for them is tested (tests/target-ts), not proved
(docs/findings.md, 2026-12-12).
-/

namespace Correctness.Target.TS

open Leanto.IR Leanto.IR.Eval Correctness.Eval
open Leanto.Backend.TS.Ast Leanto.Backend.TS.Lower
open Lean (Name)

/-- The binary primitives of the proved fragment, and the operator the tree has for each. -/
def binOf : Prim → Option BinOp
  | .nat_add => some .add | .nat_mul => some .mul | .nat_eq => some .eqq
  | .nat_lt => some .lt | .nat_le => some .le
  | .string_append => some .add | .string_eq => some .eqq
  | _ => none

/-- The expressions of the proved fragment. -/
inductive Pure : Expr → Prop
  | var (n : String) : Pure (.var n)
  | nat (n : Nat) : Pure (.lit (.nat n))
  | str (s : String) : Pure (.lit (.str s))
  | bool (b : Bool) : Pure (.lit (.bool b))
  | prim {op : Prim} {a b : Expr} {o : BinOp} (h : binOf op = some o) :
      Pure a → Pure b → Pure (.prim op [a, b])
  | field (e : Expr) (f : String) : Pure e → Pure (.field e f)
  | construct (t : Name) (c : String) (fs : List (String × Expr)) :
      (∀ q ∈ fs, Pure q.2) → Pure (.construct t c fs)

theorem Rep.inv_nat {ty : Types} {n : Nat} {t : TVal} (h : Rep ty (.nat n) t) : t = .big n := by
  cases h; rfl

theorem Rep.inv_str {ty : Types} {n : String} {t : TVal} (h : Rep ty (.str n) t) : t = .str n := by
  cases h; rfl

/-- A wrapped tree evaluates as the tree does, one level deeper at most. -/
theorem evalE_wrap {tp : TProg} {env : Env} {e : TExpr} {t : TVal} {n : Nat}
    (h : evalE tp n env e = some t) (p m : Nat) : ∃ n', evalE tp n' env (wrap p m e) = some t := by
  unfold wrap
  split
  · exact ⟨n + 1, by simpa [evalE] using h⟩
  · exact ⟨n, h⟩

theorem lowerE_prim2 {cx : Cx} {op : Prim} {a b : Expr} {r : TExpr × Nat}
    (h : lowerE cx (.prim op [a, b]) = some r) :
    ∃ ra rb, lowerE cx a = some ra ∧ lowerE cx b = some rb ∧ primTpl op [ra, rb] = some r := by
  simp only [lowerE, lowerEs] at h
  cases ha : lowerE cx a with
  | none => simp [ha] at h
  | some ra =>
    cases hb : lowerE cx b with
    | none => simp [ha, hb] at h
    | some rb =>
      simp [ha, hb] at h
      exact ⟨ra, rb, rfl, rfl, h⟩

theorem primTpl_nat_add (ra rb : TExpr × Nat) :
    primTpl .nat_add [ra, rb] = some (.bin .add (wrapP ra 11) (wrapP rb 12), 11) := rfl

theorem primTpl_nat_mul (ra rb : TExpr × Nat) :
    primTpl .nat_mul [ra, rb] = some (.bin .mul (wrapP ra 12) (wrapP rb 13), 12) := rfl

theorem primTpl_nat_eq (ra rb : TExpr × Nat) :
    primTpl .nat_eq [ra, rb] = some (.bin .eqq (wrapP ra 8) (wrapP rb 9), 8) := rfl

theorem primTpl_nat_lt (ra rb : TExpr × Nat) :
    primTpl .nat_lt [ra, rb] = some (.bin .lt (wrapP ra 9) (wrapP rb 10), 9) := rfl

theorem primTpl_nat_le (ra rb : TExpr × Nat) :
    primTpl .nat_le [ra, rb] = some (.bin .le (wrapP ra 9) (wrapP rb 10), 9) := rfl

theorem primTpl_string_append (ra rb : TExpr × Nat) :
    primTpl .string_append [ra, rb] = some (.bin .add (wrapP ra 11) (wrapP rb 12), 11) := rfl

theorem primTpl_string_eq (ra rb : TExpr × Nat) :
    primTpl .string_eq [ra, rb] = some (.bin .eqq (wrapP ra 8) (wrapP rb 9), 8) := rfl

theorem binOf_not_bool {op : Prim} {o : BinOp} (ho : binOf op = some o) :
    op ≠ .bool_and ∧ op ≠ .bool_or := by
  cases op <;> simp [binOf] at ho ⊢

theorem evalExprD_prim_gen {op : Prim} (h1 : op ≠ .bool_and) (h2 : op ≠ .bool_or) (d : Nat) (env : Eval.Env)
    (args : List Expr) :
    evalExprD (d + 1) env (.prim op args) =
      (do let vs ← args.mapM (evalExprD d env); evalPrim (applyValD d) op vs) := by
  cases op <;> first | exact absurd rfl h1 | exact absurd rfl h2 | rfl

theorem primTpl_bin {op : Prim} {o : BinOp} (ho : binOf op = some o) {ra rb r : TExpr × Nat}
    (h : primTpl op [ra, rb] = some r) :
    ∃ pr, r = (.bin o (wrapP ra pr) (wrapP rb (pr + 1)), pr) := by
  cases op <;> simp only [binOf, reduceCtorEq, Option.some.injEq] at ho <;> subst ho <;>
    first
    | (rw [primTpl_nat_add] at h; exact ⟨_, (Option.some.inj h).symm⟩)
    | (rw [primTpl_nat_mul] at h; exact ⟨_, (Option.some.inj h).symm⟩)
    | (rw [primTpl_nat_eq] at h; exact ⟨_, (Option.some.inj h).symm⟩)
    | (rw [primTpl_nat_lt] at h; exact ⟨_, (Option.some.inj h).symm⟩)
    | (rw [primTpl_nat_le] at h; exact ⟨_, (Option.some.inj h).symm⟩)
    | (rw [primTpl_string_append] at h; exact ⟨_, (Option.some.inj h).symm⟩)
    | (rw [primTpl_string_eq] at h; exact ⟨_, (Option.some.inj h).symm⟩)

/-- What a binary primitive of the fragment gives, and the host operator on the
representing values gives the representing value. -/
theorem prim_sem {ty : Types} {ap : Val → List Val → EvalM Val} {op : Prim} {o : BinOp}
    (ho : binOf op = some o) {p : Program} {s s' : EvalState} {a b v : Val} {ta tb : TVal}
    (ha : Rep ty a ta) (hb : Rep ty b tb)
    (h : runM (evalPrimArms ap op [a, b]) p s = .ok (v, s')) :
    ∃ tv, binOp o ta tb = some tv ∧ Rep ty v tv ∧ s' = s := by
  cases op <;> simp only [binOf, reduceCtorEq, Option.some.injEq] at ho <;> subst ho
  · obtain ⟨x, y, rfl, rfl, rfl, rfl⟩ := arms_nat_add h
    rw [ha.inv_nat, hb.inv_nat]
    exact ⟨(.big ((x + y : Nat) : Int)), by simp [binOp], Rep.nat _, rfl⟩
  · obtain ⟨x, y, rfl, rfl, rfl, rfl⟩ := arms_nat_eq h
    rw [ha.inv_nat, hb.inv_nat]
    exact ⟨(.bool (decide (x = y))), by simp [binOp, strictEq, Int.natCast_inj], Rep.bool _, rfl⟩
  · obtain ⟨x, y, rfl, rfl, rfl, rfl⟩ := arms_nat_le h
    rw [ha.inv_nat, hb.inv_nat]
    exact ⟨(.bool (decide (x ≤ y))), by simp [binOp], Rep.bool _, rfl⟩
  · obtain ⟨x, y, rfl, rfl, rfl, rfl⟩ := arms_nat_lt h
    rw [ha.inv_nat, hb.inv_nat]
    exact ⟨(.bool (decide (x < y))), by simp [binOp], Rep.bool _, rfl⟩
  · obtain ⟨x, y, rfl, rfl, rfl, rfl⟩ := arms_nat_mul h
    rw [ha.inv_nat, hb.inv_nat]
    exact ⟨(.big ((x * y : Nat) : Int)), by simp [binOp], Rep.nat _, rfl⟩
  · obtain ⟨x, y, rfl, rfl, rfl, rfl⟩ := arms_string_append h
    rw [ha.inv_str, hb.inv_str]
    exact ⟨(.str (x ++ y)), by simp [binOp], Rep.str _, rfl⟩
  · obtain ⟨x, y, rfl, rfl, rfl, rfl⟩ := arms_string_eq h
    rw [ha.inv_str, hb.inv_str]
    exact ⟨(.bool (decide (x = y))), by simp [binOp, strictEq]; exact Bool.eq_iff_iff.mpr (by simp), Rep.bool _, rfl⟩

theorem binOf_strict {op : Prim} {o : BinOp} (h : binOf op = some o) : o ≠ .and ∧ o ≠ .or := by
  cases op <;> simp only [binOf, reduceCtorEq, Option.some.injEq] at h <;> subst h <;> simp

theorem evalE_bin_ok {tp : TProg} {o : BinOp} (ho : o ≠ .and ∧ o ≠ .or) {n : Nat} {env : Env}
    {x y : TExpr} {tx ty tv : TVal} (hx : evalE tp n env x = some tx) (hy : evalE tp n env y = some ty)
    (hb : binOp o tx ty = some tv) : evalE tp (n + 1) env (.bin o x y) = some tv := by
  cases o <;> simp_all [evalE]

theorem runM_pure_ok {α : Type} {a v : α} {p : Program} {s s' : EvalState}
    (h : runM (pure a : EvalM α) p s = .ok (v, s')) : v = a ∧ s' = s := by
  have h5 := Except.ok.inj h
  exact ⟨(congrArg Prod.fst h5).symm, (congrArg Prod.snd h5).symm⟩

/-- The statement `sim_pure` proves of one expression. -/
def SimE (ty : Types) (tp : TProg) (cx : Cx) (e : Expr) : Prop :=
  ∀ {te : TExpr} {pr : Nat}, lowerE cx e = some (te, pr) →
    ∀ {d : Nat} {env : Eval.Env} {tenv : Env} {p : Program} {s s' : EvalState} {v : Val},
      REnv ty env tenv → runM (evalExprD d env e) p s = .ok (v, s') →
      ∃ n tv, evalE tp n tenv te = some tv ∧ Rep ty v tv ∧ s' = s

theorem lowerE_construct {cx : Cx} {t : Name} {c : String} {fs : List (String × Expr)}
    {r : TExpr × Nat} (h : lowerE cx (.construct t c fs) = some r) :
    ∃ ps, lowerFields cx fs = some ps ∧ constructTpl cx t c fs ps = some r := by
  simp only [lowerE] at h
  cases hf : lowerFields cx fs with
  | none => simp [hf] at h
  | some ps => simp [hf] at h; exact ⟨ps, rfl, h⟩

theorem lowerFields_cons {cx : Cx} {n : String} {e : Expr} {fs : List (String × Expr)}
    {ps : List (String × TExpr)} (h : lowerFields cx ((n, e) :: fs) = some ps) :
    n ≠ "tag_" ∧ ∃ x xs, lowerE cx e = some x ∧ lowerFields cx fs = some xs ∧ ps = (n, wrapP x 1) :: xs := by
  simp only [lowerFields] at h
  by_cases hn : (n == "tag_") = true
  · simp [hn] at h
  · have hn' : (n == "tag_") = false := by simpa using hn
    simp only [hn', Bool.false_eq_true, ite_false] at h
    cases he : lowerE cx e with
    | none => simp [he] at h
    | some x =>
      cases hf : lowerFields cx fs with
      | none => simp [he, hf] at h
      | some xs => simp [he, hf] at h; exact ⟨by simpa using hn, x, xs, rfl, rfl, h.symm⟩

theorem sim_fields {ty : Types} {tp : TProg} {cx : Cx} :
    ∀ (fs : List (String × Expr)), (∀ q ∈ fs, SimE ty tp cx q.2) →
    ∀ {ps : List (String × TExpr)}, lowerFields cx fs = some ps →
    ∀ {d : Nat} {env : Eval.Env} {tenv : Env} {p : Program} {s s' : EvalState} {vs : List (String × Val)},
      REnv ty env tenv →
      runM (fs.mapM fun q => do pure (q.1, ← evalExprD d env q.2) : EvalM (List (String × Val))) p s
        = .ok (vs, s') →
      ∃ n tfs, evalProps tp n tenv ps = some tfs ∧ RepF ty vs tfs ∧ s' = s
  | [], _, ps, hl, d, env, tenv, p, s, s', vs, hr, h => by
    simp only [lowerFields, Option.some.injEq] at hl
    subst hl
    simp only [List.mapM_nil] at h
    obtain ⟨rfl, rfl⟩ := runM_pure_ok h
    exact ⟨1, [], rfl, RepF.nil, rfl⟩
  | (n, e) :: fs, hS, ps, hl, d, env, tenv, p, s, s', vs, hr, h => by
    obtain ⟨hnt, x, xs, hx, hxs, rfl⟩ := lowerFields_cons hl
    simp only [List.mapM_cons] at h
    obtain ⟨a, s1, ha, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
    obtain ⟨v, s2, hv, ha'⟩ := runM_bind_inv _ _ _ _ _ _ ha
    obtain ⟨rfl, rfl⟩ := runM_pure_ok ha'
    obtain ⟨rest, s3, hrest, h3⟩ := runM_bind_inv _ _ _ _ _ _ h2
    obtain ⟨rfl, rfl⟩ := runM_pure_ok h3
    obtain ⟨n1, tv, he1, hrv, rfl⟩ := hS (n, e) (by simp) hx hr hv
    obtain ⟨n2, tfs, hps, hrf, rfl⟩ := sim_fields fs (fun q hq => hS q (by simp [hq])) hxs hr hrest
    obtain ⟨n1', he1'⟩ := evalE_wrap he1 x.2 1
    have a1 : evalE tp (max n1' n2) tenv (wrapP x 1) = some tv :=
      evalE_mono (Nat.le_max_left n1' n2) he1'
    have a2 := evalProps_mono (Nat.le_max_right n1' n2) hps
    refine ⟨max n1' n2 + 1, _, ?_, RepF.cons hnt hrv hrf, rfl⟩
    show (do let v ← evalE tp (max n1' n2) tenv (wrapP x 1)
             let vs ← evalProps tp (max n1' n2) tenv xs
             some ((Leanto.Backend.Common.fieldId n, v) :: vs)) = _
    rw [a1, a2]; rfl


theorem lowerE_field {cx : Cx} {e : Expr} {f : String} {r : TExpr × Nat}
    (h : lowerE cx (.field e f) = some r) :
    f ≠ "tag_" ∧ f ≠ "fst" ∧ f ≠ "snd" ∧ f ≠ "val" ∧
    ∃ x, lowerE cx e = some x ∧ r = (.member (wrapP x 19) f, 19) := by
  simp only [lowerE] at h
  by_cases hf : (f == "fst" || f == "snd" || f == "val" || f == "tag_") = true
  · simp [hf] at h
  · have hf' : (f == "fst" || f == "snd" || f == "val" || f == "tag_") = false := by simpa using hf
    simp only [hf', Bool.false_eq_true, ite_false] at h
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hf'
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hf'
    cases hx : lowerE cx e with
    | none => simp [hx] at h
    | some x => simp [hx] at h; exact ⟨h4, h1, h2, h3, x, rfl, h.symm⟩

theorem fieldOf_inv {v w : Val} {f : String} {p : Program} {s s' : EvalState}
    (h1 : f ≠ "fst") (h2 : f ≠ "snd") (h3 : f ≠ "val")
    (h : runM (fieldOf v f) p s = .ok (w, s')) :
    ∃ n c fs, v = .rec_ n c fs ∧ fs.lookup f = some w ∧ s' = s := by
  cases v with
  | rec_ n c fs =>
    simp only [fieldOf] at h
    cases hl : fs.lookup f with
    | none => rw [hl] at h; exact (runM_failWith_ne h).elim
    | some w' =>
      rw [hl] at h
      obtain ⟨rfl, rfl⟩ := runM_pure_ok h
      exact ⟨n, c, fs, rfl, hl, rfl⟩
  | prod a b =>
    simp only [fieldOf] at h
    split at h <;> first | exact (runM_failWith_ne h).elim | (exfalso; simp_all)
  | nat k =>
    simp only [fieldOf] at h
    split at h <;> first | exact (runM_failWith_ne h).elim | (exfalso; simp_all)
  | int k =>
    simp only [fieldOf] at h
    split at h <;> first | exact (runM_failWith_ne h).elim | (exfalso; simp_all)
  | _ => simp only [fieldOf] at h; exact (runM_failWith_ne h).elim

theorem Rep.rec_inv {ty : Types} {n : Name} {c : String} {fs : List (String × Val)} {t : TVal}
    (h : Rep ty (.rec_ n c fs) t) {f : String} {w : Val} (hw : fs.lookup f = some w) (hf : f ≠ "tag_") :
    ∃ tag tfs tw, t = .obj tag tfs ∧ tfs.lookup (Leanto.Backend.Common.fieldId f) = some tw ∧ Rep ty w tw := by
  cases h with
  | struct _ hr => obtain ⟨tw, h1, h2⟩ := hr.lookup hf hw; exact ⟨_, _, tw, rfl, h1, h2⟩
  | enum => simp [List.lookup] at hw
  | union _ _ _ hr => obtain ⟨tw, h1, h2⟩ := hr.lookup hf hw; exact ⟨_, _, tw, rfl, h1, h2⟩

theorem sim_pure {ty : Types} {tp : TProg} {cx : Cx} (hT : cx.types = ty) {e : Expr} (hp : Pure e) :
    ∀ {te : TExpr} {pr : Nat}, lowerE cx e = some (te, pr) →
    ∀ {d : Nat} {env : Eval.Env} {tenv : Env} {p : Program} {s s' : EvalState} {v : Val},
      REnv ty env tenv → runM (evalExprD d env e) p s = .ok (v, s') →
      ∃ n tv, evalE tp n tenv te = some tv ∧ Rep ty v tv ∧ s' = s := by
  induction hp with
  | var n =>
    intro te pr hl d env tenv p s s' v hr h
    simp only [lowerE, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    cases d with
    | zero => exact (runM_failWith_ne (by simpa [evalExprD, depthExhausted] using h)).elim
    | succ d =>
      simp only [evalExprD, lookupVar] at h
      cases hl : env.lookup n with
      | none => rw [hl] at h; exact (runM_failWith_ne h).elim
      | some w =>
        rw [hl] at h
        cases w <;> first
          | (exact (runM_failWith_ne h).elim)
          | (obtain ⟨t, ht, hw⟩ := hr.lookup hl
             have h' : (Except.ok (_, s) : Res Val) = .ok (v, s') := h
             have h5 := Except.ok.inj h'
             obtain ⟨rfl, rfl⟩ := Prod.mk.inj h5
             exact ⟨1, t, by simpa [evalE] using ht, hw, rfl⟩)
  | nat n =>
    intro te pr hl d env tenv p s s' v hr h
    simp only [lowerE, lowerLit, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    cases d with
    | zero => exact (runM_failWith_ne (by simpa [evalExprD, depthExhausted] using h)).elim
    | succ d =>
      simp only [evalExprD] at h
      obtain ⟨rfl, rfl⟩ := runM_pure_ok h
      exact ⟨1, .big n, by simp [evalE], Rep.nat n, rfl⟩
  | str x =>
    intro te pr hl d env tenv p s s' v hr h
    simp only [lowerE, lowerLit, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    cases d with
    | zero => exact (runM_failWith_ne (by simpa [evalExprD, depthExhausted] using h)).elim
    | succ d =>
      simp only [evalExprD] at h
      obtain ⟨rfl, rfl⟩ := runM_pure_ok h
      exact ⟨1, .str x, by simp [evalE], Rep.str x, rfl⟩
  | bool x =>
    intro te pr hl d env tenv p s s' v hr h
    simp only [lowerE, lowerLit, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    cases d with
    | zero => exact (runM_failWith_ne (by simpa [evalExprD, depthExhausted] using h)).elim
    | succ d =>
      simp only [evalExprD] at h
      obtain ⟨rfl, rfl⟩ := runM_pure_ok h
      exact ⟨1, .bool x, by simp [evalE], Rep.bool x, rfl⟩
  | field e f hp ih =>
    intro te pr hl d env tenv p s s' v hr h
    obtain ⟨hf1, hf2, hf3, hf4, x, hx, hte⟩ := lowerE_field hl
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hte.symm
    cases d with
    | zero => exact (runM_failWith_ne (by simpa [evalExprD, depthExhausted] using h)).elim
    | succ d =>
      simp only [evalExprD] at h
      obtain ⟨a, s1, ha, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
      obtain ⟨n, c, fs, rfl, hlk, rfl⟩ := fieldOf_inv hf2 hf3 hf4 h2
      obtain ⟨n1, ta, he1, hra, rfl⟩ := ih hx hr ha
      obtain ⟨tag, tfs, tw, rfl, hlk', hrw⟩ := hra.rec_inv hlk hf1
      obtain ⟨n1', he1'⟩ := evalE_wrap he1 x.2 19
      refine ⟨n1' + 1, tw, ?_, hrw, rfl⟩
      show (do let r ← evalE tp n1' tenv (wrapP x 19); memberOf r (Leanto.Backend.Common.fieldId f)) = _
      rw [show evalE tp n1' tenv (wrapP x 19) = some (.obj tag tfs) from he1']
      simpa [memberOf] using hlk'
  | construct t c fs hfs ih =>
    intro te pr hl d env tenv p s s' v hr h
    obtain ⟨ps, hlf, hct⟩ := lowerE_construct hl
    cases d with
    | zero => exact (runM_failWith_ne (by simpa [evalExprD, depthExhausted] using h)).elim
    | succ d =>
      simp only [evalExprD] at h
      obtain ⟨fv, s1, hm, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
      obtain ⟨rfl, rfl⟩ := runM_pure_ok h2
      obtain ⟨n, tfs, hev, hrf, rfl⟩ := sim_fields fs (fun q hq => ih q hq) hlf hr hm
      unfold constructTpl at hct
      rw [hT] at hct
      cases hd : ty.get? t with
      | none => rw [hd] at hct; cases hct
      | some dcl =>
        rw [hd] at hct
        cases dcl with
        | enum nm cs ts =>
          dsimp only at hct
          by_cases hc : (fs.isEmpty && (ctorNames (TypeDecl.enum nm cs ts)).contains c &&
              tagsDistinct (TypeDecl.enum nm cs ts)) = true
          · rw [if_pos hc] at hct
            simp only [Bool.and_eq_true] at hc
            obtain ⟨⟨hE, hCn⟩, hTd⟩ := hc
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hct)
            have hfs0 : fs = [] := List.isEmpty_iff.mp hE
            subst hfs0
            have hfv : fv = [] := by
              simp only [List.mapM_nil] at hm
              exact (runM_pure_ok hm).1
            subst hfv
            exact ⟨1, _, by simp [evalE], Rep.enum hd (by simpa [ctorNames] using hCn) hTd, rfl⟩
          · rw [if_neg hc] at hct; cases hct
        | union nm ps' cts =>
          dsimp only at hct
          by_cases hc : ((ctorNames (TypeDecl.union nm ps' cts)).contains c &&
              tagsDistinct (TypeDecl.union nm ps' cts)) = true
          · rw [if_pos hc] at hct
            simp only [Bool.and_eq_true] at hc
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hct)
            refine ⟨n + 1, _, by simp [evalE, hev], Rep.union hd (by simpa [ctorNames] using hc.1) hc.2 hrf, rfl⟩
          · rw [if_neg hc] at hct; cases hct
        | struct nm ps' fl =>
          dsimp only at hct
          by_cases hc : spreadRisk fs = true
          · rw [if_pos hc] at hct; cases hct
          · rw [if_neg hc] at hct
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hct)
            exact ⟨n + 1, _, by simp [evalE, hev], Rep.struct hd hrf, rfl⟩
  | @prim op a b o ho _ _ iha ihb =>
    intro te pr hl d env tenv p s s' v hr h
    obtain ⟨ra, rb, hla, hlb, hpt⟩ := lowerE_prim2 hl
    obtain ⟨pp, hr'⟩ := primTpl_bin ho hpt
    have hte : te = .bin o (wrapP ra pp) (wrapP rb (pp + 1)) := by
      have := congrArg Prod.fst hr'
      exact this
    cases d with
    | zero => exact (runM_failWith_ne (by simpa [evalExprD, depthExhausted] using h)).elim
    | succ d =>
      have hb := binOf_not_bool ho
      rw [evalExprD_prim_gen hb.1 hb.2] at h
      simp only [List.mapM_cons, List.mapM_nil] at h
      obtain ⟨vs, s1, hm, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
      obtain ⟨va, sa, hva, hm2⟩ := runM_bind_inv _ _ _ _ _ _ hm
      obtain ⟨l1, sb, hl1, hm3⟩ := runM_bind_inv _ _ _ _ _ _ hm2
      obtain ⟨vb, sc, hvb, hm4⟩ := runM_bind_inv _ _ _ _ _ _ hl1
      have hm4' : runM (pure [vb] : EvalM (List Val)) p sc = .ok (l1, sb) := hm4
      obtain ⟨rfl, rfl⟩ := runM_pure_ok hm4'
      obtain ⟨rfl, rfl⟩ := runM_pure_ok hm3
      obtain ⟨na, tva, hea, hra, rfl⟩ := iha hla hr hva
      obtain ⟨nb, tvb, heb, hrb, rfl⟩ := ihb hlb hr hvb
      have h3 := evalPrim_ok _ _ _ _ _ _ _ h2
      obtain ⟨tv, hbin, hrv, rfl⟩ := prim_sem ho hra hrb h3
      obtain ⟨na', hea'⟩ := evalE_wrap hea ra.2 pp
      obtain ⟨nb', heb'⟩ := evalE_wrap heb rb.2 (pp + 1)
      have hx := evalE_mono (Nat.le_max_left na' nb') hea'
      have hy := evalE_mono (Nat.le_max_right na' nb') heb'
      refine ⟨max na' nb' + 1, tv, ?_, hrv, rfl⟩
      rw [hte]
      exact evalE_bin_ok (binOf_strict ho) hx hy hbin

/-! ## Straight-line bodies: lets, then a return -/

theorem Rep.inv_bool {ty : Types} {b : Bool} {t : TVal} (h : Rep ty (.bool b) t) : t = .bool b := by
  cases h; rfl

/-- How a scoped block ends: the bindings it made are dropped. -/
def trimF (env : Eval.Env) : Eval.Flow → Eval.Flow
  | .next e => .next (e.drop (e.length - env.length))
  | .cont e => .cont (e.drop (e.length - env.length))
  | .ret v => .ret v

def trimT (env : Env) : Flow → Flow
  | .next e => .next (e.drop (e.length - env.length))
  | .cont e => .cont (e.drop (e.length - env.length))
  | .brk e => .brk (e.drop (e.length - env.length))
  | .ret v => .ret v

theorem scopedBlock_inv {d : Nat} {env : Eval.Env} {b : List Stmt} {p : Program} {s s' : EvalState}
    {fl : Eval.Flow} (h : runM (scopedBlockD (d + 1) env env b) p s = .ok (fl, s')) :
    ∃ fl0, runM (execBlockD d env b) p s = .ok (fl0, s') ∧ fl = trimF env fl0 := by
  simp only [scopedBlockD] at h
  obtain ⟨fl0, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  refine ⟨fl0, ?_⟩
  cases fl0 <;> simp only at h2 <;> obtain ⟨rfl, rfl⟩ := runM_pure_ok h2 <;> exact ⟨h1, rfl⟩

theorem scopedB_ok {tp : TProg} {n : Nat} {env : Env} {b : List TStmt} {tfl : Flow}
    (h : execBlock tp n env b = some tfl) :
    scopedB tp (n + 1) env env b = some (trimT env tfl) := by
  simp only [scopedB, h]
  cases tfl <;> rfl

theorem rflow_trim {ty : Types} {env : Eval.Env} {tenv : Env} {fl : Eval.Flow} {tfl : Flow}
    (hr : REnv ty env tenv) (h : RFlow ty fl tfl) : RFlow ty (trimF env fl) (trimT tenv tfl) := by
  cases h with
  | next hr' =>
    simp only [trimF, trimT]
    rw [hr'.length_eq, hr.length_eq]; exact RFlow.next (hr'.drop _)
  | cont hr' =>
    simp only [trimF, trimT]
    rw [hr'.length_eq, hr.length_eq]; exact RFlow.cont (hr'.drop _)
  | ret hv => exact RFlow.ret hv

theorem ir_if_inv {d : Nat} {env : Eval.Env} {c : Expr} {t e : List Stmt} {p : Program}
    {s s' : EvalState} {fl : Eval.Flow}
    (h : runM (execStmtD (d + 1) env (.if_ c t e)) p s = .ok (fl, s')) :
    ∃ b s0 s1, runM (evalExprD d env c) p s0 = .ok (.bool b, s1) ∧
      runM (scopedBlockD d env env (if b then t else e)) p s1 = .ok (fl, s') := by
  simp only [execStmtD] at h
  obtain ⟨u, s0, htick, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  obtain ⟨cv, s1, hc, h3⟩ := runM_bind_inv _ _ _ _ _ _ h2
  cases cv with
  | bool b =>
    cases b
    · exact ⟨false, s0, s1, hc, h3⟩
    · exact ⟨true, s0, s1, hc, h3⟩
  | _ => all_goals exact (runM_failWith_ne h3).elim

theorem ir_block_cons_inv {d : Nat} {env : Eval.Env} {st : Stmt} {rest : List Stmt} {p : Program}
    {s s' : EvalState} {fl : Eval.Flow}
    (h : runM (execBlockD (d + 1) env (st :: rest)) p s = .ok (fl, s')) :
    ∃ fl0 s1, runM (execStmtD d env st) p s = .ok (fl0, s1) ∧
      (∀ e, fl0 = .next e → runM (execBlockD d e rest) p s1 = .ok (fl, s')) ∧
      ((∀ e, fl0 ≠ .next e) → fl = fl0 ∧ s' = s1) := by
  simp only [execBlockD] at h
  obtain ⟨fl0, s1, hst, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  refine ⟨fl0, s1, hst, ?_, ?_⟩
  · intro e he; subst he; exact h2
  · intro hn
    cases fl0 with
    | next e => exact (hn e rfl).elim
    | cont e => obtain ⟨rfl, rfl⟩ := runM_pure_ok h2; exact ⟨rfl, rfl⟩
    | ret v => obtain ⟨rfl, rfl⟩ := runM_pure_ok h2; exact ⟨rfl, rfl⟩

theorem lowerS_if {cx : Cx} {c : Expr} {t e : List Stmt} {r : List TStmt}
    (hne : ∀ c' t' e', e ≠ [.if_ c' t' e'])
    (h : lowerS cx (.if_ c t e) = some r) :
    ∃ rc tt ee, lowerE cx c = some rc ∧ lowerB cx t = some tt ∧ lowerB cx e = some ee ∧
      (tt ≠ [] → r = if ee = [] then [.ifS (wrapP rc 0) tt .none] else [.ifS (wrapP rc 0) tt (.blk ee)]) := by
  simp only [lowerS] at h
  cases hc : lowerE cx c with
  | none => simp [hc] at h
  | some rc =>
    cases ht : lowerB cx t with
    | none => simp [hc, ht] at h
    | some tt =>
      cases he : lowerB cx e with
      | none => simp [hc, ht, he] at h
      | some ee =>
        refine ⟨rc, tt, ee, rfl, rfl, rfl, fun h1 => ?_⟩
        simp only [hc, ht, he, Option.bind_some] at h
        have h1' : tt.isEmpty = false := by simpa using h1
        by_cases h2 : ee = []
        · have h2' : ee.isEmpty = true := by simpa using h2
          simp [h1, h2] at h
          rw [if_pos h2]; exact h.symm
        · have h2' : ee.isEmpty = false := by simpa using h2
          simp [h1, h2] at h
          rw [if_neg h2]; exact h.symm

/-- The block `b` is simulated by the statements `tb`. -/
def BlockSim (ty : Types) (tp : TProg) (b : List Stmt) (tb : List TStmt) : Prop :=
  ∀ {d : Nat} {env : Eval.Env} {tenv : Env} {p : Program} {s s' : EvalState} {fl : Eval.Flow},
    REnv ty env tenv → runM (execBlockD d env b) p s = .ok (fl, s') →
    ∃ n tfl, execBlock tp n tenv tb = some tfl ∧ RFlow ty fl tfl

/-- The same for the block run in its own scope (the branch of an `if`). -/
def ScopedSim (ty : Types) (tp : TProg) (b : List Stmt) (tb : List TStmt) : Prop :=
  ∀ {d : Nat} {env : Eval.Env} {tenv : Env} {p : Program} {s s' : EvalState} {fl : Eval.Flow},
    REnv ty env tenv → runM (scopedBlockD (d + 1) env env b) p s = .ok (fl, s') →
    ∃ n tfl, scopedB tp n tenv tenv tb = some tfl ∧ RFlow ty fl tfl

def ElseSim (ty : Types) (tp : TProg) (b : List Stmt) (te : TElse) : Prop :=
  ∀ {d : Nat} {env : Eval.Env} {tenv : Env} {p : Program} {s s' : EvalState} {fl : Eval.Flow},
    REnv ty env tenv → runM (scopedBlockD (d + 1) env env b) p s = .ok (fl, s') →
    ∃ n tfl, execElse tp n tenv te = some tfl ∧ RFlow ty fl tfl

theorem BlockSim.scoped {ty : Types} {tp : TProg} {b : List Stmt} {tb : List TStmt}
    (h : BlockSim ty tp b tb) : ScopedSim ty tp b tb := by
  intro d env tenv p s s' fl hr hrun
  obtain ⟨fl0, h1, rfl⟩ := scopedBlock_inv hrun
  obtain ⟨n, tfl, hb, hrf⟩ := h hr h1
  exact ⟨n + 1, _, scopedB_ok hb, rflow_trim hr hrf⟩

theorem BlockSim.elseBlk {ty : Types} {tp : TProg} {b : List Stmt} {tb : List TStmt}
    (h : BlockSim ty tp b tb) : ElseSim ty tp b (.blk tb) := by
  intro d env tenv p s s' fl hr hrun
  obtain ⟨n, tfl, hb, hrf⟩ := h.scoped hr hrun
  exact ⟨n + 1, tfl, by simpa [execElse] using hb, hrf⟩

theorem elseSim_none {ty : Types} {tp : TProg} : ElseSim ty tp [] .none := by
  intro d env tenv p s s' fl hr hrun
  obtain ⟨fl0, h1, rfl⟩ := scopedBlock_inv hrun
  simp only [execBlockD] at h1
  obtain ⟨rfl, rfl⟩ := runM_pure_ok h1
  exact ⟨1, _, rfl, by simpa [trimF, trimT] using RFlow.next hr⟩

theorem execBlock_single {tp : TProg} {n : Nat} {env : Env} {st : TStmt} :
    execBlock tp (n + 1) env [st] = execStmt tp n env st := by
  simp only [execBlock]
  cases h : execStmt tp n env st with
  | none => rfl
  | some fl => cases fl <;> simp [execBlock]

theorem ir_block_single_inv {d : Nat} {env : Eval.Env} {st : Stmt} {p : Program}
    {s s' : EvalState} {fl : Eval.Flow}
    (h : runM (execBlockD (d + 1) env [st]) p s = .ok (fl, s')) :
    runM (execStmtD d env st) p s = .ok (fl, s') := by
  obtain ⟨fl0, s1, hst, h1, h2⟩ := ir_block_cons_inv h
  cases fl0 with
  | next e =>
    have := h1 e rfl
    simp only [execBlockD] at this
    obtain ⟨rfl, rfl⟩ := runM_pure_ok this
    exact hst
  | cont e => obtain ⟨rfl, rfl⟩ := h2 (by intro e h; cases h); exact hst
  | ret v => obtain ⟨rfl, rfl⟩ := h2 (by intro e h; cases h); exact hst

/-- An `if` of a pure condition, with the branches simulated. -/
theorem sim_if_stmt {ty : Types} {tp : TProg} {cx : Cx} (hT : cx.types = ty) {c : Expr}
    (hc : Pure c) {rc : TExpr × Nat} (hlc : lowerE cx c = some rc) {t e : List Stmt}
    {tt : List TStmt} {te : TElse} (hth : ScopedSim ty tp t tt) (hel : ElseSim ty tp e te)
    {d : Nat} {env : Eval.Env} {tenv : Env} {p : Program} {s s' : EvalState} {fl : Eval.Flow}
    (hr : REnv ty env tenv) (h : runM (execStmtD (d + 1) env (.if_ c t e)) p s = .ok (fl, s')) :
    ∃ n tfl, execStmt tp n tenv (.ifS (wrapP rc 0) tt te) = some tfl ∧ RFlow ty fl tfl := by
  obtain ⟨b, s0, s1, hcv, hbr⟩ := ir_if_inv h
  obtain ⟨n1, tv, hev, hrep, -⟩ := sim_pure (tp := tp) hT hc hlc hr hcv
  obtain ⟨n1', hev'⟩ := evalE_wrap hev rc.2 0
  have hb := hrep.inv_bool
  subst hb
  cases d with
  | zero => exact (runM_failWith_ne (by simpa [scopedBlockD, depthExhausted] using hbr)).elim
  | succ d =>
    cases b
    · obtain ⟨n2, tfl, hbo, hrf⟩ := hel hr (by simpa using hbr)
      have hev2 : evalE tp (max n1' n2) tenv (wrapP rc 0) = some (.bool false) :=
        evalE_mono (Nat.le_max_left _ _) hev'
      have hse := execElse_mono (Nat.le_max_right n1' n2) hbo
      exact ⟨max n1' n2 + 1, tfl, by simp [execStmt, hev2, hse], hrf⟩
    · obtain ⟨n2, tfl, hbo, hrf⟩ := hth hr (by simpa using hbr)
      have hev2 : evalE tp (max n1' n2) tenv (wrapP rc 0) = some (.bool true) :=
        evalE_mono (Nat.le_max_left _ _) hev'
      have hse := scopedB_mono (Nat.le_max_right n1' n2) hbo
      exact ⟨max n1' n2 + 1, tfl, by simp [execStmt, hev2, hse], hrf⟩


/-- The bodies of the proved fragment: `let`s of pure expressions, then a `return` of one. -/
inductive Straight : List Stmt → Prop
  | ret {e : Expr} : Pure e → Straight [.return_ e]
  | let_ {n : String} {t : Ty} {e : Expr} {rest : List Stmt} :
      Pure e → Ty.safe t = true → Straight rest → Straight (.let_ n t e :: rest)
  /-- An `if` that ends the block, both branches returning. -/
  | ite {c : Expr} {t e : List Stmt} :
      Pure c → Straight t → Straight e → (∀ c' t' e', e ≠ [.if_ c' t' e']) →
      Straight [.if_ c t e]
  /-- A guard: an `if` without `else`, then the rest. -/
  | guard {c : Expr} {t rest : List Stmt} :
      Pure c → Straight t → Straight rest → Straight (.if_ c t [] :: rest)

theorem ir_let_inv {d : Nat} {env : Eval.Env} {n : String} {t : Ty} {e : Expr} {p : Program}
    {s s' : EvalState} {fl : Eval.Flow}
    (h : runM (execStmtD (d + 1) env (.let_ n t e)) p s = .ok (fl, s')) :
    ∃ v s0 s1, runM (evalExprD d env e) p s0 = .ok (v, s1) ∧
      fl = .next ((n, Eval.coerce t v) :: env) := by
  simp only [execStmtD] at h
  obtain ⟨u, s0, htick, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  obtain ⟨v, s1, hv, h3⟩ := runM_bind_inv _ _ _ _ _ _ h2
  have h4 : runM (pure (Eval.Flow.next ((n, Eval.coerce t v) :: env)) : EvalM Eval.Flow) p s1 = .ok (fl, s') := h3
  obtain ⟨rfl, rfl⟩ := runM_pure_ok h4
  exact ⟨v, s0, _, hv, rfl⟩

theorem ir_return_inv {d : Nat} {env : Eval.Env} {e : Expr} {p : Program}
    {s s' : EvalState} {fl : Eval.Flow}
    (h : runM (execStmtD (d + 1) env (.return_ e)) p s = .ok (fl, s')) :
    ∃ v s1, runM (evalExprD d env e) p s = .ok (v, s1) ∧ fl = .ret v := by
  simp only [execStmtD] at h
  obtain ⟨v, s1, hv, h3⟩ := runM_bind_inv _ _ _ _ _ _ h
  have h4 : runM (pure (Eval.Flow.ret v) : EvalM Eval.Flow) p s1 = .ok (fl, s') := h3
  obtain ⟨rfl, rfl⟩ := runM_pure_ok h4
  exact ⟨v, _, hv, rfl⟩

theorem execBlock_cons_next {tp : TProg} {n : Nat} {env env' : Env} {st : TStmt} {rest : List TStmt}
    (h : execStmt tp n env st = some (.next env')) :
    execBlock tp (n + 1) env (st :: rest) = execBlock tp n env' rest := by
  simp [execBlock, h]

theorem execBlock_cons_other {tp : TProg} {n : Nat} {env : Env} {st : TStmt} {rest : List TStmt}
    {fl : Flow} (h : execStmt tp n env st = some fl) (hn : ∀ e, fl ≠ .next e) :
    execBlock tp (n + 1) env (st :: rest) = some fl := by
  cases fl <;> simp_all [execBlock, h]

theorem lowerB_single {cx : Cx} {st : Stmt} :
    lowerB cx [st] = lowerS cx st := by
  simp [lowerB]

theorem straight_ne {cx : Cx} (hm : cx.muts = []) {b : List Stmt} (hs : Straight b) :
    ∀ {tb : List TStmt}, lowerB cx b = some tb → tb ≠ [] := by
  induction hs with
  | @ret e he =>
    intro tb hl
    rw [lowerB_single] at hl
    simp only [lowerS] at hl
    cases hle : lowerE cx e with
    | none => simp [hle] at hl
    | some re => simp [hle] at hl; subst hl; simp
  | @let_ n t e rest he hsafe hrest ih =>
    intro tb hl
    simp only [lowerB, lowerS] at hl
    cases hle : lowerE cx e with
    | none => simp [hle, hsafe, hm] at hl
    | some re =>
      cases hlr : lowerB cx rest with
      | none => simp [hle, hlr, hsafe, hm] at hl
      | some tb' => simp [hle, hlr, hsafe, hm] at hl; subst hl; simp
  | @ite c t e hc ht he hne iht ihe =>
    intro tb hl
    rw [lowerB_single] at hl
    obtain ⟨rc, tt, ee, hlc, hlt, hle, hmk⟩ := lowerS_if hne hl
    have h1 := iht hlt
    have h2 := ihe hle
    rw [hmk h1]; simp [h2]
  | @guard c t rest hc ht hrest iht ihr =>
    intro tb hl
    simp only [lowerB] at hl
    cases hs1 : lowerS cx (.if_ c t []) with
    | none => simp [hs1] at hl
    | some x =>
      obtain ⟨rc, tt, ee, hlc, hlt, hle, hmk⟩ := lowerS_if (by simp) hs1
      have h1 := iht hlt
      have hee : ee = [] := by simpa [lowerB] using hle.symm
      subst hee
      rw [hmk h1] at hs1
      cases hlr : lowerB cx rest with
      | none => simp [hs1, hlr] at hl
      | some tr => simp [hs1, hlr] at hl; subst hl; simp

theorem sim_straight {ty : Types} {tp : TProg} {cx : Cx} (hT : cx.types = ty) (hm : cx.muts = []) {b : List Stmt}
    (hs : Straight b) :
    ∀ {tb : List TStmt}, lowerB cx b = some tb →
    ∀ {d : Nat} {env : Eval.Env} {tenv : Env} {p : Program} {s s' : EvalState} {fl : Eval.Flow},
      REnv ty env tenv → runM (execBlockD d env b) p s = .ok (fl, s') →
      ∃ n tfl, execBlock tp n tenv tb = some tfl ∧ RFlow ty fl tfl := by
  induction hs with
  | @ret e he =>
    intro tb hl d env tenv p s s' fl hr h
    simp only [lowerB, lowerS] at hl
    cases hle : lowerE cx e with
    | none => simp [hle] at hl
    | some re =>
      have hl' : tb = [TStmt.ret (wrapP re 0)] := by
        simp [hle] at hl
        exact hl.symm
      subst hl'
      clear hl
      cases d with
      | zero => exact (runM_failWith_ne (by simpa [execBlockD, depthExhausted] using h)).elim
      | succ d =>
        simp only [execBlockD] at h
        obtain ⟨fl0, s1, hst, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
        cases d with
        | zero => exact (runM_failWith_ne (by simpa [execStmtD, depthExhausted] using hst)).elim
        | succ d =>
          obtain ⟨v, s2, hv, rfl⟩ := ir_return_inv hst
          have h3 : runM (pure (Eval.Flow.ret v) : EvalM Eval.Flow) p s1 = .ok (fl, s') := h2
          obtain ⟨rfl, rfl⟩ := runM_pure_ok h3
          obtain ⟨n, tv, hen, hrv, -⟩ := sim_pure (tp := tp) hT he hle hr hv
          obtain ⟨n', hen'⟩ := evalE_wrap hen re.2 0
          refine ⟨n' + 2, .ret tv, ?_, RFlow.ret hrv⟩
          have hst' : execStmt tp (n' + 1) tenv (.ret (wrapP re 0)) = some (.ret tv) := by
            simp [execStmt, wrapP, hen']
          rw [execBlock_cons_other (n := n' + 1) hst' (by intro e h; cases h)]
  | @let_ n t e rest he hsafe hrest ih =>
    intro tb hl d env tenv p s s' fl hr h
    simp only [lowerB, lowerS] at hl
    cases hle : lowerE cx e with
    | none => simp [hle, hsafe, hm] at hl
    | some re =>
      cases hlr : lowerB cx rest with
      | none => simp [hle, hlr, hsafe, hm] at hl
      | some tb' =>
        simp [hle, hlr, hsafe, hm, annotFor] at hl
        obtain ⟨a, x, rfl, hx⟩ : ∃ a x, tb = TStmt.const n true a x :: tb' ∧
            (x = wrapP re 1 ∨ x = TExpr.cast (wrapP re 1) t) :=
          ⟨_, _, hl.symm, by split <;> simp⟩
        clear hl
        cases d with
        | zero => exact (runM_failWith_ne (by simpa [execBlockD, depthExhausted] using h)).elim
        | succ d =>
          simp only [execBlockD] at h
          obtain ⟨fl0, s1, hst, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
          cases d with
          | zero => exact (runM_failWith_ne (by simpa [execStmtD, depthExhausted] using hst)).elim
          | succ d =>
            obtain ⟨v, s0, s2, hv, rfl⟩ := ir_let_inv hst
            simp only at h2
            obtain ⟨n1, tv, hen, hrv, -⟩ := sim_pure (tp := tp) hT he hle hr hv
            have hx' : ∃ n2, evalE tp n2 tenv x = some tv := by
              obtain ⟨n', hen'⟩ := evalE_wrap hen re.2 1
              rcases hx with rfl | rfl
              · exact ⟨n', hen'⟩
              · exact ⟨n' + 1, by simpa [evalE, wrapP] using hen'⟩
            obtain ⟨n2, hx2⟩ := hx'
            have hr' : REnv ty ((n, Eval.coerce t v) :: env) ((n, tv) :: tenv) :=
              REnv.cons (Rep.coerce hsafe hrv) hr
            obtain ⟨n3, tfl, hb, hrf⟩ := ih hlr hr' h2
            have hs : execStmt tp (n2 + 1) tenv (.const n true a x) = some (.next ((n, tv) :: tenv)) := by
              simp [execStmt, hx2]
            refine ⟨max (n2 + 1) n3 + 1, tfl, ?_, hrf⟩
            rw [execBlock_cons_next (execStmt_mono (Nat.le_max_left _ _) hs)]
            exact execBlock_mono (Nat.le_max_right _ _) hb
  | @ite c t e hc ht he hne iht ihe =>
    intro tb hl d env tenv p s s' fl hr h
    rw [lowerB_single] at hl
    obtain ⟨rc, tt, ee, hlc, hlt, hle, hmk⟩ := lowerS_if hne hl
    have hn1 := straight_ne hm ht hlt
    have hn2 := straight_ne hm he hle
    have htb : tb = [.ifS (wrapP rc 0) tt (.blk ee)] := by
      have := hmk hn1
      rw [if_neg hn2] at this; exact this
    subst htb
    cases d with
    | zero => exact (runM_failWith_ne (by simpa [execBlockD, depthExhausted] using h)).elim
    | succ d =>
      have h1 := ir_block_single_inv h
      cases d with
      | zero => exact (runM_failWith_ne (by simpa [execStmtD, depthExhausted] using h1)).elim
      | succ d =>
      obtain ⟨n, tfl, hx, hrf⟩ := sim_if_stmt (tp := tp) hT hc hlc
        (BlockSim.scoped (fun hr hrun => iht hlt hr hrun))
        (BlockSim.elseBlk (fun hr hrun => ihe hle hr hrun)) hr h1
      exact ⟨n + 1, tfl, by rw [execBlock_single]; exact hx, hrf⟩
  | @guard c t rest hc ht hrest iht ihr =>
    intro tb hl d env tenv p s s' fl hr h
    simp only [lowerB] at hl
    cases hs1 : lowerS cx (.if_ c t []) with
    | none => simp [hs1] at hl
    | some x =>
      obtain ⟨rc, tt, ee, hlc, hlt, hle, hmk⟩ := lowerS_if (by simp) hs1
      have hn1 := straight_ne hm ht hlt
      have hee : ee = [] := by simpa [lowerB] using hle.symm
      subst hee
      have hx := hmk hn1
      rw [if_pos rfl] at hx
      subst hx
      cases hlr : lowerB cx rest with
      | none => simp [hs1, hlr] at hl
      | some tr =>
        have hs1' := hs1
        rw [hmk hn1, if_pos rfl] at hs1'
        simp [hs1', hlr] at hl
        subst hl
        cases d with
        | zero => exact (runM_failWith_ne (by simpa [execBlockD, depthExhausted] using h)).elim
        | succ d =>
          obtain ⟨fl0, s1, hst, hnext, hother⟩ := ir_block_cons_inv h
          cases d with
          | zero => exact (runM_failWith_ne (by simpa [execStmtD, depthExhausted] using hst)).elim
          | succ d =>
          obtain ⟨n, tfl, hx, hrf⟩ := sim_if_stmt (tp := tp) hT hc hlc
            (BlockSim.scoped (fun hr hrun => iht hlt hr hrun)) elseSim_none hr hst
          cases hrf with
          | next hr' =>
            obtain ⟨n3, tfl2, hb, hrf2⟩ := ihr hlr hr' (hnext _ rfl)
            refine ⟨max n n3 + 1, tfl2, ?_, hrf2⟩
            rw [execBlock_cons_next (execStmt_mono (Nat.le_max_left _ _) hx)]
            exact execBlock_mono (Nat.le_max_right _ _) hb
          | cont hr' =>
            obtain ⟨rfl, rfl⟩ := hother (by intro e h; cases h)
            exact ⟨n + 1, _, by rw [execBlock_cons_other hx (by intro e h; cases h)], RFlow.cont hr'⟩
          | ret hv =>
            obtain ⟨rfl, rfl⟩ := hother (by intro e h; cases h)
            exact ⟨n + 1, _, by rw [execBlock_cons_other hx (by intro e h; cases h)], RFlow.ret hv⟩


theorem muts_straight {b : List Stmt} (h : Straight b) : mutsB [] b = [] := by
  induction h with
  | ret _ => simp [mutsB, mutsS]
  | let_ _ _ _ ih => simpa [mutsB, mutsS] using ih
  | ite _ _ _ _ iht ihe => simp [mutsB, mutsS, iht, ihe]
  | guard _ _ _ iht ihr => simp [mutsB, mutsS, iht, ihr]

theorem lowerFn_inv {types : Types} {f : FnDecl} {tf : TFn} (h : lowerFn types f = some tf) :
    tf.decl = f ∧ lowerB { types, muts := mutsB [] f.body } f.body = some tf.body ∧
    (∀ pt ∈ f.params, Ty.safe pt.2 = true) ∧ Ty.safe f.ret = true := by
  unfold lowerFn at h
  dsimp only at h
  by_cases hc : ((!f.params.all fun x => Ty.safe x.2) || !Ty.safe f.ret ||
      !((localsOfBlock (f.params.map (·.1)).toArray f.body).toList.eraseDups.length ==
        (localsOfBlock (f.params.map (·.1)).toArray f.body).toList.length)) = true
  · rw [if_pos hc] at h; cases h
  · rw [if_neg hc] at h
    simp only [Bool.not_eq_true, Bool.or_eq_false_iff, Bool.not_eq_false'] at hc
    cases hb : lowerB { types := types, muts := mutsB [] f.body } f.body with
    | none => simp [hb] at h
    | some b =>
      simp only [hb, Option.some.injEq] at h
      subst h
      refine ⟨rfl, rfl, ?_, ?_⟩
      · intro pt hpt
        have := hc.1.1
        simp only [List.all_eq_true] at this
        exact this pt hpt
      · exact hc.1.2

theorem runM_try_inv {α : Type} {x : EvalM α} {h : Fault → EvalM α} {p : Program} {s : EvalState}
    {r : α × EvalState}
    (hr : runM (tryCatch x h) p s = .ok r) (hne : ∀ e s1 r', runM (h e) p s1 ≠ .ok r') :
    runM x p s = .ok r := by
  cases hx : runM x p s with
  | ok r' => rw [runM_try_ok _ _ p s r' hx] at hr; cases hr; rfl
  | error e => rw [runM_try_error _ _ p s e hx] at hr; exact (hne e s r hr).elim

theorem renv_params {ty : Types} :
    ∀ (ps : List (String × Ty)) (args : List Val) (targs : List TVal),
      (∀ pt ∈ ps, Ty.safe pt.2 = true) → RepL ty args targs → args.length = ps.length →
      REnv ty ((ps.zip args).map fun x => (x.1.1, Eval.coerce x.1.2 x.2))
        ((ps.map (·.1)).zip targs)
  | [], args, targs, _, hr, hl => by
    cases args with
    | nil => cases hr; exact REnv.nil
    | cons _ _ => simp at hl
  | (n, t) :: ps, args, targs, hs, hr, hl => by
    cases hr with
    | nil => simp at hl
    | cons hv hrest =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      exact REnv.cons (Rep.coerce (hs (n, t) (by simp)) hv)
        (renv_params ps _ _ (fun pt hpt => hs pt (List.mem_cons_of_mem _ hpt)) hrest hl)

/-- **The simulation, for the straight-line functions.** A function of the IR program
whose body is `let`s of pure expressions and a `return`, which the translator takes:
if the IR evaluator returns `v` on `args`, the tree evaluator returns a host value
representing `v` on the representing arguments. -/
theorem sim_call {ty : Types} {tp : TProg} {p : Program} {f : FnDecl} {tf : TFn}
    (hpf : p.fns[f.name]? = some f) (hlow : lowerFn ty f = some tf)
    (htp : tp.fns[f.name]? = some tf) (hS : Straight f.body)
    {args : List Val} {targs : List TVal} (hr : RepL ty args targs) {fuel : Nat} {v : Val}
    (h : evalCall p f.name args fuel = .ok v) :
    ∃ n tv, tsCall tp n f.name targs = some tv ∧ Rep ty v tv := by
  obtain ⟨hdecl, hlb, hsafe, hret⟩ := lowerFn_inv hlow
  unfold evalCall at h
  rw [hpf] at h
  dsimp only at h
  cases hres : ((callFnD (depthBound p fuel) f args).run p).run { fuel := fuel } with
  | error e => rw [hres] at h; cases h
  | ok r =>
    rw [hres] at h
    have hv : r.1 = v := Except.ok.inj h
    obtain ⟨D, hD⟩ : ∃ D, depthBound p fuel = D + 1 :=
      Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp (Nat.mul_pos (Nat.succ_pos _) (by omega)))
    rw [hD] at hres
    have hres' : runM (callFnD (D + 1) f args) p { fuel := fuel } = .ok r := hres
    simp only [callFnD] at hres'
    obtain ⟨u, s0, ht, h2⟩ := runM_bind_inv _ _ _ _ _ _ hres'
    by_cases hcnd : (f.params.length != args.length) = true
    · rw [if_pos hcnd] at h2
      obtain ⟨u2, s1, hc, -⟩ := runM_bind_inv _ _ _ _ _ _ h2
      exact (runM_failWith_ne hc).elim
    have hlen : f.params.length = args.length := by simpa using hcnd
    rw [if_neg hcnd] at h2
    have h4 := runM_try_inv h2 (fun e s1 r' hh => runM_throw_ne hh)
    cases D with
    | zero => exact (runM_failWith_ne (by simpa [runBodyD, depthExhausted] using h4)).elim
    | succ D =>
      simp only [runBodyD] at h4
      obtain ⟨fl, s2, hb, h5⟩ := runM_bind_inv _ _ _ _ _ _ h4
      cases fl with
      | next e => exact (runM_failWith_ne h5).elim
      | cont e => exact (runM_failWith_ne h5).elim
      | ret v0 =>
        have h6 : runM (pure (Eval.coerce f.ret v0) : EvalM Val) p s2 = .ok r := h5
        obtain ⟨hr0, -⟩ := runM_pure_ok h6
        have hlenT : targs.length = args.length := hr.length_eq.symm
        have henv := renv_params f.params args targs hsafe hr hlen.symm
        have hm : ({ types := ty, muts := mutsB [] f.body } : Cx).muts = [] := muts_straight hS
        obtain ⟨n, tfl, hex, hrf⟩ := sim_straight (tp := tp) rfl hm hS hlb henv hb
        cases hrf with
        | @ret _ tv0 hrv =>
          refine ⟨n + 1, tv0, ?_, ?_⟩
          · simp only [tsCall, callF, htp, hdecl]
            have : (f.params.map (·.1)).length = targs.length := by simp [hlen, hlenT]
            simp [this, hex]
          · rw [← hv, hr0]; exact Rep.coerce hret hrv

end Correctness.Target.TS

#print axioms Correctness.Target.TS.sim_pure
#print axioms Correctness.Target.TS.sim_straight
#print axioms Correctness.Target.TS.sim_call
