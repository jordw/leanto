import Correctness.Target.TS.Rep
import Correctness.Target.TS.IRInv
import Correctness.Target.TS.OpqLower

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
  | .string_append => some .add | .string_eq => some .eqq | .char_eq => some .eqq
  | .int_add => some .add | .int_sub => some .sub | .int_mul => some .mul
  | .int_eq => some .eqq | .int_lt => some .lt | .int_le => some .le
  | _ => none

/-- The binary primitives that are one call of a runtime function, and its name. -/
def rtOf : Prim → Option String
  | .nat_sub => some "natSub" | .nat_div => some "natDiv" | .nat_mod => some "natMod"
  | .int_div => some "intDiv" | .int_mod => some "intMod"
  | _ => none

/-- Unary and nullary primitives of the proved fragment. -/
inductive Prim1 : Prim → Prop
  | not : Prim1 .bool_not
  | ofNat : Prim1 .int_of_nat
  | fst : Prim1 .prod_fst
  | snd : Prim1 .prod_snd
  | toNat : Prim1 .int_to_nat
  | natAbs : Prim1 .int_nat_abs
  | eok : Prim1 .except_ok
  | eerr : Prim1 .except_error

def isProdMk : Prim → Bool
  | .prod_mk => true
  | _ => false

def isPrim1 : Prim → Bool
  | .bool_not | .int_of_nat | .prod_fst | .prod_snd
  | .int_to_nat | .int_nat_abs | .except_ok | .except_error => true
  | _ => false

/-- The lazy boolean operators. -/
def isAndOr : Prim → Bool
  | .bool_and | .bool_or => true
  | _ => false

/-- The name under which `ok` says that the primitive `op`, written as an `opq` node, is
covered: the host model `hostOf op` represents it (`HostGood`). It is not a function of the
program: no function has this name (`Covered`). -/
def opName (op : Prim) : Name := Name.mkStr (Name.mkSimple "$opq") op.name

/-- The host model of the primitive `op` represents it: on represented arguments, if the IR
primitive returns `v`, `hostOf op` returns a value that represents `v`. Proved for some
primitives (`Opq.lean`); for the others a hypothesis of the theorem that covers a function
using it. -/
def HostGood (ty : Types) (op : Prim) : Prop :=
  ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (vs : List Val)
    (ts : List TVal) (v : Val), vs.length = opArity op → RepL ty vs ts → runM (evalPrim ap op vs) p s = .ok (v, s') →
    ∃ t, hostOf op ts = some t ∧ Rep ty v t

/-- The expressions of the proved fragment. -/
inductive Pure (ty : Types) (ok : Name → Prop) : Expr → Prop
  | var (n : String) : Pure ty ok (.var n)
  | nat (n : Nat) : Pure ty ok (.lit (.nat n))
  | str (s : String) : Pure ty ok (.lit (.str s))
  | bool (b : Bool) : Pure ty ok (.lit (.bool b))
  | char (c : Char) : Pure ty ok (.lit (.char c))
  | unit : Pure ty ok (.lit .unit)
  | prim {op : Prim} {a b : Expr} {o : BinOp} (h : binOf op = some o) :
      Pure ty ok a → Pure ty ok b → Pure ty ok (.prim op [a, b])
  | rt2 {op : Prim} {a b : Expr} {f : String} (h : rtOf op = some f) :
      Pure ty ok a → Pure ty ok b → Pure ty ok (.prim op [a, b])
  | andOr {op : Prim} {a b : Expr} (h : op = .bool_and ∨ op = .bool_or) :
      Pure ty ok a → Pure ty ok b → Pure ty ok (.prim op [a, b])
  | un1 {op : Prim} {a : Expr} (h : Prim1 op) : Pure ty ok a → Pure ty ok (.prim op [a])
  | prodMk {a b : Expr} : Pure ty ok a → Pure ty ok b → Pure ty ok (.prim .prod_mk [a, b])
  | nil0 {op : Prim} (h : op = .array_empty) : Pure ty ok (.prim op [])
  | field (e : Expr) (f : String) : Pure ty ok e → Pure ty ok (.field e f)
  /-- A structure's constructor is named `mk` (see `Rep`). -/
  | construct (t : Name) (c : String) (fs : List (String × Expr)) :
      (∀ nm ps fl, ty.get? t = some (.struct nm ps fl) → c = "mk") →
      (∀ q ∈ fs, Leanto.Backend.TS.Check.fieldKind ty q.1 = .any) →
      (∀ q ∈ fs, Pure ty ok q.2) → Pure ty ok (.construct t c fs)
  /-- A call of a function the proof has already covered (`ok`), on pure arguments. -/
  | call (f : Name) (as : List Expr) : ok f → (∀ a ∈ as, Pure ty ok a) → Pure ty ok (.call f as)
  /-- A primitive written as an `opq` node whose host model is covered (`ok (opName op)`). -/
  | opq {op : Prim} {as : List Expr} : OpqOp op → ok (opName op) →
      (∀ a ∈ as, Pure ty ok a) → Pure ty ok (.prim op as)

theorem Rep.inv_nat {ty : Types} {n : Nat} {t : TVal} (h : Rep ty (.nat n) t) : t = .big n := by
  cases h; rfl

theorem Rep.inv_bool {ty : Types} {b : Bool} {t : TVal} (h : Rep ty (.bool b) t) : t = .bool b := by
  cases h; rfl

theorem Rep.inv_char {ty : Types} {c : Char} {t : TVal} (h : Rep ty (.char c) t) :
    t = .str (String.singleton c) := by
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

theorem primTpl_char_eq (ra rb : TExpr × Nat) :
    primTpl .char_eq [ra, rb] = some (.bin .eqq (wrapP ra 8) (wrapP rb 9), 8) := rfl

theorem primTpl_string_eq (ra rb : TExpr × Nat) :
    primTpl .string_eq [ra, rb] = some (.bin .eqq (wrapP ra 8) (wrapP rb 9), 8) := rfl

theorem primTpl_int_add (ra rb : TExpr × Nat) :
    primTpl .int_add [ra, rb] = some (.bin .add (wrapP ra 11) (wrapP rb 12), 11) := rfl
theorem primTpl_int_sub (ra rb : TExpr × Nat) :
    primTpl .int_sub [ra, rb] = some (.bin .sub (wrapP ra 11) (wrapP rb 12), 11) := rfl
theorem primTpl_int_mul (ra rb : TExpr × Nat) :
    primTpl .int_mul [ra, rb] = some (.bin .mul (wrapP ra 12) (wrapP rb 13), 12) := rfl
theorem primTpl_int_eq (ra rb : TExpr × Nat) :
    primTpl .int_eq [ra, rb] = some (.bin .eqq (wrapP ra 8) (wrapP rb 9), 8) := rfl
theorem primTpl_int_lt (ra rb : TExpr × Nat) :
    primTpl .int_lt [ra, rb] = some (.bin .lt (wrapP ra 9) (wrapP rb 10), 9) := rfl
theorem primTpl_int_le (ra rb : TExpr × Nat) :
    primTpl .int_le [ra, rb] = some (.bin .le (wrapP ra 9) (wrapP rb 10), 9) := rfl

theorem Rep.big_of_intV {ty : Types} {a : Val} {x : Int} {ta : TVal} (hr : Rep ty a ta)
    (hi : IntV a x) : ta = .big x := by
  rcases hi with rfl | ⟨n, rfl, rfl⟩
  · cases hr; rfl
  · cases hr; rfl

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
    | (rw [primTpl_char_eq] at h; exact ⟨_, (Option.some.inj h).symm⟩)
    | (rw [primTpl_int_add] at h; exact ⟨_, (Option.some.inj h).symm⟩)
    | (rw [primTpl_int_sub] at h; exact ⟨_, (Option.some.inj h).symm⟩)
    | (rw [primTpl_int_mul] at h; exact ⟨_, (Option.some.inj h).symm⟩)
    | (rw [primTpl_int_eq] at h; exact ⟨_, (Option.some.inj h).symm⟩)
    | (rw [primTpl_int_lt] at h; exact ⟨_, (Option.some.inj h).symm⟩)
    | (rw [primTpl_int_le] at h; exact ⟨_, (Option.some.inj h).symm⟩)

/-- What a binary primitive of the fragment gives, and the host operator on the
representing values gives the representing value. -/
theorem prim_sem {ty : Types} {ap : Val → List Val → EvalM Val} {op : Prim} {o : BinOp}
    (ho : binOf op = some o) {p : Program} {s s' : EvalState} {a b v : Val} {ta tb : TVal}
    (ha : Rep ty a ta) (hb : Rep ty b tb)
    (h : runM (evalPrimArms ap op [a, b]) p s = .ok (v, s')) :
    ∃ tv, binOp o ta tb = some tv ∧ Rep ty v tv ∧ s' = s := by
  cases op <;> simp only [binOf, reduceCtorEq, Option.some.injEq] at ho <;> subst ho
  case nat_add =>
    obtain ⟨x, y, rfl, rfl, rfl, rfl⟩ := arms_nat_add h
    rw [ha.inv_nat, hb.inv_nat]
    exact ⟨(.big ((x + y : Nat) : Int)), by simp [binOp], Rep.nat _, rfl⟩
  case nat_eq =>
    obtain ⟨x, y, rfl, rfl, rfl, rfl⟩ := arms_nat_eq h
    rw [ha.inv_nat, hb.inv_nat]
    exact ⟨(.bool (decide (x = y))), by simp [binOp, strictEq, Int.natCast_inj], Rep.bool _, rfl⟩
  case nat_le =>
    obtain ⟨x, y, rfl, rfl, rfl, rfl⟩ := arms_nat_le h
    rw [ha.inv_nat, hb.inv_nat]
    exact ⟨(.bool (decide (x ≤ y))), by simp [binOp], Rep.bool _, rfl⟩
  case nat_lt =>
    obtain ⟨x, y, rfl, rfl, rfl, rfl⟩ := arms_nat_lt h
    rw [ha.inv_nat, hb.inv_nat]
    exact ⟨(.bool (decide (x < y))), by simp [binOp], Rep.bool _, rfl⟩
  case nat_mul =>
    obtain ⟨x, y, rfl, rfl, rfl, rfl⟩ := arms_nat_mul h
    rw [ha.inv_nat, hb.inv_nat]
    exact ⟨(.big ((x * y : Nat) : Int)), by simp [binOp], Rep.nat _, rfl⟩
  case string_append =>
    obtain ⟨x, y, rfl, rfl, rfl, rfl⟩ := arms_string_append h
    rw [ha.inv_str, hb.inv_str]
    exact ⟨(.str (x ++ y)), by simp [binOp], Rep.str _, rfl⟩
  case string_eq =>
    obtain ⟨x, y, rfl, rfl, rfl, rfl⟩ := arms_string_eq h
    rw [ha.inv_str, hb.inv_str]
    exact ⟨(.bool (decide (x = y))), by simp [binOp, strictEq]; exact Bool.eq_iff_iff.mpr (by simp), Rep.bool _, rfl⟩
  case char_eq =>
    obtain ⟨x, y, rfl, rfl, rfl, rfl⟩ := arms_char_eq h
    rw [ha.inv_char, hb.inv_char]
    have hs : (String.singleton x == String.singleton y) = decide (x = y) := by
      by_cases hxy : x = y
      · subst hxy; simp
      · have hne : String.singleton x ≠ String.singleton y := fun h =>
          hxy (by simpa using congrArg String.toList h)
        simp [hxy, hne]
    exact ⟨.bool (decide (x = y)), by simp [binOp, strictEq, hs], Rep.bool _, rfl⟩
  case int_add =>
    obtain ⟨x, y, hx, hy, rfl, rfl⟩ := arms_int_add h
    rw [ha.big_of_intV hx, hb.big_of_intV hy]
    exact ⟨.big (x + y), by simp [binOp], Rep.int _, rfl⟩
  case int_sub =>
    obtain ⟨x, y, hx, hy, rfl, rfl⟩ := arms_int_sub h
    rw [ha.big_of_intV hx, hb.big_of_intV hy]
    exact ⟨.big (x - y), by simp [binOp], Rep.int _, rfl⟩
  case int_mul =>
    obtain ⟨x, y, hx, hy, rfl, rfl⟩ := arms_int_mul h
    rw [ha.big_of_intV hx, hb.big_of_intV hy]
    exact ⟨.big (x * y), by simp [binOp], Rep.int _, rfl⟩
  case int_eq =>
    obtain ⟨x, y, hx, hy, rfl, rfl⟩ := arms_int_eq h
    rw [ha.big_of_intV hx, hb.big_of_intV hy]
    exact ⟨.bool (decide (x = y)), by simp [binOp, strictEq], Rep.bool _, rfl⟩
  case int_lt =>
    obtain ⟨x, y, hx, hy, rfl, rfl⟩ := arms_int_lt h
    rw [ha.big_of_intV hx, hb.big_of_intV hy]
    exact ⟨.bool (decide (x < y)), by simp [binOp], Rep.bool _, rfl⟩
  case int_le =>
    obtain ⟨x, y, hx, hy, rfl, rfl⟩ := arms_int_le h
    rw [ha.big_of_intV hx, hb.big_of_intV hy]
    exact ⟨.bool (decide (x ≤ y)), by simp [binOp], Rep.bool _, rfl⟩

theorem rtOf_not_bool {op : Prim} {f : String} (ho : rtOf op = some f) :
    op ≠ .bool_and ∧ op ≠ .bool_or := by
  cases op <;> simp [rtOf] at ho ⊢

theorem primTpl_rt2 {op : Prim} {f : String} (ho : rtOf op = some f) {ra rb r : TExpr × Nat}
    (h : primTpl op [ra, rb] = some r) :
    r = (.rt f [wrapP ra 1, wrapP rb 1], 19) := by
  cases op <;> simp only [rtOf, reduceCtorEq, Option.some.injEq] at ho <;> subst ho <;>
    exact (Option.some.inj h).symm

/-- What a runtime-call primitive gives, and the runtime function on the representing values
gives the representing value. -/
theorem rt2_sem {ty : Types} {ap : Val → List Val → EvalM Val} {op : Prim} {f : String}
    (ho : rtOf op = some f) {p : Program} {s s' : EvalState} {a b v : Val} {ta tb : TVal}
    (ha : Rep ty a ta) (hb : Rep ty b tb)
    (h : runM (evalPrimArms ap op [a, b]) p s = .ok (v, s')) :
    ∃ tv, rtCall f [ta, tb] = some tv ∧ Rep ty v tv ∧ s' = s := by
  cases op <;> simp only [rtOf, reduceCtorEq, Option.some.injEq] at ho <;> subst ho
  case nat_sub =>
    obtain ⟨x, y, rfl, rfl, rfl, rfl⟩ := arms_nat_sub h
    rw [ha.inv_nat, hb.inv_nat]
    exact ⟨.big ((x - y : Nat) : Int), by simp [rtCall, Correctness.Runtime.TS.natSub_correct],
      Rep.nat _, rfl⟩
  case nat_div =>
    obtain ⟨x, y, rfl, rfl, rfl, rfl⟩ := arms_nat_div h
    rw [ha.inv_nat, hb.inv_nat]
    exact ⟨.big ((x / y : Nat) : Int), by simp [rtCall, Correctness.Runtime.TS.natDiv_correct],
      Rep.nat _, rfl⟩
  case nat_mod =>
    obtain ⟨x, y, rfl, rfl, rfl, rfl⟩ := arms_nat_mod h
    rw [ha.inv_nat, hb.inv_nat]
    exact ⟨.big ((x % y : Nat) : Int), by simp [rtCall, Correctness.Runtime.TS.natMod_correct],
      Rep.nat _, rfl⟩
  case int_div =>
    obtain ⟨x, y, hx, hy, rfl, rfl⟩ := arms_int_div h
    rw [ha.big_of_intV hx, hb.big_of_intV hy]
    exact ⟨.big (x / y), by simp [rtCall, Correctness.Runtime.TS.intDiv_correct], Rep.int _, rfl⟩
  case int_mod =>
    obtain ⟨x, y, hx, hy, rfl, rfl⟩ := arms_int_mod h
    rw [ha.big_of_intV hx, hb.big_of_intV hy]
    exact ⟨.big (x % y), by simp [rtCall, Correctness.Runtime.TS.intMod_correct], Rep.int _, rfl⟩

theorem evalEs_two {tp : TProg} {k : Nat} {env : Env} {x y : TExpr} {a b : TVal}
    (hx : evalE tp k env x = some a) (hy : evalE tp k env y = some b) :
    evalEs tp (k + 2) env [x, y] = some [a, b] := by
  cases k with
  | zero => simp [evalE] at hx
  | succ k =>
    have hx' := evalE_mono (Nat.le_succ _) hx
    simp [evalEs, hx', hy]

theorem lowerE_prim1 {cx : Cx} {op : Prim} {a : Expr} {r : TExpr × Nat}
    (h : lowerE cx (.prim op [a]) = some r) :
    ∃ ra, lowerE cx a = some ra ∧ primTpl op [ra] = some r := by
  simp only [lowerE, lowerEs] at h
  cases ha : lowerE cx a with
  | none => simp [ha] at h
  | some ra =>
    simp [ha] at h
    exact ⟨ra, rfl, h⟩

theorem lowerE_prim0 {cx : Cx} {op : Prim} (ho : op = .array_empty) {r : TExpr × Nat}
    (h : lowerE cx (.prim op []) = some r) : r = (.arr [], 20) := by
  simp only [lowerE, lowerEs] at h
  change primTpl op [] = some r at h
  subst ho
  rw [show primTpl .array_empty [] = some (.arr [], 20) from rfl] at h
  exact (Option.some.inj h).symm

theorem evalEs_one {tp : TProg} {k : Nat} {env : Env} {x : TExpr} {a : TVal}
    (hx : evalE tp k env x = some a) : evalEs tp (k + 2) env [x] = some [a] := by
  have hx' := evalE_mono (Nat.le_succ _) hx
  simp [evalEs, hx']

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

theorem boolOf_ok {v : Val} {b : Bool} {p : Program} {s s1 : EvalState}
    (h : runM (boolOf v) p s = .ok (b, s1)) : v = .bool b ∧ s1 = s := by
  cases v <;> simp only [boolOf] at h <;> first
    | (cases h; exact ⟨rfl, rfl⟩)
    | exact (runM_failWith_ne h).elim

theorem ir_and_inv {d : Nat} {env : Eval.Env} {a b : Expr} {p : Program} {s s' : EvalState} {v : Val}
    (h : runM (evalExprD (d + 1) env (.prim .bool_and [a, b])) p s = .ok (v, s')) :
    ∃ x s1, runM (evalExprD d env a) p s = .ok (.bool x, s1) ∧
      ((x = true ∧ ∃ y s3, runM (evalExprD d env b) p s1 = .ok (.bool y, s3) ∧ v = .bool y) ∨
       (x = false ∧ v = .bool false)) := by
  simp only [evalExprD] at h
  obtain ⟨va, s1, hva, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  obtain ⟨c, s2, hc, h3⟩ := runM_bind_inv _ _ _ _ _ _ h2
  obtain ⟨rfl, rfl⟩ := boolOf_ok hc
  refine ⟨c, _, hva, ?_⟩
  cases c with
  | false =>
    simp only [Bool.false_eq_true, if_false] at h3
    obtain ⟨rfl, -⟩ := runM_pure_ok h3
    exact Or.inr ⟨rfl, rfl⟩
  | true =>
    simp only [if_true] at h3
    obtain ⟨vb, s4, hvb, h4⟩ := runM_bind_inv _ _ _ _ _ _ h3
    obtain ⟨y, s5, hy, h5⟩ := runM_bind_inv _ _ _ _ _ _ h4
    obtain ⟨rfl, rfl⟩ := boolOf_ok hy
    obtain ⟨rfl, -⟩ := runM_pure_ok h5
    exact Or.inl ⟨rfl, _, _, hvb, rfl⟩

theorem ir_or_inv {d : Nat} {env : Eval.Env} {a b : Expr} {p : Program} {s s' : EvalState} {v : Val}
    (h : runM (evalExprD (d + 1) env (.prim .bool_or [a, b])) p s = .ok (v, s')) :
    ∃ x s1, runM (evalExprD d env a) p s = .ok (.bool x, s1) ∧
      ((x = false ∧ ∃ y s3, runM (evalExprD d env b) p s1 = .ok (.bool y, s3) ∧ v = .bool y) ∨
       (x = true ∧ v = .bool true)) := by
  simp only [evalExprD] at h
  obtain ⟨va, s1, hva, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  obtain ⟨c, s2, hc, h3⟩ := runM_bind_inv _ _ _ _ _ _ h2
  obtain ⟨rfl, rfl⟩ := boolOf_ok hc
  refine ⟨c, _, hva, ?_⟩
  cases c with
  | true =>
    simp only [if_true] at h3
    obtain ⟨rfl, -⟩ := runM_pure_ok h3
    exact Or.inr ⟨rfl, rfl⟩
  | false =>
    simp only [Bool.false_eq_true, if_false] at h3
    obtain ⟨vb, s4, hvb, h4⟩ := runM_bind_inv _ _ _ _ _ _ h3
    obtain ⟨y, s5, hy, h5⟩ := runM_bind_inv _ _ _ _ _ _ h4
    obtain ⟨rfl, rfl⟩ := boolOf_ok hy
    obtain ⟨rfl, -⟩ := runM_pure_ok h5
    exact Or.inl ⟨rfl, _, _, hvb, rfl⟩

theorem primTpl_and (ra rb : TExpr × Nat) :
    primTpl .bool_and [ra, rb] = some (.bin .and (wrapP ra 4) (wrapP rb 5), 4) := rfl
theorem primTpl_or (ra rb : TExpr × Nat) :
    primTpl .bool_or [ra, rb] = some (.bin .or (wrapP ra 3) (wrapP rb 4), 3) := rfl

/-- A function `f` of the program is simulated by its tree at call depth `k`: if the IR
call `callFnD k` returns a value on represented arguments, the tree's call returns
a value representing it. -/
def CalleeSim (ty : Types) (tp : TProg) (p : Program) (f : Name) (k : Nat) : Prop :=
  ∀ {dec : FnDecl} {args : List Val} {targs : List TVal} {s s' : EvalState} {v : Val},
    p.fns[f]? = some dec → RepL ty args targs → runM (callFnD k dec args) p s = .ok (v, s') →
    ∃ n tv, callF tp n f targs = some tv ∧ Rep ty v tv

/-- Every function of `ok` is simulated at every call depth below `d`, and the primitives
`ok` names (`opName`) are represented by their host model. -/
structure CallsOK (ty : Types) (tp : TProg) (p : Program) (ok : Name → Prop) (d : Nat) : Prop where
  calls : ∀ k, k < d → ∀ f, ok f → CalleeSim ty tp p f k
  host : ∀ op, OpqOp op → ok (opName op) → HostGood ty op

instance {ty : Types} {tp : TProg} {p : Program} {ok : Name → Prop} {d : Nat} :
    CoeFun (CallsOK ty tp p ok d) (fun _ => ∀ k, k < d → ∀ f, ok f → CalleeSim ty tp p f k) :=
  ⟨CallsOK.calls⟩

theorem CallsOK.mono {ty : Types} {tp : TProg} {p : Program} {ok : Name → Prop} {d d' : Nat}
    (h : CallsOK ty tp p ok d) (hd : d' ≤ d) : CallsOK ty tp p ok d' :=
  ⟨fun k hk f hf => h.calls k (Nat.lt_of_lt_of_le hk hd) f hf, h.host⟩

/-- The statement `sim_pure` proves of one expression. -/
def SimE (ty : Types) (tp : TProg) (p : Program) (ok : Name → Prop) (cx : Cx) (e : Expr) : Prop :=
  ∀ {te : TExpr} {pr : Nat}, lowerE cx e = some (te, pr) →
    ∀ {d : Nat} {env : Eval.Env} {tenv : Env} {s s' : EvalState} {v : Val},
      CallsOK ty tp p ok d → REnv ty env tenv → runM (evalExprD d env e) p s = .ok (v, s') →
      ∃ n tv, evalE tp n tenv te = some tv ∧ Rep ty v tv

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

/-- Fields named as `RepF` names them, each value represented, with no statement of kinds
(what a construction on this path, or a parallel assignment, gives). -/
inductive RepFV (ty : Types) : List (String × Val) → List (String × TVal) → Prop
  | nil : RepFV ty [] []
  | cons {n : String} {v : Val} {t : TVal} {vs : List (String × Val)} {ts : List (String × TVal)}
      (hn : n ≠ "tag_") :
      Rep ty v t → RepFV ty vs ts → RepFV ty ((n, v) :: vs) ((Leanto.Backend.Common.fieldId n, t) :: ts)

/-- Fields whose names are all of kind `any` (`fieldKind`) are a record's fields. -/
theorem RepFV.toRepF {ty : Types} : ∀ {vs : List (String × Val)} {ts : List (String × TVal)},
    RepFV ty vs ts → (∀ q ∈ vs, Leanto.Backend.TS.Check.fieldKind ty q.1 = .any) → RepF ty vs ts
  | _, _, .nil, _ => RepF.nil
  | _, _, .cons hn hv hr, hk => by
    have h0 := hk _ (List.mem_cons_self ..)
    exact RepF.cons hn hv (by rw [h0]; trivial) (by rw [h0]; trivial)
      (RepFV.toRepF hr fun q hq => hk q (List.mem_cons_of_mem _ hq))

theorem RepFV.vals {ty : Types} : ∀ {vs : List (String × Val)} {tfs : List (String × TVal)},
    RepFV ty vs tfs → RepL ty (vs.map (·.2)) (tfs.map (·.2))
  | _, _, .nil => RepL.nil
  | _, _, .cons _ hv hr => RepL.cons hv (RepFV.vals hr)

theorem RepFV.names {ty : Types} : ∀ {vs : List (String × Val)} {tfs : List (String × TVal)},
    RepFV ty vs tfs → ∀ q ∈ vs, q.1 ≠ "tag_"
  | _, _, .nil, _, hq => by cases hq
  | _, _, .cons hn _ hr, q, hq => by
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hn
    · exact RepFV.names hr q hq

theorem sim_fields {ty : Types} {tp : TProg} {p : Program} {ok : Name → Prop} {cx : Cx} :
    ∀ (fs : List (String × Expr)), (∀ q ∈ fs, SimE ty tp p ok cx q.2) →
    ∀ {ps : List (String × TExpr)}, lowerFields cx fs = some ps →
    ∀ {d : Nat} {env : Eval.Env} {tenv : Env} {s s' : EvalState} {vs : List (String × Val)},
      CallsOK ty tp p ok d → REnv ty env tenv →
      runM (fs.mapM fun q => do pure (q.1, ← evalExprD d env q.2) : EvalM (List (String × Val))) p s
        = .ok (vs, s') →
      ∃ n tfs, evalProps tp n tenv ps = some tfs ∧ RepFV ty vs tfs ∧ vs.map (·.1) = fs.map (·.1)
  | [], _, ps, hl, d, env, tenv, s, s', vs, hc, hr, h => by
    simp only [lowerFields, Option.some.injEq] at hl
    subst hl
    simp only [List.mapM_nil] at h
    obtain ⟨rfl, rfl⟩ := runM_pure_ok h
    exact ⟨1, [], rfl, RepFV.nil, rfl⟩
  | (n, e) :: fs, hS, ps, hl, d, env, tenv, s, s', vs, hc, hr, h => by
    obtain ⟨hnt, x, xs, hx, hxs, rfl⟩ := lowerFields_cons hl
    simp only [List.mapM_cons] at h
    obtain ⟨a, s1, ha, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
    obtain ⟨v, s2, hv, ha'⟩ := runM_bind_inv _ _ _ _ _ _ ha
    obtain ⟨rfl, rfl⟩ := runM_pure_ok ha'
    obtain ⟨rest, s3, hrest, h3⟩ := runM_bind_inv _ _ _ _ _ _ h2
    obtain ⟨rfl, rfl⟩ := runM_pure_ok h3
    obtain ⟨n1, tv, he1, hrv⟩ := hS (n, e) (by simp) hx hc hr hv
    obtain ⟨n2, tfs, hps, hrf, hnm⟩ := sim_fields fs (fun q hq => hS q (by simp [hq])) hxs hc hr hrest
    obtain ⟨n1', he1'⟩ := evalE_wrap he1 x.2 1
    have a1 : evalE tp (max n1' n2) tenv (wrapP x 1) = some tv :=
      evalE_mono (Nat.le_max_left n1' n2) he1'
    have a2 := evalProps_mono (Nat.le_max_right n1' n2) hps
    refine ⟨max n1' n2 + 1, _, ?_, RepFV.cons hnt hrv hrf, by simp [hnm]⟩
    show (do let v ← evalE tp (max n1' n2) tenv (wrapP x 1)
             let vs ← evalProps tp (max n1' n2) tenv xs
             some ((Leanto.Backend.Common.fieldId n, v) :: vs)) = _
    rw [a1, a2]; rfl


theorem lowerEs_cons {cx : Cx} {a : Expr} {as : List Expr} {rs : List (TExpr × Nat)}
    (h : lowerEs cx (a :: as) = some rs) :
    ∃ x xs, lowerE cx a = some x ∧ lowerEs cx as = some xs ∧ rs = x :: xs := by
  simp only [lowerEs] at h
  cases hx : lowerE cx a with
  | none => simp [hx] at h
  | some x =>
    cases hxs : lowerEs cx as with
    | none => simp [hx, hxs] at h
    | some xs => simp [hx, hxs] at h; exact ⟨x, xs, rfl, rfl, h.symm⟩

/-- The argument list of a call: each argument simulated, the list of values represented. -/
theorem sim_args {ty : Types} {tp : TProg} {p : Program} {ok : Name → Prop} {cx : Cx} :
    ∀ (as : List Expr), (∀ a ∈ as, SimE ty tp p ok cx a) →
    ∀ {rs : List (TExpr × Nat)}, lowerEs cx as = some rs →
    ∀ {d : Nat} {env : Eval.Env} {tenv : Env} {s s' : EvalState} {vs : List Val},
      CallsOK ty tp p ok d → REnv ty env tenv →
      runM (as.mapM (evalExprD d env)) p s = .ok (vs, s') →
      ∃ n tvs, evalEs tp n tenv (rs.map (wrapP · 1)) = some tvs ∧ RepL ty vs tvs
  | [], _, rs, hl, d, env, tenv, s, s', vs, hk, hr, h => by
    simp only [lowerEs, Option.some.injEq] at hl
    subst hl
    simp only [List.mapM_nil] at h
    obtain ⟨rfl, rfl⟩ := runM_pure_ok h
    exact ⟨1, [], rfl, RepL.nil⟩
  | a :: as, hS, rs, hl, d, env, tenv, s, s', vs, hk, hr, h => by
    obtain ⟨x, xs, hx, hxs, rfl⟩ := lowerEs_cons hl
    simp only [List.mapM_cons] at h
    obtain ⟨va, s1, hva, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
    obtain ⟨rest, s2, hrest, h3⟩ := runM_bind_inv _ _ _ _ _ _ h2
    obtain ⟨rfl, rfl⟩ := runM_pure_ok h3
    obtain ⟨n1, tv, he1, hrv⟩ := hS a (by simp) hx hk hr hva
    obtain ⟨n2, tvs, hes, hrs⟩ := sim_args as (fun q hq => hS q (by simp [hq])) hxs hk hr hrest
    obtain ⟨n1', he1'⟩ := evalE_wrap he1 x.2 1
    have a1 : evalE tp (max n1' n2) tenv (wrapP x 1) = some tv :=
      evalE_mono (Nat.le_max_left n1' n2) he1'
    have a2 := evalEs_mono (Nat.le_max_right n1' n2) hes
    refine ⟨max n1' n2 + 1, tv :: tvs, ?_, RepL.cons hrv hrs⟩
    show (do let v ← evalE tp (max n1' n2) tenv (wrapP x 1)
             let vs ← evalEs tp (max n1' n2) tenv (xs.map (wrapP · 1))
             some (v :: vs)) = _
    rw [a1, a2]; rfl

theorem evalE_argOf {tp : TProg} {env : Env} {r : TExpr × Nat} {a : TExpr} (ha : ArgOf r a)
    {n : Nat} {t : TVal} (h : evalE tp n env r.1 = some t) : ∃ n', evalE tp n' env a = some t := by
  obtain ⟨m, rfl | rfl⟩ := ha
  · exact evalE_wrap h r.2 m
  · obtain ⟨n', h'⟩ := evalE_wrap h r.2 m
    exact ⟨n' + 1, by simpa [evalE, wrapP] using h'⟩

/-- The operands of a primitive written as an `opq` node: each simulated, the trees the node
holds (the lowered operands in their parentheses) evaluate to the values that represent them. -/
theorem sim_argsOf {ty : Types} {tp : TProg} {p : Program} {ok : Name → Prop} {cx : Cx} :
    ∀ (as : List Expr), (∀ a ∈ as, SimE ty tp p ok cx a) →
    ∀ {rs : List (TExpr × Nat)} {args : List TExpr}, lowerEs cx as = some rs → ArgsOf rs args →
    ∀ {d : Nat} {env : Eval.Env} {tenv : Env} {s s' : EvalState} {vs : List Val},
      CallsOK ty tp p ok d → REnv ty env tenv →
      runM (as.mapM (evalExprD d env)) p s = .ok (vs, s') →
      ∃ n tvs, evalEs tp n tenv args = some tvs ∧ RepL ty vs tvs
  | [], _, rs, args, hl, hA, d, env, tenv, s, s', vs, hk, hr, h => by
    simp only [lowerEs, Option.some.injEq] at hl
    subst hl
    cases args with
    | cons _ _ => exact hA.elim
    | nil =>
      simp only [List.mapM_nil] at h
      obtain ⟨rfl, rfl⟩ := runM_pure_ok h
      exact ⟨1, [], rfl, RepL.nil⟩
  | a :: as, hS, rs, args, hl, hA, d, env, tenv, s, s', vs, hk, hr, h => by
    obtain ⟨x, xs, hx, hxs, rfl⟩ := lowerEs_cons hl
    cases args with
    | nil => exact hA.elim
    | cons t ts =>
      obtain ⟨hAx, hAs⟩ := hA
      simp only [List.mapM_cons] at h
      obtain ⟨va, s1, hva, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
      obtain ⟨rest, s2, hrest, h3⟩ := runM_bind_inv _ _ _ _ _ _ h2
      obtain ⟨rfl, rfl⟩ := runM_pure_ok h3
      obtain ⟨n1, tv, he1, hrv⟩ := hS a (by simp) hx hk hr hva
      obtain ⟨n2, tvs, hes, hrs⟩ := sim_argsOf as (fun q hq => hS q (by simp [hq])) hxs hAs hk hr hrest
      obtain ⟨n1', he1'⟩ := evalE_argOf hAx he1
      have a1 : evalE tp (max n1' n2) tenv t = some tv := evalE_mono (Nat.le_max_left n1' n2) he1'
      have a2 := evalEs_mono (Nat.le_max_right n1' n2) hes
      refine ⟨max n1' n2 + 1, tv :: tvs, ?_, RepL.cons hrv hrs⟩
      show (do let v ← evalE tp (max n1' n2) tenv t
               let vs ← evalEs tp (max n1' n2) tenv ts
               some (v :: vs)) = _
      rw [a1, a2]; rfl

theorem mapM_eval_length {f : Expr → EvalM Val} {p : Program} :
    ∀ {as : List Expr} {s s' : EvalState} {vs : List Val},
    runM (as.mapM f) p s = .ok (vs, s') → vs.length = as.length
  | [], s, s', vs, h => by
    simp only [List.mapM_nil] at h
    obtain ⟨rfl, -⟩ := runM_pure_ok h
    rfl
  | a :: as, s, s', vs, h => by
    simp only [List.mapM_cons] at h
    obtain ⟨va, s1, hva, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
    obtain ⟨rest, s2, hrest, h3⟩ := runM_bind_inv _ _ _ _ _ _ h2
    obtain ⟨rfl, -⟩ := runM_pure_ok h3
    simp [mapM_eval_length hrest]

theorem opq_eager {op : Prim} (h : OpqOp op) : op ≠ .bool_and ∧ op ≠ .bool_or := by
  constructor <;> (rintro rfl; revert h; decide)

theorem lowerE_call {cx : Cx} {f : Name} {as : List Expr} {r : TExpr × Nat}
    (h : lowerE cx (.call f as) = some r) :
    ∃ rs, lowerEs cx as = some rs ∧ r = (.call f (rs.map (wrapP · 1)), 19) := by
  simp only [lowerE] at h
  cases hrs : lowerEs cx as with
  | none => simp [hrs] at h
  | some rs => simp [hrs] at h; exact ⟨rs, rfl, h.symm⟩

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
  | struct _ _ hr => obtain ⟨tw, h1, h2⟩ := hr.lookup hf hw; exact ⟨_, _, tw, rfl, h1, h2⟩
  | enum => simp [List.lookup] at hw
  | union _ _ _ hr => obtain ⟨tw, h1, h2⟩ := hr.lookup hf hw; exact ⟨_, _, tw, rfl, h1, h2⟩

/-- `Rep.rec_inv`, with the kind of the field's name. -/
theorem Rep.recK_inv {ty : Types} {n : Name} {c : String} {fs : List (String × Val)} {t : TVal}
    (h : Rep ty (.rec_ n c fs) t) {f : String} {w : Val} (hw : fs.lookup f = some w) (hf : f ≠ "tag_") :
    ∃ tag tfs tw, t = .obj tag tfs ∧ tfs.lookup (Leanto.Backend.Common.fieldId f) = some tw ∧
      Rep ty w tw ∧ K.KOk (Leanto.Backend.TS.Check.fieldKind ty f) tw ∧
      K.KV (Leanto.Backend.TS.Check.fieldKind ty f) w := by
  cases h with
  | struct _ _ hr => obtain ⟨tw, h1, h2⟩ := hr.lookupK hf hw; exact ⟨_, _, tw, rfl, h1, h2⟩
  | enum => simp [List.lookup] at hw
  | union _ _ _ hr => obtain ⟨tw, h1, h2⟩ := hr.lookupK hf hw; exact ⟨_, _, tw, rfl, h1, h2⟩

theorem sim_pure {ty : Types} {tp : TProg} {p : Program} {ok : Name → Prop} {cx : Cx}
    (hT : cx.types = ty) {e : Expr} (hp : Pure ty ok e) : SimE ty tp p ok cx e := by
  induction hp with
  | var n =>
    intro te pr hl d env tenv s s' v hk hr h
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
             exact ⟨1, t, by simpa [evalE] using ht, hw⟩)
  | nat n =>
    intro te pr hl d env tenv s s' v hk hr h
    simp only [lowerE, lowerLit, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    cases d with
    | zero => exact (runM_failWith_ne (by simpa [evalExprD, depthExhausted] using h)).elim
    | succ d =>
      simp only [evalExprD] at h
      obtain ⟨rfl, rfl⟩ := runM_pure_ok h
      exact ⟨1, .big n, by simp [evalE], Rep.nat n⟩
  | str x =>
    intro te pr hl d env tenv s s' v hk hr h
    simp only [lowerE, lowerLit, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    cases d with
    | zero => exact (runM_failWith_ne (by simpa [evalExprD, depthExhausted] using h)).elim
    | succ d =>
      simp only [evalExprD] at h
      obtain ⟨rfl, rfl⟩ := runM_pure_ok h
      exact ⟨1, .str x, by simp [evalE], Rep.str x⟩
  | bool x =>
    intro te pr hl d env tenv s s' v hk hr h
    simp only [lowerE, lowerLit, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    cases d with
    | zero => exact (runM_failWith_ne (by simpa [evalExprD, depthExhausted] using h)).elim
    | succ d =>
      simp only [evalExprD] at h
      obtain ⟨rfl, rfl⟩ := runM_pure_ok h
      exact ⟨1, .bool x, by simp [evalE], Rep.bool x⟩
  | char x =>
    intro te pr hl d env tenv s s' v hk hr h
    simp only [lowerE, lowerLit, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    cases d with
    | zero => exact (runM_failWith_ne (by simpa [evalExprD, depthExhausted] using h)).elim
    | succ d =>
      simp only [evalExprD] at h
      obtain ⟨rfl, rfl⟩ := runM_pure_ok h
      exact ⟨1, .str (String.singleton x), by simp [evalE], Rep.char x⟩
  | unit =>
    intro te pr hl d env tenv s s' v hk hr h
    simp only [lowerE, lowerLit, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    cases d with
    | zero => exact (runM_failWith_ne (by simpa [evalExprD, depthExhausted] using h)).elim
    | succ d =>
      simp only [evalExprD] at h
      obtain ⟨rfl, rfl⟩ := runM_pure_ok h
      exact ⟨1, .undef, by simp [evalE], Rep.unit⟩
  | field e f hp ih =>
    intro te pr hl d env tenv s s' v hk hr h
    obtain ⟨hf1, hf2, hf3, hf4, x, hx, hte⟩ := lowerE_field hl
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hte.symm
    cases d with
    | zero => exact (runM_failWith_ne (by simpa [evalExprD, depthExhausted] using h)).elim
    | succ d =>
      simp only [evalExprD] at h
      obtain ⟨a, s1, ha, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
      obtain ⟨n, c, fs, rfl, hlk, rfl⟩ := fieldOf_inv hf2 hf3 hf4 h2
      obtain ⟨n1, ta, he1, hra⟩ := ih hx (hk.mono (Nat.le_succ _)) hr ha
      obtain ⟨tag, tfs, tw, rfl, hlk', hrw⟩ := hra.rec_inv hlk hf1
      obtain ⟨n1', he1'⟩ := evalE_wrap he1 x.2 19
      refine ⟨n1' + 1, tw, ?_, hrw⟩
      show (do let r ← evalE tp n1' tenv (wrapP x 19); memberOf r (Leanto.Backend.Common.fieldId f)) = _
      rw [show evalE tp n1' tenv (wrapP x 19) = some (.obj tag tfs) from he1']
      simpa [memberOf] using hlk'
  | construct t c fs hsc hfk hfs ih =>
    intro te pr hl d env tenv s s' v hk hr h
    obtain ⟨ps, hlf, hct⟩ := lowerE_construct hl
    cases d with
    | zero => exact (runM_failWith_ne (by simpa [evalExprD, depthExhausted] using h)).elim
    | succ d =>
      simp only [evalExprD] at h
      obtain ⟨fv, s1, hm, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
      obtain ⟨rfl, rfl⟩ := runM_pure_ok h2
      obtain ⟨n, tfs, hev, hrf0, hnm⟩ := sim_fields fs (fun q hq => ih q hq) hlf (hk.mono (Nat.le_succ _)) hr hm
      have hrf : RepF ty fv tfs := hrf0.toRepF fun q hq => by
        have : q.1 ∈ fs.map (·.1) := hnm ▸ List.mem_map_of_mem hq
        obtain ⟨q', hq', he⟩ := List.mem_map.mp this
        rw [← he]; exact hfk q' hq'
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
            exact ⟨1, _, by simp [evalE], Rep.enum hd (by simpa [ctorNames] using hCn) hTd⟩
          · rw [if_neg hc] at hct; cases hct
        | union nm ps' cts =>
          dsimp only at hct
          by_cases hc : ((ctorNames (TypeDecl.union nm ps' cts)).contains c &&
              tagsDistinct (TypeDecl.union nm ps' cts)) = true
          · rw [if_pos hc] at hct
            simp only [Bool.and_eq_true] at hc
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hct)
            refine ⟨n + 1, _, by simp [evalE, hev], Rep.union hd (by simpa [ctorNames] using hc.1) hc.2 hrf⟩
          · rw [if_neg hc] at hct; cases hct
        | struct nm ps' fl =>
          dsimp only at hct
          by_cases hc : spreadRisk fs = true
          · rw [if_pos hc] at hct; cases hct
          · rw [if_neg hc] at hct
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hct)
            exact ⟨n + 1, _, by simp [evalE, hev], Rep.struct hd (hsc _ _ _ hd) hrf⟩
  | call f as hf hargs ih =>
    intro te pr hl d env tenv s s' v hk hr h
    obtain ⟨rs, hrs, hr'⟩ := lowerE_call hl
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr'.symm
    cases d with
    | zero => exact (runM_failWith_ne (by simpa [evalExprD, depthExhausted] using h)).elim
    | succ d =>
      simp only [evalExprD] at h
      obtain ⟨vs, s1, hm, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
      obtain ⟨p', s2, hrd, h3⟩ := runM_bind_inv _ _ _ _ _ _ h2
      have hp' : p' = p ∧ s2 = s1 := by
        have : (Except.ok (p, s1) : Res Program) = .ok (p', s2) := hrd
        have h5 := Except.ok.inj this
        exact ⟨(congrArg Prod.fst h5).symm, (congrArg Prod.snd h5).symm⟩
      obtain ⟨rfl, rfl⟩ := hp'
      obtain ⟨n1, tvs, hes, hrv⟩ := sim_args as (fun q hq => ih q hq) hrs
        (hk.mono (Nat.le_succ _)) hr hm
      cases hdec : p'.fns[f]? with
      | none =>
        rw [hdec] at h3
        simp only at h3
        exact (runM_throw_ne h3).elim
      | some dec =>
        rw [hdec] at h3
        simp only at h3
        obtain ⟨n2, tv, hcl, hrv2⟩ := hk d (Nat.lt_succ_self d) f hf hdec hrv h3
        refine ⟨max n1 n2 + 1, tv, ?_, hrv2⟩
        have a1 := evalEs_mono (Nat.le_max_left n1 n2) hes
        have a2 := callF_mono (Nat.le_max_right n1 n2) hcl
        show (do let vs ← evalEs tp (max n1 n2) tenv (rs.map (wrapP · 1)); callF tp (max n1 n2) f vs) = _
        rw [a1]; exact a2
  | @prim op a b o ho _ _ iha ihb =>
    intro te pr hl d env tenv s s' v hk hr h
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
      obtain ⟨na, tva, hea, hra⟩ := iha hla (hk.mono (Nat.le_succ _)) hr hva
      obtain ⟨nb, tvb, heb, hrb⟩ := ihb hlb (hk.mono (Nat.le_succ _)) hr hvb
      have h3 := evalPrim_ok _ _ _ _ _ _ _ h2
      obtain ⟨tv, hbin, hrv, -⟩ := prim_sem ho hra hrb h3
      obtain ⟨na', hea'⟩ := evalE_wrap hea ra.2 pp
      obtain ⟨nb', heb'⟩ := evalE_wrap heb rb.2 (pp + 1)
      have hx := evalE_mono (Nat.le_max_left na' nb') hea'
      have hy := evalE_mono (Nat.le_max_right na' nb') heb'
      refine ⟨max na' nb' + 1, tv, ?_, hrv⟩
      rw [hte]
      exact evalE_bin_ok (binOf_strict ho) hx hy hbin
  | @rt2 op a b f ho _ _ iha ihb =>
    intro te pr hl d env tenv s s' v hk hr h
    obtain ⟨ra, rb, hla, hlb, hpt⟩ := lowerE_prim2 hl
    have hr' := primTpl_rt2 ho hpt
    have hte : te = .rt f [wrapP ra 1, wrapP rb 1] := congrArg Prod.fst hr'
    cases d with
    | zero => exact (runM_failWith_ne (by simpa [evalExprD, depthExhausted] using h)).elim
    | succ d =>
      have hb := rtOf_not_bool ho
      rw [evalExprD_prim_gen hb.1 hb.2] at h
      simp only [List.mapM_cons, List.mapM_nil] at h
      obtain ⟨vs, s1, hm, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
      obtain ⟨va, sa, hva, hm2⟩ := runM_bind_inv _ _ _ _ _ _ hm
      obtain ⟨l1, sb, hl1, hm3⟩ := runM_bind_inv _ _ _ _ _ _ hm2
      obtain ⟨vb, sc, hvb, hm4⟩ := runM_bind_inv _ _ _ _ _ _ hl1
      have hm4' : runM (pure [vb] : EvalM (List Val)) p sc = .ok (l1, sb) := hm4
      obtain ⟨rfl, rfl⟩ := runM_pure_ok hm4'
      obtain ⟨rfl, rfl⟩ := runM_pure_ok hm3
      obtain ⟨na, tva, hea, hra⟩ := iha hla (hk.mono (Nat.le_succ _)) hr hva
      obtain ⟨nb, tvb, heb, hrb⟩ := ihb hlb (hk.mono (Nat.le_succ _)) hr hvb
      have h3 := evalPrim_ok _ _ _ _ _ _ _ h2
      obtain ⟨tv, hrt, hrv, -⟩ := rt2_sem ho hra hrb h3
      obtain ⟨na', hea'⟩ := evalE_wrap hea ra.2 1
      obtain ⟨nb', heb'⟩ := evalE_wrap heb rb.2 1
      have hx := evalE_mono (Nat.le_max_left na' nb') hea'
      have hy := evalE_mono (Nat.le_max_right na' nb') heb'
      refine ⟨max na' nb' + 2 + 1, tv, ?_, hrv⟩
      rw [hte]
      show (do let vs ← evalEs tp (max na' nb' + 2) tenv [wrapP ra 1, wrapP rb 1]; rtCall f vs) = _
      have e2 : evalEs tp (max na' nb' + 2) tenv [wrapP ra 1, wrapP rb 1] = some [tva, tvb] :=
        evalEs_two hx hy
      rw [e2]
      exact hrt
  | @andOr op a b ho _ _ iha ihb =>
    intro te pr hl d env tenv s s' v hk hr h
    obtain ⟨ra, rb, hla, hlb, hpt⟩ := lowerE_prim2 hl
    cases d with
    | zero => exact (runM_failWith_ne (by simpa [evalExprD, depthExhausted] using h)).elim
    | succ d =>
      rcases ho with rfl | rfl
      · rw [primTpl_and] at hpt
        have hte : te = .bin .and (wrapP ra 4) (wrapP rb 5) := congrArg Prod.fst (Option.some.inj hpt).symm
        obtain ⟨x, s1, hva, hcase⟩ := ir_and_inv h
        obtain ⟨na, tva, hea, hra⟩ := iha hla (hk.mono (Nat.le_succ _)) hr hva
        have htva := hra.inv_bool
        subst htva
        obtain ⟨na', hea'⟩ := evalE_wrap hea ra.2 4
        rcases hcase with ⟨rfl, y, s3, hvb, rfl⟩ | ⟨rfl, rfl⟩
        · obtain ⟨nb, tvb, heb, hrb⟩ := ihb hlb (hk.mono (Nat.le_succ _)) hr hvb
          have htvb := hrb.inv_bool
          subst htvb
          obtain ⟨nb', heb'⟩ := evalE_wrap heb rb.2 5
          have hx := evalE_mono (Nat.le_max_left na' nb') hea'
          have hy := evalE_mono (Nat.le_max_right na' nb') heb'
          refine ⟨max na' nb' + 1, _, ?_, Rep.bool y⟩
          rw [hte]
          simp [evalE, wrapP, hx, hy]
        · refine ⟨na' + 1, _, ?_, Rep.bool false⟩
          rw [hte]
          simp [evalE, wrapP, hea']
      · rw [primTpl_or] at hpt
        have hte : te = .bin .or (wrapP ra 3) (wrapP rb 4) := congrArg Prod.fst (Option.some.inj hpt).symm
        obtain ⟨x, s1, hva, hcase⟩ := ir_or_inv h
        obtain ⟨na, tva, hea, hra⟩ := iha hla (hk.mono (Nat.le_succ _)) hr hva
        have htva := hra.inv_bool
        subst htva
        obtain ⟨na', hea'⟩ := evalE_wrap hea ra.2 3
        rcases hcase with ⟨rfl, y, s3, hvb, rfl⟩ | ⟨rfl, rfl⟩
        · obtain ⟨nb, tvb, heb, hrb⟩ := ihb hlb (hk.mono (Nat.le_succ _)) hr hvb
          have htvb := hrb.inv_bool
          subst htvb
          obtain ⟨nb', heb'⟩ := evalE_wrap heb rb.2 4
          have hx := evalE_mono (Nat.le_max_left na' nb') hea'
          have hy := evalE_mono (Nat.le_max_right na' nb') heb'
          refine ⟨max na' nb' + 1, _, ?_, Rep.bool y⟩
          rw [hte]
          simp [evalE, wrapP, hx, hy]
        · refine ⟨na' + 1, _, ?_, Rep.bool true⟩
          rw [hte]
          simp [evalE, wrapP, hea']
  | @un1 op a h1 _ iha =>
    intro te pr hl d env tenv s s' v hk hr h
    obtain ⟨ra, hla, hpt⟩ := lowerE_prim1 hl
    cases d with
    | zero => exact (runM_failWith_ne (by simpa [evalExprD, depthExhausted] using h)).elim
    | succ d =>
      have hb : op ≠ .bool_and ∧ op ≠ .bool_or := by cases h1 <;> simp
      rw [evalExprD_prim_gen hb.1 hb.2] at h
      simp only [List.mapM_cons, List.mapM_nil] at h
      obtain ⟨vs, s1, hm, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
      obtain ⟨va, sa, hva, hm2⟩ := runM_bind_inv _ _ _ _ _ _ hm
      obtain ⟨l1, sb, hl1, hm3⟩ := runM_bind_inv _ _ _ _ _ _ hm2
      obtain ⟨rfl, rfl⟩ := runM_pure_ok hl1
      obtain ⟨rfl, rfl⟩ := runM_pure_ok hm3
      obtain ⟨na, tva, hea, hra⟩ := iha hla (hk.mono (Nat.le_succ _)) hr hva
      have h3 := evalPrim_ok _ _ _ _ _ _ _ h2
      cases h1 with
      | not =>
        obtain ⟨x, rfl, rfl, -⟩ := arms_bool_not h3
        have := hra.inv_bool
        subst this
        obtain ⟨n', hea'⟩ := evalE_wrap hea ra.2 15
        have hte : te = .un .not (wrapP ra 15) := congrArg Prod.fst (Option.some.inj hpt).symm
        refine ⟨n' + 1, .bool (!x), ?_, Rep.bool _⟩
        rw [hte]
        simp [evalE, wrapP, hea', unOp]
      | ofNat =>
        obtain ⟨x, rfl, rfl, -⟩ := arms_int_of_nat h3
        have := hra.inv_nat
        subst this
        have hte : te = ra.1 := congrArg Prod.fst (Option.some.inj hpt).symm
        refine ⟨na, .big x, ?_, Rep.int _⟩
        rw [hte]; exact hea
      | fst =>
        obtain ⟨x, y, rfl, rfl, -⟩ := arms_prod_fst h3
        cases hra with
        | prod hx hy =>
          obtain ⟨n', hea'⟩ := evalE_wrap hea ra.2 19
          have hte : te = .index (wrapP ra 19) (.num 0) := congrArg Prod.fst (Option.some.inj hpt).symm
          refine ⟨n' + 2, _, ?_, hx⟩
          rw [hte]
          have hea2 := evalE_mono (Nat.le_succ n') hea'
          change evalE tp (n' + 1) tenv (wrapP ra 19) = _ at hea2
          show (do let r ← evalE tp (n' + 1) tenv (wrapP ra 19)
                   let i ← evalE tp (n' + 1) tenv (.num 0)
                   indexOf r i) = _
          rw [hea2]
          simp [evalE, indexOf]
      | snd =>
        obtain ⟨x, y, rfl, rfl, -⟩ := arms_prod_snd h3
        cases hra with
        | prod hx hy =>
          obtain ⟨n', hea'⟩ := evalE_wrap hea ra.2 19
          have hte : te = .index (wrapP ra 19) (.num 1) := congrArg Prod.fst (Option.some.inj hpt).symm
          refine ⟨n' + 2, _, ?_, hy⟩
          rw [hte]
          have hea2 := evalE_mono (Nat.le_succ n') hea'
          change evalE tp (n' + 1) tenv (wrapP ra 19) = _ at hea2
          show (do let r ← evalE tp (n' + 1) tenv (wrapP ra 19)
                   let i ← evalE tp (n' + 1) tenv (.num 1)
                   indexOf r i) = _
          rw [hea2]
          simp [evalE, indexOf]
      | toNat =>
        obtain ⟨x, hx, rfl, -⟩ := arms_int_to_nat h3
        have := hra.big_of_intV hx
        subst this
        obtain ⟨n', hea'⟩ := evalE_wrap hea ra.2 1
        have hte : te = .rt "intToNat" [wrapP ra 1] := congrArg Prod.fst (Option.some.inj hpt).symm
        refine ⟨n' + 2 + 1, .big (x.toNat : Int), ?_, Rep.nat _⟩
        rw [hte]
        have e1 : evalEs tp (n' + 2) tenv [wrapP ra 1] = some [.big x] := evalEs_one hea'
        show (do let vs ← evalEs tp (n' + 2) tenv [wrapP ra 1]; rtCall "intToNat" vs) = _
        rw [e1]
        simp [rtCall, Correctness.Runtime.TS.intToNat_correct]
      | natAbs =>
        obtain ⟨x, hx, rfl, -⟩ := arms_int_nat_abs h3
        have := hra.big_of_intV hx
        subst this
        obtain ⟨n', hea'⟩ := evalE_wrap hea ra.2 1
        have hte : te = .rt "intNatAbs" [wrapP ra 1] := congrArg Prod.fst (Option.some.inj hpt).symm
        refine ⟨n' + 2 + 1, .big (x.natAbs : Int), ?_, Rep.nat _⟩
        rw [hte]
        have e1 : evalEs tp (n' + 2) tenv [wrapP ra 1] = some [.big x] := evalEs_one hea'
        show (do let vs ← evalEs tp (n' + 2) tenv [wrapP ra 1]; rtCall "intNatAbs" vs) = _
        rw [e1]
        simp [rtCall, Correctness.Runtime.TS.intNatAbs_correct]
      | eok =>
        obtain ⟨rfl, -⟩ := arms_except_ok h3
        obtain ⟨n', hea'⟩ := evalE_wrap hea ra.2 1
        have hte : te = .kv1 "ok" (wrapP ra 1) := congrArg Prod.fst (Option.some.inj hpt).symm
        refine ⟨n' + 1, _, ?_, Rep.exOk hra⟩
        rw [hte]
        simp [evalE, wrapP, hea']
      | eerr =>
        obtain ⟨rfl, -⟩ := arms_except_error h3
        obtain ⟨n', hea'⟩ := evalE_wrap hea ra.2 1
        have hte : te = .kv1 "error" (wrapP ra 1) := congrArg Prod.fst (Option.some.inj hpt).symm
        refine ⟨n' + 1, _, ?_, Rep.exErr hra⟩
        rw [hte]
        simp [evalE, wrapP, hea']
  | @prodMk a b _ _ iha ihb =>
    intro te pr hl d env tenv s s' v hk hr h
    obtain ⟨ra, rb, hla, hlb, hpt⟩ := lowerE_prim2 hl
    have hte : te = .asConst (.arr [wrapP ra 1, wrapP rb 1]) :=
      congrArg Prod.fst (Option.some.inj hpt).symm
    cases d with
    | zero => exact (runM_failWith_ne (by simpa [evalExprD, depthExhausted] using h)).elim
    | succ d =>
      rw [evalExprD_prim_gen (by simp) (by simp)] at h
      simp only [List.mapM_cons, List.mapM_nil] at h
      obtain ⟨vs, s1, hm, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
      obtain ⟨va, sa, hva, hm2⟩ := runM_bind_inv _ _ _ _ _ _ hm
      obtain ⟨l1, sb, hl1, hm3⟩ := runM_bind_inv _ _ _ _ _ _ hm2
      obtain ⟨vb, sc, hvb, hm4⟩ := runM_bind_inv _ _ _ _ _ _ hl1
      have hm4' : runM (pure [vb] : EvalM (List Val)) p sc = .ok (l1, sb) := hm4
      obtain ⟨rfl, rfl⟩ := runM_pure_ok hm4'
      obtain ⟨rfl, rfl⟩ := runM_pure_ok hm3
      obtain ⟨na, tva, hea, hra⟩ := iha hla (hk.mono (Nat.le_succ _)) hr hva
      obtain ⟨nb, tvb, heb, hrb⟩ := ihb hlb (hk.mono (Nat.le_succ _)) hr hvb
      have h3 := evalPrim_ok _ _ _ _ _ _ _ h2
      obtain ⟨rfl, -⟩ := arms_prod_mk h3
      obtain ⟨na', hea'⟩ := evalE_wrap hea ra.2 1
      obtain ⟨nb', heb'⟩ := evalE_wrap heb rb.2 1
      have hx := evalE_mono (Nat.le_max_left na' nb') hea'
      have hy := evalE_mono (Nat.le_max_right na' nb') heb'
      refine ⟨max na' nb' + 2 + 2, .arr [tva, tvb], ?_, Rep.prod hra hrb⟩
      rw [hte]
      have e2 : evalEs tp (max na' nb' + 2) tenv [wrapP ra 1, wrapP rb 1] = some [tva, tvb] :=
        evalEs_two hx hy
      simp [evalE, e2]
  | @opq op as hop hok hargs ih =>
    intro te pr hl d env tenv s s' v hk hr h
    obtain ⟨rs, hrs, hopq⟩ := lowerE_opq hop hl
    obtain ⟨args, form, p0, hr0, hA, hlen⟩ := opqTpl_shape hopq
    have hte : te = .opq op args form := (Prod.mk.inj hr0).1
    subst hte
    cases d with
    | zero => exact (runM_failWith_ne (by simpa [evalExprD, depthExhausted] using h)).elim
    | succ d =>
      have hb := opq_eager hop
      rw [evalExprD_prim_gen hb.1 hb.2] at h
      obtain ⟨vs, s1, hm, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
      obtain ⟨n, tvs, hev, hrep⟩ := sim_argsOf as (fun q hq => ih q hq) hrs hA
        (hk.mono (Nat.le_succ _)) hr hm
      have hvl : vs.length = opArity op := by
        rw [mapM_eval_length hm, ← lowerEs_length hrs]; exact hlen
      obtain ⟨t, hhost, hrt⟩ := hk.host op hop hok _ p s1 s' vs tvs v hvl hrep h2
      exact ⟨n + 1, t, by simp [evalE, hev, hhost], hrt⟩
  | @nil0 op ho =>
    intro te pr hl d env tenv s s' v hk hr h
    have hte := lowerE_prim0 ho hl
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hte
    cases d with
    | zero => exact (runM_failWith_ne (by simpa [evalExprD, depthExhausted] using h)).elim
    | succ d =>
      rw [evalExprD_prim_gen (by subst ho; simp) (by subst ho; simp)] at h
      simp only [List.mapM_nil] at h
      obtain ⟨vs, s1, hm, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
      obtain ⟨rfl, rfl⟩ := runM_pure_ok hm
      have h3 := evalPrim_ok _ _ _ _ _ _ _ h2
      subst ho
      obtain ⟨rfl, -⟩ := arms_array_empty h3
      exact ⟨2, .arr [], by simp [evalE, evalEs], Rep.array (by simpa using RepL.nil)⟩

end Correctness.Target.TS

#print axioms Correctness.Target.TS.sim_pure
