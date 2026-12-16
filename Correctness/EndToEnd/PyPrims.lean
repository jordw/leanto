import Correctness.Runtime.Python
import Correctness.Target.TS.IRInv
import Leanto.EndToEnd.PyPrims

/-!
# Python primitives: the spelling returns what `evalPrim` returns (link 4)

The Python semantics (Correctness/Target/Py/Sem.lean) evaluates a primitive as
the IR evaluator does, `evalPrim`; the generated Python spells it as a host
operator or a call of the runtime (`Leanto/Backend/Python.lean`: `binOps`,
`primSp`, whose last case is `rt.<name>`). `PyLink op` states, for one
primitive, that its spellings agree with `evalPrim`: whenever `evalPrim`
returns `v` on arguments, the spelling, applied to the Python values that
represent those arguments, returns the Python value that represents `v`.

A `Nat` and an `Int` are represented by the Python `int` of the same value; a
`Bool` by `bool`; a `String` by the `str` of the same code points, a `Char` by
the `str` of its one code point; a pair by the 2-tuple of its components'
representations.

Each entry of `pyLinkedPrims` (Leanto/EndToEnd/PyPrims.lean) is proved here
(`pyLink_of_linked`, by cases on the table); any other primitive has no link
(`PyLink op = False`), and a function that evaluates one is not proved end to
end.

What each spelling is:
* `a + b`, `a - b`, `a * b`, `a == b`, `a < b`, `a <= b`, `-a`, `min(a, b)`,
  `max(a, b)` on ints: H1 of Correctness/Runtime/Python.lean (Python's `int` is
  arbitrary precision and these are Lean's `Int` operations), named below
  (`pyAdd` …) so that each link says which one it uses;
* `rt.nat_sub`, `rt.nat_div`, `rt.nat_mod`, `rt.nat_pow`, `rt.int_div`,
  `rt.int_mod`: the runtime's functions, transcribed and proved in
  Correctness/Runtime/Python.lean (`rt_nat_sub_eq` …); `a ** k` for a literal
  `k`: H7 there; `abs(a)`: H5 (`HostPyAbs`); `max(a, 0)`: H1;
* `not`, `and`, `or` on `bool`; `+` and `==` on `str`; `(a, b)`, `p[0]`, `p[1]`
  on tuples: the `-- model:` clauses below.
-/

namespace Correctness.EndToEnd.Py

open Leanto.IR Leanto.IR.Eval Leanto.EndToEnd Correctness.Eval Correctness.Runtime.Python
open Lean (Name)

/-! ## The host operations each spelling uses -/

-- model: H1 (Correctness/Runtime/Python.lean): `a + b`, `a - b`, `a * b` and `-a` on Python ints
-- are exact (Python reference, "Numeric Types": integers have unlimited precision).
def pyAdd (a b : Int) : Int := a + b
def pySub (a b : Int) : Int := a - b
def pyMul (a b : Int) : Int := a * b
def pyNeg (a : Int) : Int := -a

-- model: H1: `==`, `<`, `<=` on Python ints compare their values (Python reference, "Value
-- comparisons": numbers compare mathematically).
def pyEq (a b : Int) : Bool := decide (a = b)
def pyLt (a b : Int) : Bool := decide (a < b)
def pyLe (a b : Int) : Bool := decide (a ≤ b)

-- model: H1: the built-ins `min(a, b)` and `max(a, b)` on ints return the smaller and the
-- larger of the two (Python reference, "Built-in Functions", `min`, `max`).
def pyMin (a b : Int) : Int := min a b
def pyMax (a b : Int) : Int := max a b

-- model: H7 (Correctness/Runtime/Python.lean): `a ** k` with a nonnegative int exponent is the
-- exact power (Python reference, "The power operator").
def pyPow (a : Int) (k : Nat) : Int := a ^ k

-- model: `not a`, `a and b`, `a or b` on `bool` operands are Boolean negation, conjunction and
-- disjunction (Python reference, "Boolean operations"; on `bool` operands the result is the
-- `bool` the operator selects).
def pyNot (a : Bool) : Bool := !a
def pyAnd (a b : Bool) : Bool := a && b
def pyOr (a b : Bool) : Bool := a || b

-- model: a `str` is a sequence of code points (Python reference, "Text Sequence Type"); `a + b`
-- is the concatenation, and `a == b` holds when the two sequences are equal ("Value
-- comparisons": strings compare by code points). A Lean `String` is the sequence of its `Char`s,
-- each a code point, and a `Char` is the `str` of its one code point.
def pyStrCat (a b : String) : String := a ++ b
def pyStrEq (a b : String) : Bool := decide (a = b)
def pyCharEq (a b : Char) : Bool := decide (a.toString = b.toString)

-- model: `(a, b)` is the 2-tuple of `a` and `b`, and `t[0]`, `t[1]` are its first and second
-- items (Python reference, "Parenthesized forms" and "Subscriptions").
def pyTuple (a b : Val) : Val × Val := (a, b)
def pyIdx0 (t : Val × Val) : Val := t.1
def pyIdx1 (t : Val × Val) : Val := t.2

/-! ## The link of each primitive -/

def NatBin (op : Prim) (rt : Int → Int → Int) : Prop :=
  ∀ (a b : Nat) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
    runM (evalPrim ap op [.nat a, .nat b]) p s = .ok (v, s') → ∃ n : Nat, v = .nat n ∧ (n : Int) = rt a b

def NatRel (op : Prim) (rt : Int → Int → Bool) : Prop :=
  ∀ (a b : Nat) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
    runM (evalPrim ap op [.nat a, .nat b]) p s = .ok (v, s') → v = .bool (rt a b)

/-- An integer argument may be an `Int` or a `Nat` (`intOf` reads both; `IntV`): both are
represented by the Python `int` of their value. -/
def IntBin (op : Prim) (rt : Int → Int → Int) : Prop :=
  ∀ (a b : Val) (x y : Int), IntV a x → IntV b y → ∀ (ap : Val → List Val → EvalM Val) (p : Program)
    (s s' : EvalState) (v : Val), runM (evalPrim ap op [a, b]) p s = .ok (v, s') → v = .int (rt x y)

def IntRel (op : Prim) (rt : Int → Int → Bool) : Prop :=
  ∀ (a b : Val) (x y : Int), IntV a x → IntV b y → ∀ (ap : Val → List Val → EvalM Val) (p : Program)
    (s s' : EvalState) (v : Val), runM (evalPrim ap op [a, b]) p s = .ok (v, s') → v = .bool (rt x y)

def BoolBin (op : Prim) (rt : Bool → Bool → Bool) : Prop :=
  ∀ (a b : Bool) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
    runM (evalPrim ap op [.bool a, .bool b]) p s = .ok (v, s') → v = .bool (rt a b)

/-- The link of each primitive (`False` for one not linked). -/
def PyLink : Prim → Prop
  | .nat_add => NatBin .nat_add pyAdd
  | .nat_sub => NatBin .nat_sub rt_nat_sub
  | .nat_mul => NatBin .nat_mul pyMul
  | .nat_div => NatBin .nat_div rt_nat_div
  | .nat_mod => NatBin .nat_mod rt_nat_mod
  | .nat_max => NatBin .nat_max pyMax
  | .nat_min => NatBin .nat_min pyMin
  -- `a ** k` for a literal exponent, `rt.nat_pow(a, b)` otherwise
  | .nat_pow => NatBin .nat_pow (fun a b => pyPow a b.toNat) ∧ NatBin .nat_pow rt_nat_pow'
  | .nat_eq => NatRel .nat_eq pyEq
  | .nat_lt => NatRel .nat_lt pyLt
  | .nat_le => NatRel .nat_le pyLe
  | .int_add => IntBin .int_add pyAdd
  | .int_sub => IntBin .int_sub pySub
  | .int_mul => IntBin .int_mul pyMul
  | .int_div => IntBin .int_div rt_int_div
  | .int_mod => IntBin .int_mod rt_int_mod
  | .int_eq => IntRel .int_eq pyEq
  | .int_lt => IntRel .int_lt pyLt
  | .int_le => IntRel .int_le pyLe
  -- `-a`
  | .int_neg => ∀ (a : Val) (x : Int), IntV a x → ∀ (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), runM (evalPrim ap .int_neg [a]) p s = .ok (v, s') → v = .int (pyNeg x)
  -- the argument itself: a `Nat`'s `int` is the `Int`'s
  | .int_of_nat => ∀ (a : Nat) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
      runM (evalPrim ap .int_of_nat [.nat a]) p s = .ok (v, s') → v = .int a
  -- `max(a, 0)`
  | .int_to_nat => ∀ (a : Val) (x : Int), IntV a x → ∀ (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), runM (evalPrim ap .int_to_nat [a]) p s = .ok (v, s') →
      ∃ n : Nat, v = .nat n ∧ (n : Int) = pyMax x 0
  -- `abs(a)`
  | .int_nat_abs => ∀ (a : Val) (x : Int), IntV a x → ∀ (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), runM (evalPrim ap .int_nat_abs [a]) p s = .ok (v, s') →
      ∃ n : Nat, v = .nat n ∧ (n : Int) = HostPyAbs x
  | .bool_not => ∀ (a : Bool) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
      runM (evalPrim ap .bool_not [.bool a]) p s = .ok (v, s') → v = .bool (pyNot a)
  | .bool_and => BoolBin .bool_and pyAnd
  | .bool_or => BoolBin .bool_or pyOr
  | .string_append => ∀ (a b : String) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState)
      (v : Val), runM (evalPrim ap .string_append [.str a, .str b]) p s = .ok (v, s') → v = .str (pyStrCat a b)
  | .string_eq => ∀ (a b : String) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState)
      (v : Val), runM (evalPrim ap .string_eq [.str a, .str b]) p s = .ok (v, s') → v = .bool (pyStrEq a b)
  | .char_eq => ∀ (a b : Char) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState)
      (v : Val), runM (evalPrim ap .char_eq [.char a, .char b]) p s = .ok (v, s') → v = .bool (pyCharEq a b)
  | .prod_mk => ∀ (a b : Val) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
      runM (evalPrim ap .prod_mk [a, b]) p s = .ok (v, s') → v = .prod (pyTuple a b).1 (pyTuple a b).2
  | .prod_fst => ∀ (a b : Val) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
      runM (evalPrim ap .prod_fst [.prod a b]) p s = .ok (v, s') → v = pyIdx0 (pyTuple a b)
  | .prod_snd => ∀ (a b : Val) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
      runM (evalPrim ap .prod_snd [.prod a b]) p s = .ok (v, s') → v = pyIdx1 (pyTuple a b)
  | _ => False
where
  /-- `rt.nat_pow` on ints (the exponent of a `Nat` power is nonnegative). -/
  rt_nat_pow' (a b : Int) : Int := rt_nat_pow a b.toNat

/-! ## The proofs -/

theorem nat_bin {op : Prim} {rt : Int → Int → Int} {f : Nat → Nat → Nat}
    (harm : ∀ {ap : Val → List Val → EvalM Val} {p : Program} {s s' : EvalState} {v a b : Val},
      runM (evalPrimArms ap op [a, b]) p s = .ok (v, s') → ∃ x y, a = .nat x ∧ b = .nat y ∧ v = .nat (f x y) ∧ s' = s)
    (hspec : ∀ a b : Nat, rt a b = ((f a b : Nat) : Int)) : NatBin op rt := by
  intro a b ap p s s' v h
  obtain ⟨x, y, hx, hy, hv, -⟩ := harm (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hx; cases hy
  exact ⟨_, hv, (hspec a b).symm⟩

theorem nat_rel {op : Prim} {rt : Int → Int → Bool} {f : Nat → Nat → Bool}
    (harm : ∀ {ap : Val → List Val → EvalM Val} {p : Program} {s s' : EvalState} {v a b : Val},
      runM (evalPrimArms ap op [a, b]) p s = .ok (v, s') → ∃ x y, a = .nat x ∧ b = .nat y ∧ v = .bool (f x y) ∧ s' = s)
    (hspec : ∀ a b : Nat, rt a b = f a b) : NatRel op rt := by
  intro a b ap p s s' v h
  obtain ⟨x, y, hx, hy, hv, -⟩ := harm (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hx; cases hy
  rw [hv, hspec]

theorem intV_det {a : Val} {x y : Int} (hx : IntV a x) (hy : IntV a y) : x = y := by
  rcases hx with rfl | ⟨n, rfl, rfl⟩ <;> rcases hy with h | ⟨m, h, rfl⟩ <;> cases h <;> rfl

theorem int_bin {op : Prim} {rt : Int → Int → Int} {f : Int → Int → Int}
    (harm : ∀ {ap : Val → List Val → EvalM Val} {p : Program} {s s' : EvalState} {v a b : Val},
      runM (evalPrimArms ap op [a, b]) p s = .ok (v, s') → ∃ x y, IntV a x ∧ IntV b y ∧ v = .int (f x y) ∧ s' = s)
    (hspec : ∀ a b : Int, rt a b = f a b) : IntBin op rt := by
  intro a b x y ha hb ap p s s' v h
  obtain ⟨x', y', hx, hy, hv, -⟩ := harm (evalPrim_ok _ _ _ _ _ _ _ h)
  rw [hv, hspec, intV_det hx ha, intV_det hy hb]

theorem int_rel {op : Prim} {rt : Int → Int → Bool} {f : Int → Int → Bool}
    (harm : ∀ {ap : Val → List Val → EvalM Val} {p : Program} {s s' : EvalState} {v a b : Val},
      runM (evalPrimArms ap op [a, b]) p s = .ok (v, s') → ∃ x y, IntV a x ∧ IntV b y ∧ v = .bool (f x y) ∧ s' = s)
    (hspec : ∀ a b : Int, rt a b = f a b) : IntRel op rt := by
  intro a b x y ha hb ap p s s' v h
  obtain ⟨x', y', hx, hy, hv, -⟩ := harm (evalPrim_ok _ _ _ _ _ _ _ h)
  rw [hv, hspec, intV_det hx ha, intV_det hy hb]

/-- A two-`Nat` arm `return .nat (f (← natOf a) (← natOf b))`. -/
theorem arms_nat2 {op : Prim} {f : Nat → Nat → Nat}
    (hbody : ∀ {ap : Val → List Val → EvalM Val} {a b : Val}, evalPrimArms ap op [a, b] =
      (do let x ← natOf a; let y ← natOf b; pure (Val.nat (f x y)) : EvalM Val))
    {ap : Val → List Val → EvalM Val} {p : Program} {s s' : EvalState} {v a b : Val}
    (h : runM (evalPrimArms ap op [a, b]) p s = .ok (v, s')) :
    ∃ x y, a = .nat x ∧ b = .nat y ∧ v = .nat (f x y) ∧ s' = s := by
  rw [hbody] at h
  obtain ⟨x, y, s1, s2, hx, hy, rfl, rfl⟩ := bin_arm h
  obtain ⟨rfl, rfl⟩ := natOf_ok hx
  obtain ⟨rfl, rfl⟩ := natOf_ok hy
  exact ⟨x, y, rfl, rfl, rfl, rfl⟩

theorem link_nat_add : PyLink .nat_add := nat_bin arms_nat_add fun _ _ => by simp [pyAdd]
theorem link_nat_sub : PyLink .nat_sub := nat_bin arms_nat_sub rt_nat_sub_eq
theorem link_nat_mul : PyLink .nat_mul := nat_bin arms_nat_mul fun _ _ => by simp [pyMul]
theorem link_nat_div : PyLink .nat_div := nat_bin arms_nat_div rt_nat_div_eq
theorem link_nat_mod : PyLink .nat_mod := nat_bin arms_nat_mod rt_nat_mod_eq
theorem link_nat_max : PyLink .nat_max :=
  nat_bin (arms_nat2 (f := Nat.max) (fun {_ _ _} => by unfold evalPrimArms; rfl))
    fun a b => by simp [pyMax, Nat.max_def, Int.max_def]; split <;> omega
theorem link_nat_min : PyLink .nat_min :=
  nat_bin (arms_nat2 (f := Nat.min) (fun {_ _ _} => by unfold evalPrimArms; rfl))
    fun a b => by simp [pyMin, Nat.min_def, Int.min_def]; split <;> omega
theorem link_nat_pow : PyLink .nat_pow := by
  have harm := @arms_nat2 .nat_pow Nat.pow (fun {_ _ _} => by unfold evalPrimArms; rfl)
  refine ⟨nat_bin harm fun a b => ?_, nat_bin harm fun a b => ?_⟩
  · simp [pyPow]
  · simp only [PyLink.rt_nat_pow', Int.toNat_natCast]
    rw [rt_nat_pow_eq]; rfl
theorem link_nat_eq : PyLink .nat_eq := nat_rel arms_nat_eq fun _ _ => by simp [pyEq, Int.natCast_inj]
theorem link_nat_lt : PyLink .nat_lt := nat_rel arms_nat_lt fun _ _ => by simp [pyLt]
theorem link_nat_le : PyLink .nat_le := nat_rel arms_nat_le fun _ _ => by simp [pyLe]

theorem link_int_add : PyLink .int_add := int_bin arms_int_add fun _ _ => rfl
theorem link_int_sub : PyLink .int_sub := int_bin arms_int_sub fun _ _ => rfl
theorem link_int_mul : PyLink .int_mul := int_bin arms_int_mul fun _ _ => rfl
theorem link_int_div : PyLink .int_div := int_bin arms_int_div rt_int_div_eq
theorem link_int_mod : PyLink .int_mod := int_bin arms_int_mod rt_int_mod_eq
theorem link_int_eq : PyLink .int_eq := int_rel arms_int_eq fun _ _ => rfl
theorem link_int_lt : PyLink .int_lt := int_rel arms_int_lt fun _ _ => rfl
theorem link_int_le : PyLink .int_le := int_rel arms_int_le fun _ _ => rfl

theorem link_int_neg : PyLink .int_neg := by
  intro a x ha ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨y, s1, hy, hv, -⟩ := un_arm h
  obtain ⟨hya, -⟩ := intOf_ok hy
  rw [hv, intV_det hya ha]; rfl

theorem link_int_of_nat : PyLink .int_of_nat := by
  intro a ap p s s' v h
  obtain ⟨x, hx, hv, -⟩ := arms_int_of_nat (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hx; exact hv

theorem link_int_to_nat : PyLink .int_to_nat := by
  intro a x ha ap p s s' v h
  obtain ⟨y, hy, hv, -⟩ := arms_int_to_nat (evalPrim_ok _ _ _ _ _ _ _ h)
  rw [intV_det hy ha] at hv
  exact ⟨_, hv, by simp [pyMax]⟩

theorem link_int_nat_abs : PyLink .int_nat_abs := by
  intro a x ha ap p s s' v h
  obtain ⟨y, hy, hv, -⟩ := arms_int_nat_abs (evalPrim_ok _ _ _ _ _ _ _ h)
  rw [intV_det hy ha] at hv
  refine ⟨_, hv, ?_⟩
  unfold HostPyAbs
  split <;> omega

theorem link_bool_not : PyLink .bool_not := by
  intro a ap p s s' v h
  obtain ⟨x, hx, hv, -⟩ := arms_bool_not (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hx; exact hv

theorem bool_bin {op : Prim} {f : Bool → Bool → Bool}
    (hbody : ∀ {ap : Val → List Val → EvalM Val} {a b : Val}, evalPrimArms ap op [a, b] =
      (do let x ← boolOf a; let y ← boolOf b; pure (Val.bool (f x y)) : EvalM Val)) : BoolBin op f := by
  intro a b ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [hbody] at h
  obtain ⟨x, y, s1, s2, hx, hy, rfl, -⟩ := bin_arm h
  obtain ⟨hx, -⟩ := boolOf_ok' hx
  obtain ⟨hy, -⟩ := boolOf_ok' hy
  cases hx; cases hy; rfl

theorem link_bool_and : PyLink .bool_and := bool_bin (fun {_ _ _} => by unfold evalPrimArms; rfl)
theorem link_bool_or : PyLink .bool_or := bool_bin (fun {_ _ _} => by unfold evalPrimArms; rfl)

theorem link_string_append : PyLink .string_append := by
  intro a b ap p s s' v h
  obtain ⟨x, y, hx, hy, hv, -⟩ := arms_string_append (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hx; cases hy; exact hv

theorem link_string_eq : PyLink .string_eq := by
  intro a b ap p s s' v h
  obtain ⟨x, y, hx, hy, hv, -⟩ := arms_string_eq (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hx; cases hy; exact hv

theorem link_char_eq : PyLink .char_eq := by
  intro a b ap p s s' v h
  obtain ⟨x, y, hx, hy, hv, -⟩ := arms_char_eq (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hx; cases hy
  rw [hv]
  unfold pyCharEq
  have : a.toString = b.toString ↔ a = b := by
    constructor
    · intro h
      have := congrArg String.toList h
      simpa using this
    · rintro rfl; rfl
  simp only [this]

theorem link_prod_mk : PyLink .prod_mk := by
  intro a b ap p s s' v h
  exact (arms_prod_mk (evalPrim_ok _ _ _ _ _ _ _ h)).1

theorem link_prod_fst : PyLink .prod_fst := by
  intro a b ap p s s' v h
  obtain ⟨x, y, hxy, hv, -⟩ := arms_prod_fst (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hxy; exact hv

theorem link_prod_snd : PyLink .prod_snd := by
  intro a b ap p s s' v h
  obtain ⟨x, y, hxy, hv, -⟩ := arms_prod_snd (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hxy; exact hv

/-- **Link 4 for Python**: every primitive of the table has its link. -/
theorem pyLink_of_linked {op : Prim} (h : pyLinked op = true) : PyLink op := by
  cases op
  case nat_add => exact link_nat_add
  case nat_sub => exact link_nat_sub
  case nat_mul => exact link_nat_mul
  case nat_div => exact link_nat_div
  case nat_mod => exact link_nat_mod
  case nat_max => exact link_nat_max
  case nat_min => exact link_nat_min
  case nat_pow => exact link_nat_pow
  case nat_eq => exact link_nat_eq
  case nat_lt => exact link_nat_lt
  case nat_le => exact link_nat_le
  case int_add => exact link_int_add
  case int_sub => exact link_int_sub
  case int_mul => exact link_int_mul
  case int_div => exact link_int_div
  case int_mod => exact link_int_mod
  case int_eq => exact link_int_eq
  case int_lt => exact link_int_lt
  case int_le => exact link_int_le
  case int_neg => exact link_int_neg
  case int_of_nat => exact link_int_of_nat
  case int_to_nat => exact link_int_to_nat
  case int_nat_abs => exact link_int_nat_abs
  case bool_not => exact link_bool_not
  case bool_and => exact link_bool_and
  case bool_or => exact link_bool_or
  case string_append => exact link_string_append
  case string_eq => exact link_string_eq
  case char_eq => exact link_char_eq
  case prod_mk => exact link_prod_mk
  case prod_fst => exact link_prod_fst
  case prod_snd => exact link_prod_snd
  all_goals simp [pyLinked, pyLinkedPrims] at h

end Correctness.EndToEnd.Py

/-- info: 'Correctness.EndToEnd.Py.pyLink_of_linked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Correctness.EndToEnd.Py.pyLink_of_linked
