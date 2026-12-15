import Correctness.Runtime.Go
import Correctness.Target.TS.IRInv
import Leanto.EndToEnd.GoPrims

/-!
# Go primitives: the runtime function returns what `evalPrim` returns (link 4)

The Go semantics (Correctness/Target/Go/Sem.lean) evaluates a primitive as the
IR evaluator does, `evalPrim`; the generated Go calls the runtime's method or
the host's operator for it (`Leanto/Backend/Go.lean`, `prim`, `numOp`, `eqOp`).
`GoLink op` states, for one primitive, that the two agree: whenever `evalPrim`
returns a value `v` on the values the runtime's arguments denote, the runtime
function, as Correctness/Runtime/Go.lean transcribes it from
`runtime/go/rt/rt.go` (over the representations `GoNat` and `GoInt` with their
invariants `Ok`, and Lean's `List` for a Go slice), returns a value that
denotes `v`.

Each entry of `goLinkedPrims` (Leanto/EndToEnd/GoPrims.lean) is proved here
(`goLink_of_linked`, by cases on the table); any other primitive has no link
(`GoLink op = False`), and a function that evaluates one is not proved end to
end.

What each spelling of the generated Go calls:
* `a.Add(b)` … `a.Mod(b)` on `rt.Nat`/`rt.Int` are the runtime's methods,
  proved in Correctness/Runtime/Go.lean (`natAdd_correct` …);
* `a.Lt(b)`, `a.Le(b)` are `a.Cmp(b) < 0`, `a.Cmp(b) <= 0` (quoted below);
* `a == b` on `rt.Nat`/`rt.Int` is Go's struct equality (`-- model:` below),
  which is equality of the values because the representation is canonical
  (`GoNat.Ok`, `GoInt.Ok`: `goNatEq_spec`, `goIntEq_spec`); `a.IsZero()`, the
  spelling of a comparison with the literal `0`, is `natIsZero` (`natEq_zero`);
  `a != b` is `!(a == b)`;
* `nil`, `[]T{}`, `[]T{a, b}` and `rt.Cons(x, xs)` on slices (`-- model:`
  below, `goCons`);
* `!`, `&&`, `||` on `bool` are the host's operators (`-- model:` below).
-/

namespace Correctness.EndToEnd.Go

open Leanto.IR Leanto.IR.Eval Leanto.EndToEnd Correctness.Eval
open RuntimeGo
open Lean (Name)

deriving instance DecidableEq for GoNat
deriving instance DecidableEq for GoInt

/- source: runtime/go/rt/rt.go
func (n Nat) Lt(m Nat) bool { return n.Cmp(m) < 0 }
func (n Nat) Le(m Nat) bool { return n.Cmp(m) <= 0 }
-/
def natLt (n m : GoNat) : Bool := decide (natCmp n m < 0)
def natLe (n m : GoNat) : Bool := decide (natCmp n m ≤ 0)

/- source: runtime/go/rt/rt.go
func (a Int) Lt(b Int) bool { return a.Cmp(b) < 0 }
func (a Int) Le(b Int) bool { return a.Cmp(b) <= 0 }
-/
def intLt (a b : GoInt) : Bool := decide (intCmp a b < 0)
def intLe (a b : GoInt) : Bool := decide (intCmp a b ≤ 0)

-- model: Go `==` on structs (The Go Programming Language Specification, "Comparison
-- operators": struct values are equal if their corresponding non-blank fields are equal;
-- strings compare bytewise); `big` holds a value's normalised words, one string per value (rt.go:275).
def goNatEq (n m : GoNat) : Bool := decide (n = m)

-- model: Go `==` on structs, as for `goNatEq` (the Go specification, "Comparison operators");
-- `Int`'s fields are `small int64` and `big string` (rt.go:571).
def goIntEq (a b : GoInt) : Bool := decide (a = b)

/- source: runtime/go/rt/rt.go
func Cons[T any](x T, xs []T) []T {
	out := make([]T, 0, len(xs)+1)
	return append(append(out, x), xs...)
}
-/
-- model: Go's `make([]T, 0, k)` is an empty slice and `append(s, x...)` the slice of `s`'s
-- elements then `x`'s (the Go specification, "Making slices, maps and channels" and
-- "Appending to and copying slices"): `Cons` is the slice `x` then `xs`.
def goCons {α : Type} (x : α) (xs : List α) : List α := ([] ++ [x]) ++ xs

-- model: a Go slice literal `[]T{a, b, …}` lists its elements in order, and `nil` and
-- `[]T{}` are the slice of no elements (the Go specification, "Composite literals",
-- "Slice types": a nil slice has length 0).
def goSliceLit {α : Type} (xs : List α) : List α := xs

-- model: Go's `!`, `&&` and `||` on `bool` (the Go specification, "Logical operators"):
-- negation, conditional AND, conditional OR.
def goNot (a : Bool) : Bool := !a
def goAnd (a b : Bool) : Bool := a && b
def goOr (a b : Bool) : Bool := a || b

/-! ## Canonical representations: `==` is equality of the values -/

theorem goNat_ext {n m : GoNat} (hn : n.Ok) (hm : m.Ok) (h : n.val = m.val) : n = m := by
  obtain ⟨ns, nb⟩ := n
  obtain ⟨ms, mb⟩ := m
  unfold GoNat.Ok at hn hm
  unfold GoNat.val at h
  cases nb with
  | none => cases mb with
    | none => simp_all
    | some y => simp at hn hm h; omega
  | some x => cases mb with
    | none => simp at hn hm h; omega
    | some y => simp at hn hm h; simp [h, hn.2, hm.2]

theorem goNatEq_spec {n m : GoNat} (hn : n.Ok) (hm : m.Ok) : goNatEq n m = decide (n.val = m.val) := by
  unfold goNatEq
  by_cases h : n.val = m.val
  · simp [goNat_ext hn hm h]
  · have : n ≠ m := fun e => h (by rw [e])
    simp [h, this]

theorem goInt_ext {a b : GoInt} (ha : a.Ok) (hb : b.Ok) (h : a.val = b.val) : a = b := by
  obtain ⟨as_, ab⟩ := a
  obtain ⟨bs, bb⟩ := b
  unfold GoInt.Ok at ha hb
  unfold GoInt.val at h
  cases ab with
  | none => cases bb with
    | none => simp_all
    | some y => simp at ha hb h; omega
  | some x => cases bb with
    | none => simp at ha hb h; omega
    | some y => simp at ha hb h; simp [h, ha.2, hb.2]

theorem goIntEq_spec {a b : GoInt} (ha : a.Ok) (hb : b.Ok) : goIntEq a b = decide (a.val = b.val) := by
  unfold goIntEq
  by_cases h : a.val = b.val
  · simp [goInt_ext ha hb h]
  · have : a ≠ b := fun e => h (by rw [e])
    simp [h, this]

theorem natLt_spec (n m : GoNat) : natLt n m = decide (n.val < m.val) := by
  unfold natLt; rw [natCmp_correct]
  by_cases h : n.val < m.val <;> simp [h]
  split <;> omega

theorem natLe_spec (n m : GoNat) : natLe n m = decide (n.val ≤ m.val) := by
  unfold natLe; rw [natCmp_correct]
  by_cases h : n.val < m.val
  · simp [h, Nat.le_of_lt h]
  · by_cases h' : n.val > m.val
    · simp [h, h']
    · simp [h, h']; omega

theorem intLt_spec (a b : GoInt) : intLt a b = decide (a.val < b.val) := by
  unfold intLt; rw [intCmp_correct]
  by_cases h : a.val < b.val <;> simp [h]
  split <;> omega

theorem intLe_spec (a b : GoInt) : intLe a b = decide (a.val ≤ b.val) := by
  unfold intLe; rw [intCmp_correct]
  by_cases h : a.val < b.val
  · simp [h, Int.le_of_lt h]
  · by_cases h' : a.val > b.val
    · simp [h, h']
    · simp [h, h']; omega

/-- `x.IsZero()`, the spelling of `x == 0`. -/
theorem natEq_zero {n : GoNat} (hn : n.Ok) : natIsZero n = decide (n.val = 0) := by
  by_cases h : n.val = 0
  · simp [h, (natIsZero_iff hn).mpr h]
  · have : natIsZero n ≠ true := fun e => h ((natIsZero_iff hn).mp e)
    simp [h] at this ⊢; exact this

/-! ## The link of each primitive -/

def NatBin (op : Prim) (rt : GoNat → GoNat → GoNat) : Prop :=
  ∀ (a b : GoNat), a.Ok → b.Ok → ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
    runM (evalPrim ap op [.nat a.val, .nat b.val]) p s = .ok (v, s') → (rt a b).Ok ∧ v = .nat (rt a b).val

def NatRel (op : Prim) (rt : GoNat → GoNat → Bool) : Prop :=
  ∀ (a b : GoNat), a.Ok → b.Ok → ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
    runM (evalPrim ap op [.nat a.val, .nat b.val]) p s = .ok (v, s') → v = .bool (rt a b)

def IntBin (op : Prim) (rt : GoInt → GoInt → GoInt) : Prop :=
  ∀ (a b : GoInt), a.Ok → b.Ok → ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
    runM (evalPrim ap op [.int a.val, .int b.val]) p s = .ok (v, s') → (rt a b).Ok ∧ v = .int (rt a b).val

def IntRel (op : Prim) (rt : GoInt → GoInt → Bool) : Prop :=
  ∀ (a b : GoInt), a.Ok → b.Ok → ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
    runM (evalPrim ap op [.int a.val, .int b.val]) p s = .ok (v, s') → v = .bool (rt a b)

def BoolUn (op : Prim) (rt : Bool → Bool) : Prop :=
  ∀ (a : Bool) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
    runM (evalPrim ap op [.bool a]) p s = .ok (v, s') → v = .bool (rt a)

def BoolBin (op : Prim) (rt : Bool → Bool → Bool) : Prop :=
  ∀ (a b : Bool) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
    runM (evalPrim ap op [.bool a, .bool b]) p s = .ok (v, s') → v = .bool (rt a b)

/-- The link of each primitive (`False` for one not linked). -/
def GoLink : Prim → Prop
  | .nat_add => NatBin .nat_add natAdd
  | .nat_sub => NatBin .nat_sub natSub
  | .nat_mul => NatBin .nat_mul natMul
  | .nat_div => NatBin .nat_div natDiv
  | .nat_mod => NatBin .nat_mod natMod
  | .nat_eq => NatRel .nat_eq goNatEq ∧ ∀ (a : GoNat), a.Ok → ∀ (ap : Val → List Val → EvalM Val)
      (p : Program) (s s' : EvalState) (v : Val),
      runM (evalPrim ap .nat_eq [.nat a.val, .nat 0]) p s = .ok (v, s') → v = .bool (natIsZero a)
  | .nat_lt => NatRel .nat_lt natLt
  | .nat_le => NatRel .nat_le natLe
  | .int_add => IntBin .int_add intAdd
  | .int_sub => IntBin .int_sub intSub
  | .int_mul => IntBin .int_mul intMul
  | .int_div => IntBin .int_div intDiv
  | .int_mod => IntBin .int_mod intMod
  | .int_eq => IntRel .int_eq goIntEq
  | .int_lt => IntRel .int_lt intLt
  | .int_le => IntRel .int_le intLe
  | .list_nil => ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
      runM (evalPrim ap .list_nil []) p s = .ok (v, s') → v = .list (goSliceLit [])
  | .list_cons => ∀ (h : Val) (t : List Val) (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val),
      runM (evalPrim ap .list_cons [h, .list t]) p s = .ok (v, s') → v = .list (goCons h t)
  | .bool_not => BoolUn .bool_not goNot
  | .bool_and => BoolBin .bool_and goAnd
  | .bool_or => BoolBin .bool_or goOr
  | _ => False

section
variable {ap : Val → List Val → EvalM Val} {p : Program} {s s' : EvalState} {v : Val}

theorem nat_bin {op : Prim} {rt : GoNat → GoNat → GoNat} {f : Nat → Nat → Nat}
    (harm : ∀ {a b : Val}, runM (evalPrimArms ap op [a, b]) p s = .ok (v, s') →
      ∃ x y, a = .nat x ∧ b = .nat y ∧ v = .nat (f x y) ∧ s' = s)
    (hspec : ∀ {a b : GoNat}, a.Ok → b.Ok → (rt a b).Ok ∧ (rt a b).val = f a.val b.val)
    {a b : GoNat} (ha : a.Ok) (hb : b.Ok)
    (h : runM (evalPrim ap op [.nat a.val, .nat b.val]) p s = .ok (v, s')) :
    (rt a b).Ok ∧ v = .nat (rt a b).val := by
  obtain ⟨x, y, hx, hy, hv, -⟩ := harm (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hx; cases hy
  obtain ⟨hok, hval⟩ := hspec ha hb
  exact ⟨hok, by rw [hv, hval]⟩

theorem intV_int {x y : Int} (h : IntV (.int y) x) : x = y := by
  rcases h with h | ⟨n, hn, _⟩
  · cases h; rfl
  · cases hn

theorem int_bin {op : Prim} {rt : GoInt → GoInt → GoInt} {f : Int → Int → Int}
    (harm : ∀ {a b : Val}, runM (evalPrimArms ap op [a, b]) p s = .ok (v, s') →
      ∃ x y, IntV a x ∧ IntV b y ∧ v = .int (f x y) ∧ s' = s)
    (hspec : ∀ {a b : GoInt}, a.Ok → b.Ok → (rt a b).Ok ∧ (rt a b).val = f a.val b.val)
    {a b : GoInt} (ha : a.Ok) (hb : b.Ok)
    (h : runM (evalPrim ap op [.int a.val, .int b.val]) p s = .ok (v, s')) :
    (rt a b).Ok ∧ v = .int (rt a b).val := by
  obtain ⟨x, y, hx, hy, hv, -⟩ := harm (evalPrim_ok _ _ _ _ _ _ _ h)
  rw [intV_int hx, intV_int hy] at hv
  obtain ⟨hok, hval⟩ := hspec ha hb
  exact ⟨hok, by rw [hv, hval]⟩

theorem arms_list_cons_list {h : Val} {t : List Val}
    (hr : runM (evalPrimArms ap .list_cons [h, .list t]) p s = .ok (v, s')) : v = .list (h :: t) := by
  unfold evalPrimArms at hr
  dsimp only at hr
  obtain ⟨⟨xs, arr⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ hr
  have h1' : (Except.ok ((t, false), s) : Res (List Val × Bool)) = .ok ((xs, arr), s1) := h1
  cases h1'
  obtain ⟨rfl, -⟩ := runM_pure_ok' h2
  rfl

theorem arms_bool_bin {op : Prim} {f : Bool → Bool → Bool} {x y : Bool}
    (hbody : ∀ {a b : Val}, runM (evalPrimArms ap op [a, b]) p s =
      runM (do let x ← boolOf a; let y ← boolOf b; pure (Val.bool (f x y)) : EvalM Val) p s)
    (hr : runM (evalPrimArms ap op [.bool x, .bool y]) p s = .ok (v, s')) : v = .bool (f x y) := by
  rw [hbody] at hr
  obtain ⟨x', y', s1, s2, hx, hy, rfl, -⟩ := bin_arm hr
  obtain ⟨hx', rfl⟩ := boolOf_ok' hx
  obtain ⟨hy', rfl⟩ := boolOf_ok' hy
  cases hx'; cases hy'
  rfl

end

/-! ## The table, entry by entry -/

theorem link_nat_add : GoLink .nat_add := fun _ _ ha hb _ _ _ _ _ h =>
  nat_bin arms_nat_add (fun ha hb => natAdd_correct _ _ ha hb) ha hb h
theorem link_nat_sub : GoLink .nat_sub := fun _ _ ha hb _ _ _ _ _ h =>
  nat_bin arms_nat_sub (fun ha hb => natSub_correct _ _ ha hb) ha hb h
theorem link_nat_mul : GoLink .nat_mul := fun _ _ ha hb _ _ _ _ _ h =>
  nat_bin arms_nat_mul (fun ha hb => natMul_correct _ _ ha hb) ha hb h
theorem link_nat_div : GoLink .nat_div := fun _ _ ha hb _ _ _ _ _ h =>
  nat_bin arms_nat_div (fun ha hb => natDiv_correct _ _ ha hb) ha hb h
theorem link_nat_mod : GoLink .nat_mod := fun _ _ ha hb _ _ _ _ _ h =>
  nat_bin arms_nat_mod (fun ha hb => natMod_correct _ _ ha hb) ha hb h

theorem link_nat_eq : GoLink .nat_eq := by
  constructor
  · intro a b ha hb ap p s s' v h
    obtain ⟨x, y, hx, hy, hv, -⟩ := arms_nat_eq (evalPrim_ok _ _ _ _ _ _ _ h)
    cases hx; cases hy
    rw [hv, goNatEq_spec ha hb]
  · intro a ha ap p s s' v h
    obtain ⟨x, y, hx, hy, hv, -⟩ := arms_nat_eq (evalPrim_ok _ _ _ _ _ _ _ h)
    cases hx; cases hy
    rw [hv, natEq_zero ha]

theorem link_nat_lt : GoLink .nat_lt := by
  intro a b _ _ ap p s s' v h
  obtain ⟨x, y, hx, hy, hv, -⟩ := arms_nat_lt (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hx; cases hy
  rw [hv, natLt_spec]

theorem link_nat_le : GoLink .nat_le := by
  intro a b _ _ ap p s s' v h
  obtain ⟨x, y, hx, hy, hv, -⟩ := arms_nat_le (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hx; cases hy
  rw [hv, natLe_spec]

theorem link_int_add : GoLink .int_add := fun _ _ ha hb _ _ _ _ _ h =>
  int_bin arms_int_add (fun ha hb => intAdd_correct _ _ ha hb) ha hb h
theorem link_int_sub : GoLink .int_sub := fun _ _ ha hb _ _ _ _ _ h =>
  int_bin arms_int_sub (fun ha hb => intSub_correct _ _ ha hb) ha hb h
theorem link_int_mul : GoLink .int_mul := fun _ _ ha hb _ _ _ _ _ h =>
  int_bin arms_int_mul (fun ha hb => intMul_correct _ _ ha hb) ha hb h
theorem link_int_div : GoLink .int_div := fun _ _ ha hb _ _ _ _ _ h =>
  int_bin arms_int_div (fun ha hb => intDiv_correct _ _ ha hb) ha hb h
theorem link_int_mod : GoLink .int_mod := fun _ _ ha hb _ _ _ _ _ h =>
  int_bin arms_int_mod (fun ha hb => intMod_correct _ _ ha hb) ha hb h

theorem link_int_eq : GoLink .int_eq := by
  intro a b ha hb ap p s s' v h
  obtain ⟨x, y, hx, hy, hv, -⟩ := arms_int_eq (evalPrim_ok _ _ _ _ _ _ _ h)
  rw [intV_int hx, intV_int hy] at hv
  rw [hv, goIntEq_spec ha hb]

theorem link_int_lt : GoLink .int_lt := by
  intro a b _ _ ap p s s' v h
  obtain ⟨x, y, hx, hy, hv, -⟩ := arms_int_lt (evalPrim_ok _ _ _ _ _ _ _ h)
  rw [intV_int hx, intV_int hy] at hv
  rw [hv, intLt_spec]

theorem link_int_le : GoLink .int_le := by
  intro a b _ _ ap p s s' v h
  obtain ⟨x, y, hx, hy, hv, -⟩ := arms_int_le (evalPrim_ok _ _ _ _ _ _ _ h)
  rw [intV_int hx, intV_int hy] at hv
  rw [hv, intLe_spec]

theorem link_list_nil : GoLink .list_nil := fun _ _ _ _ _ h =>
  (arms_list_nil (evalPrim_ok _ _ _ _ _ _ _ h)).1

theorem link_list_cons : GoLink .list_cons := fun _ _ _ _ _ _ _ h =>
  arms_list_cons_list (evalPrim_ok _ _ _ _ _ _ _ h)

theorem link_bool_not : GoLink .bool_not := by
  intro a ap p s s' v h
  obtain ⟨x, hx, hv, -⟩ := arms_bool_not (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hx
  exact hv

theorem link_bool_and : GoLink .bool_and := fun _ _ _ _ _ _ _ h =>
  arms_bool_bin (f := goAnd) (fun {_ _} => by unfold evalPrimArms; rfl) (evalPrim_ok _ _ _ _ _ _ _ h)

theorem link_bool_or : GoLink .bool_or := fun _ _ _ _ _ _ _ h =>
  arms_bool_bin (f := goOr) (fun {_ _} => by unfold evalPrimArms; rfl) (evalPrim_ok _ _ _ _ _ _ _ h)

/-- **Every primitive of the table is linked.** -/
theorem goLink_of_linked {op : Prim} (h : goLinked op = true) : GoLink op := by
  cases op
  case nat_add => exact link_nat_add
  case nat_sub => exact link_nat_sub
  case nat_mul => exact link_nat_mul
  case nat_div => exact link_nat_div
  case nat_mod => exact link_nat_mod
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
  case list_nil => exact link_list_nil
  case list_cons => exact link_list_cons
  case bool_not => exact link_bool_not
  case bool_and => exact link_bool_and
  case bool_or => exact link_bool_or
  all_goals simp [goLinked, goLinkedPrims] at h

end Correctness.EndToEnd.Go

/-- info: 'Correctness.EndToEnd.Go.goLink_of_linked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Correctness.EndToEnd.Go.goLink_of_linked
