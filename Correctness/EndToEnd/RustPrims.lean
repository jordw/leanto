import Correctness.Runtime.RustStd
import Correctness.Runtime.RustStr
import Correctness.Target.TS.IRInv
import Leanto.EndToEnd.RustPrims

/-!
# Rust primitives: the runtime function returns what `evalPrim` returns (link 4)

The Rust semantics (Correctness/Target/Rust/Sem.lean) evaluates a primitive as
the IR evaluator does, `evalPrim`; the generated Rust calls the runtime's
function or operator for it (`Leanto/Backend/Rust.lean`, `primP`/`bPrim`).
`RustLink op` states, for one primitive, that the two agree: whenever `evalPrim`
returns a value `v` on the values the runtime's arguments denote, the runtime
function, as Correctness/Runtime/Rust*.lean transcribes it from
`runtime/rs/rt.rs` (over the representations `N` and `Z` with their invariants
`Ok`, and Lean's `List` for `List<T>`), returns a value that denotes `v`.

Each entry of `rustLinkedPrims` (Leanto/EndToEnd/RustPrims.lean) is proved here
(`rustLink_of_linked`, by cases on the table); any other primitive has no link
(`RustLink op = False`), and a function that evaluates one is not proved end to
end.

What each operator of the generated Rust calls:
* `+ - * / %` on `Nat`/`Int` are the runtime's `nat_add` … `int_rem` (the
  `binop!` impls, quoted below), proved in Correctness/Runtime/Rust.lean
  (`natAdd_spec` …);
* `==` is the derived `PartialEq` of `Nat`/`Int` (structural, `natEq_spec`,
  `intEq_spec`); `<` and `<=` are `PartialOrd`'s, whose `partial_cmp` is
  `Some(self.cmp(other))` (quoted), `cmp` being `natCmp`/`intCmp`;
* `List::new()` and `List::cons` (`listCons`, RustStd.lean);
* `!`, `&&`, `||` on `bool` are the host's operators (`-- model:` below);
* `(a, b)`, `.0` and `.1` are Rust's tuple expression and tuple indexing, and `a + &b` on
  `String` is `String`'s `Add<&str>` (`push_str`), `-- model:` below;
* `xs.fold(init, f)` and `xs.map(f)` are `List::fold` and `List::map` (`listFold`, `listMap`,
  RustStd.lean), run on a host closure `g` that denotes the IR closure (`Denotes1`, `Denotes2`).
-/

namespace Correctness.EndToEnd

open Leanto.IR Leanto.IR.Eval Leanto.EndToEnd Correctness.Eval
open Correctness.Runtime.Rust Correctness.Runtime.RustStd Correctness.Runtime.RustStr
open Lean (Name)

/- source: runtime/rs/rt.rs
binop!(Nat, Add, add, nat_add, u64);
-/
/- source: runtime/rs/rt.rs
binop!(Int, Add, add, int_add, i64);
-/
/- source: runtime/rs/rt.rs
impl PartialOrd for Nat {
    fn partial_cmp(&self, other: &Nat) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
-/
/- source: runtime/rs/rt.rs
impl PartialOrd for Int {
    fn partial_cmp(&self, other: &Int) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
-/
/- source: runtime/rs/rt.rs
    pub fn new() -> List<T> {
        List::wrap(VecDeque::new())
    }
-/

-- model: Rust `PartialOrd::lt` and `le` (core::cmp, the provided methods): `a < b` is
-- `partial_cmp(a, b) == Some(Less)`, `a <= b` is `Some(Less | Equal)`.
def hostLt (o : Ordering) : Bool := o == .lt
def hostLe (o : Ordering) : Bool := o != .gt

-- model: std `VecDeque::new()`: the empty sequence (`List::wrap` keeps it as it is).
def listNew {α : Type} : List α := []

-- model: Rust's `!`, `&&` and `||` on `bool` (the Reference, "Negation operators" and
-- "Lazy boolean operators"): negation, conjunction and disjunction.
def hostNot (a : Bool) : Bool := !a
def hostAnd (a b : Bool) : Bool := a && b
def hostOr (a b : Bool) : Bool := a || b

-- model: Rust's tuple expression `(a, b)` and tuple indexing `.0`, `.1` (the Reference, "Tuple
-- expressions" and "Tuple and tuple struct indexing"): the pair of the two operands and its fields.
def hostTuple (a b : Val) : Val × Val := (a, b)
def hostFst (t : Val × Val) : Val := t.1
def hostSnd (t : Val × Val) : Val := t.2

-- model: `impl Add<&str> for String` (alloc/string.rs): `fn add(mut self, other: &str) -> String`
-- is `self.push_str(other); self`, the string followed by the other; it is RustStr.lean's `hPushStr`.
def hostStrAdd (a b : String) : String := hPushStr a b

/-- A host closure `g` denotes the IR closure `f` on the elements `xs`: wherever the IR applies `f`
to one of them and returns, `g` returns that value. (A Rust closure is a function; if the IR's
application of `f` to one element gave two values, no `g` denotes it and the link says nothing.) -/
def Denotes1 (ap : Val → List Val → EvalM Val) (p : Program) (f : Val) (xs : List Val)
    (g : Val → Val) : Prop :=
  ∀ x ∈ xs, ∀ (s1 s2 : EvalState) (y : Val), runM (ap f [x]) p s1 = .ok (y, s2) → g x = y

/-- The same for a closure of two arguments (the accumulator and an element). -/
def Denotes2 (ap : Val → List Val → EvalM Val) (p : Program) (f : Val) (xs : List Val)
    (g : Val → Val → Val) : Prop :=
  ∀ a, ∀ x ∈ xs, ∀ (s1 s2 : EvalState) (y : Val), runM (ap f [a, x]) p s1 = .ok (y, s2) → g a x = y

/-- A binary `Nat` primitive is the runtime function `rt`. -/
def NatBin (op : Prim) (rt : N → N → N) : Prop :=
  ∀ (a b : N), a.Ok → b.Ok → ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
    runM (evalPrim ap op [.nat a.val, .nat b.val]) p s = .ok (v, s') → (rt a b).Ok ∧ v = .nat (rt a b).val

/-- A `Nat` comparison is the runtime's `rt`. -/
def NatRel (op : Prim) (rt : N → N → Bool) : Prop :=
  ∀ (a b : N), a.Ok → b.Ok → ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
    runM (evalPrim ap op [.nat a.val, .nat b.val]) p s = .ok (v, s') → v = .bool (rt a b)

/-- A binary `Int` primitive is the runtime function `rt`. -/
def IntBin (op : Prim) (rt : Z → Z → Z) : Prop :=
  ∀ (a b : Z), a.Ok → b.Ok → ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
    runM (evalPrim ap op [.int a.val, .int b.val]) p s = .ok (v, s') → (rt a b).Ok ∧ v = .int (rt a b).val

/-- An `Int` comparison is the runtime's `rt`. -/
def IntRel (op : Prim) (rt : Z → Z → Bool) : Prop :=
  ∀ (a b : Z), a.Ok → b.Ok → ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
    runM (evalPrim ap op [.int a.val, .int b.val]) p s = .ok (v, s') → v = .bool (rt a b)

/-- A unary Bool primitive is the host's `rt`. -/
def BoolUn (op : Prim) (rt : Bool → Bool) : Prop :=
  ∀ (a : Bool) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
    runM (evalPrim ap op [.bool a]) p s = .ok (v, s') → v = .bool (rt a)

/-- A binary Bool primitive is the host's `rt`. -/
def BoolBin (op : Prim) (rt : Bool → Bool → Bool) : Prop :=
  ∀ (a b : Bool) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
    runM (evalPrim ap op [.bool a, .bool b]) p s = .ok (v, s') → v = .bool (rt a b)

/-- The link of each primitive (`False` for one not linked). -/
def RustLink : Prim → Prop
  | .nat_add => NatBin .nat_add natAdd
  | .nat_sub => NatBin .nat_sub natSub
  | .nat_mul => NatBin .nat_mul natMul
  | .nat_div => NatBin .nat_div natDiv
  | .nat_mod => NatBin .nat_mod natRem
  | .nat_eq => NatRel .nat_eq fun a b => decide (a = b)
  | .nat_lt => NatRel .nat_lt fun a b => hostLt (natCmp a b)
  | .nat_le => NatRel .nat_le fun a b => hostLe (natCmp a b)
  | .int_add => IntBin .int_add intAdd
  | .int_sub => IntBin .int_sub intSub
  | .int_mul => IntBin .int_mul intMul
  | .int_div => IntBin .int_div intDiv
  | .int_mod => IntBin .int_mod intRem
  | .int_eq => IntRel .int_eq fun a b => decide (a = b)
  | .int_lt => IntRel .int_lt fun a b => hostLt (intCmp a b)
  | .int_le => IntRel .int_le fun a b => hostLe (intCmp a b)
  | .list_nil => ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
      runM (evalPrim ap .list_nil []) p s = .ok (v, s') → v = .list listNew
  | .list_cons => ∀ (h : Val) (t : List Val) (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val),
      runM (evalPrim ap .list_cons [h, .list t]) p s = .ok (v, s') → v = .list (listCons h t)
  | .bool_not => BoolUn .bool_not hostNot
  | .bool_and => BoolBin .bool_and hostAnd
  | .bool_or => BoolBin .bool_or hostOr
  | .prod_mk => ∀ (a b : Val) (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val),
      runM (evalPrim ap .prod_mk [a, b]) p s = .ok (v, s') →
      v = .prod (hostTuple a b).1 (hostTuple a b).2
  | .prod_fst => ∀ (a b : Val) (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val),
      runM (evalPrim ap .prod_fst [.prod a b]) p s = .ok (v, s') → v = hostFst (hostTuple a b)
  | .prod_snd => ∀ (a b : Val) (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val),
      runM (evalPrim ap .prod_snd [.prod a b]) p s = .ok (v, s') → v = hostSnd (hostTuple a b)
  | .string_append => ∀ (a b : String) (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val),
      runM (evalPrim ap .string_append [.str a, .str b]) p s = .ok (v, s') → v = .str (hostStrAdd a b)
  | .list_map => ∀ (f : Val) (xs : List Val) (g : Val → Val) (ap : Val → List Val → EvalM Val)
      (p : Program) (s s' : EvalState) (v : Val), Denotes1 ap p f xs g →
      runM (evalPrim ap .list_map [f, .list xs]) p s = .ok (v, s') → v = .list (listMap xs g)
  | .list_foldl => ∀ (f init : Val) (xs : List Val) (g : Val → Val → Val)
      (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
      Denotes2 ap p f xs g →
      runM (evalPrim ap .list_foldl [f, init, .list xs]) p s = .ok (v, s') → v = listFold xs init g
  | _ => False

/-! ## The arms, from an ok run of `evalPrim` -/

section
variable {ap : Val → List Val → EvalM Val} {p : Program} {s s' : EvalState} {v : Val}

theorem nat_bin {op : Prim} {rt : N → N → N} {f : Nat → Nat → Nat}
    (harm : ∀ {a b : Val}, runM (evalPrimArms ap op [a, b]) p s = .ok (v, s') →
      ∃ x y, a = .nat x ∧ b = .nat y ∧ v = .nat (f x y) ∧ s' = s)
    (hspec : ∀ {a b : N}, a.Ok → b.Ok → (rt a b).Ok ∧ (rt a b).val = f a.val b.val)
    {a b : N} (ha : a.Ok) (hb : b.Ok) (h : runM (evalPrim ap op [.nat a.val, .nat b.val]) p s = .ok (v, s')) :
    (rt a b).Ok ∧ v = .nat (rt a b).val := by
  obtain ⟨x, y, hx, hy, hv, -⟩ := harm (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hx; cases hy
  obtain ⟨hok, hval⟩ := hspec ha hb
  exact ⟨hok, by rw [hv, hval]⟩

theorem int_bin {op : Prim} {rt : Z → Z → Z} {f : Int → Int → Int}
    (harm : ∀ {a b : Val}, runM (evalPrimArms ap op [a, b]) p s = .ok (v, s') →
      ∃ x y, IntV a x ∧ IntV b y ∧ v = .int (f x y) ∧ s' = s)
    (hspec : ∀ {a b : Z}, a.Ok → b.Ok → (rt a b).Ok ∧ (rt a b).val = f a.val b.val)
    {a b : Z} (ha : a.Ok) (hb : b.Ok) (h : runM (evalPrim ap op [.int a.val, .int b.val]) p s = .ok (v, s')) :
    (rt a b).Ok ∧ v = .int (rt a b).val := by
  obtain ⟨x, y, hx, hy, hv, -⟩ := harm (evalPrim_ok _ _ _ _ _ _ _ h)
  have ex : x = a.val := by
    rcases hx with hx | ⟨n, hn, _⟩
    · cases hx; rfl
    · cases hn
  have ey : y = b.val := by
    rcases hy with hy | ⟨n, hn, _⟩
    · cases hy; rfl
    · cases hn
  subst ex ey
  obtain ⟨hok, hval⟩ := hspec ha hb
  exact ⟨hok, by rw [hv, hval]⟩

theorem intV_int {x y : Int} (h : IntV (.int y) x) : x = y := by
  rcases h with h | ⟨n, hn, _⟩
  · cases h; rfl
  · cases hn

theorem lt_iff_hostLt (x y : Nat) : decide (x < y) = hostLt (compare x y) := by
  unfold hostLt
  by_cases h : x < y
  · simp [h, Nat.compare_eq_lt.mpr h]
  · have : compare x y ≠ .lt := fun h' => h (Nat.compare_eq_lt.mp h')
    simp [h, this]

theorem le_iff_hostLe (x y : Nat) : decide (x ≤ y) = hostLe (compare x y) := by
  unfold hostLe
  by_cases h : x ≤ y
  · have : compare x y ≠ .gt := fun h' => by have := Nat.compare_eq_gt.mp h'; omega
    simp [h, this]
  · have : compare x y = .gt := Nat.compare_eq_gt.mpr (by omega)
    simp [h, this]

theorem int_lt_iff_hostLt (x y : Int) : decide (x < y) = hostLt (compare x y) := by
  unfold hostLt
  by_cases h : x < y
  · simp [h, Int.compare_eq_lt.mpr h]
  · have : compare x y ≠ .lt := fun h' => h (Int.compare_eq_lt.mp h')
    simp [h, this]

theorem int_le_iff_hostLe (x y : Int) : decide (x ≤ y) = hostLe (compare x y) := by
  unfold hostLe
  by_cases h : x ≤ y
  · have : compare x y ≠ .gt := fun h' => by have := Int.compare_eq_gt.mp h'; omega
    simp [h, this]
  · have : compare x y = .gt := Int.compare_eq_gt.mpr (by omega)
    simp [h, this]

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

theorem mapM_denotes {ap : Val → List Val → EvalM Val} {p : Program} {f : Val} {g : Val → Val} :
    ∀ (xs : List Val) (s : EvalState) (rs : List Val) (s' : EvalState),
      Denotes1 ap p f xs g →
      runM (xs.mapM fun x => ap f [x]) p s = .ok (rs, s') → rs = xs.map g := by
  intro xs
  induction xs with
  | nil =>
    intro s rs s' _ h
    simp only [List.mapM_nil] at h
    obtain ⟨rfl, -⟩ := runM_pure_ok' h
    rfl
  | cons x xs ih =>
    intro s rs s' hd h
    simp only [List.mapM_cons] at h
    obtain ⟨y, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
    obtain ⟨ys, s2, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
    obtain ⟨rfl, -⟩ := runM_pure_ok' h4
    have hy := hd x List.mem_cons_self s s1 y h1
    have hys := ih s1 ys s2 (fun z hz => hd z (List.mem_cons_of_mem _ hz)) h3
    rw [← hy, hys]; rfl

theorem foldlM_denotes {ap : Val → List Val → EvalM Val} {p : Program} {f : Val} {g : Val → Val → Val} :
    ∀ (xs : List Val) (init : Val) (s : EvalState) (v : Val) (s' : EvalState),
      Denotes2 ap p f xs g →
      runM (xs.foldlM (fun acc x => ap f [acc, x]) init) p s = .ok (v, s') →
      v = xs.foldl g init := by
  intro xs
  induction xs with
  | nil =>
    intro init s v s' _ h
    simp only [List.foldlM_nil] at h
    obtain ⟨rfl, -⟩ := runM_pure_ok' h
    rfl
  | cons x xs ih =>
    intro init s v s' hd h
    simp only [List.foldlM_cons] at h
    obtain ⟨a, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
    have ha := hd init x List.mem_cons_self s s1 a h1
    have := ih a s1 v s' (fun c z hz => hd c z (List.mem_cons_of_mem _ hz)) h2
    rw [this, ← ha]; rfl

end

/-! ## The table, entry by entry -/

theorem link_nat_add : RustLink .nat_add := fun _ _ ha hb _ _ _ _ _ h =>
  nat_bin arms_nat_add (fun ha hb => natAdd_spec ha hb) ha hb h
theorem link_nat_sub : RustLink .nat_sub := fun _ _ ha hb _ _ _ _ _ h =>
  nat_bin arms_nat_sub (fun ha hb => natSub_spec ha hb) ha hb h
theorem link_nat_mul : RustLink .nat_mul := fun _ _ ha hb _ _ _ _ _ h =>
  nat_bin arms_nat_mul (fun ha hb => natMul_spec ha hb) ha hb h
theorem link_nat_div : RustLink .nat_div := fun _ _ ha hb _ _ _ _ _ h =>
  nat_bin arms_nat_div (fun ha hb => natDiv_spec ha hb) ha hb h
theorem link_nat_mod : RustLink .nat_mod := fun _ _ ha hb _ _ _ _ _ h =>
  nat_bin arms_nat_mod (fun ha hb => natRem_spec ha hb) ha hb h

theorem link_nat_eq : RustLink .nat_eq := by
  intro a b ha hb ap p s s' v h
  obtain ⟨x, y, hx, hy, hv, -⟩ := arms_nat_eq (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hx; cases hy
  rw [hv]; dsimp only; rw [natEq_spec ha hb]

theorem link_nat_lt : RustLink .nat_lt := by
  intro a b ha hb ap p s s' v h
  obtain ⟨x, y, hx, hy, hv, -⟩ := arms_nat_lt (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hx; cases hy
  rw [hv]; dsimp only; rw [natCmp_spec ha hb, lt_iff_hostLt]

theorem link_nat_le : RustLink .nat_le := by
  intro a b ha hb ap p s s' v h
  obtain ⟨x, y, hx, hy, hv, -⟩ := arms_nat_le (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hx; cases hy
  rw [hv]; dsimp only; rw [natCmp_spec ha hb, le_iff_hostLe]

theorem link_int_add : RustLink .int_add := fun _ _ ha hb _ _ _ _ _ h =>
  int_bin arms_int_add (fun ha hb => intAdd_spec ha hb) ha hb h
theorem link_int_sub : RustLink .int_sub := fun _ _ ha hb _ _ _ _ _ h =>
  int_bin arms_int_sub (fun ha hb => intSub_spec ha hb) ha hb h
theorem link_int_mul : RustLink .int_mul := fun _ _ ha hb _ _ _ _ _ h =>
  int_bin arms_int_mul (fun ha hb => intMul_spec ha hb) ha hb h
theorem link_int_div : RustLink .int_div := fun _ _ ha hb _ _ _ _ _ h =>
  int_bin arms_int_div (fun ha hb => intDiv_spec ha hb) ha hb h
theorem link_int_mod : RustLink .int_mod := fun _ _ ha hb _ _ _ _ _ h =>
  int_bin arms_int_mod (fun ha hb => intRem_spec ha hb) ha hb h

theorem link_int_eq : RustLink .int_eq := by
  intro a b ha hb ap p s s' v h
  obtain ⟨x, y, hx, hy, hv, -⟩ := arms_int_eq (evalPrim_ok _ _ _ _ _ _ _ h)
  rw [intV_int hx, intV_int hy] at hv
  rw [hv]; dsimp only; rw [intEq_spec ha hb]

theorem link_int_lt : RustLink .int_lt := by
  intro a b _ _ ap p s s' v h
  obtain ⟨x, y, hx, hy, hv, -⟩ := arms_int_lt (evalPrim_ok _ _ _ _ _ _ _ h)
  rw [intV_int hx, intV_int hy] at hv
  rw [hv]; dsimp only; rw [intCmp_spec, int_lt_iff_hostLt]

theorem link_int_le : RustLink .int_le := by
  intro a b _ _ ap p s s' v h
  obtain ⟨x, y, hx, hy, hv, -⟩ := arms_int_le (evalPrim_ok _ _ _ _ _ _ _ h)
  rw [intV_int hx, intV_int hy] at hv
  rw [hv]; dsimp only; rw [intCmp_spec, int_le_iff_hostLe]

theorem link_list_nil : RustLink .list_nil := fun _ _ _ _ _ h =>
  (arms_list_nil (evalPrim_ok _ _ _ _ _ _ _ h)).1

theorem link_list_cons : RustLink .list_cons := fun _ _ _ _ _ _ _ h =>
  arms_list_cons_list (evalPrim_ok _ _ _ _ _ _ _ h)

theorem link_bool_not : RustLink .bool_not := by
  intro a ap p s s' v h
  obtain ⟨x, hx, hv, -⟩ := arms_bool_not (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hx
  exact hv

theorem link_bool_and : RustLink .bool_and := fun _ _ _ _ _ _ _ h =>
  arms_bool_bin (f := hostAnd) (fun {_ _} => by unfold evalPrimArms; rfl) (evalPrim_ok _ _ _ _ _ _ _ h)

theorem link_bool_or : RustLink .bool_or := fun _ _ _ _ _ _ _ h =>
  arms_bool_bin (f := hostOr) (fun {_ _} => by unfold evalPrimArms; rfl) (evalPrim_ok _ _ _ _ _ _ _ h)

theorem link_prod_mk : RustLink .prod_mk := fun a b _ _ _ _ _ h => by
  obtain ⟨hv, -⟩ := arms_prod_mk (evalPrim_ok _ _ _ _ _ _ _ h)
  exact hv

theorem link_prod_fst : RustLink .prod_fst := fun a b _ _ _ _ _ h => by
  obtain ⟨x, y, hxy, hv, -⟩ := arms_prod_fst (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hxy
  exact hv

theorem link_prod_snd : RustLink .prod_snd := fun a b _ _ _ _ _ h => by
  obtain ⟨x, y, hxy, hv, -⟩ := arms_prod_snd (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hxy
  exact hv

theorem link_string_append : RustLink .string_append := fun a b _ _ _ _ _ h => by
  obtain ⟨x, y, hx, hy, hv, -⟩ := arms_string_append (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hx; cases hy
  exact hv

theorem link_list_map : RustLink .list_map := by
  intro f xs g ap p s s' v hd h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h
  dsimp only at h
  obtain ⟨⟨ys, arr⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  have h1' : (Except.ok ((xs, false), s) : Res (List Val × Bool)) = .ok ((ys, arr), s1) := h1
  cases h1'
  obtain ⟨rs, s2, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
  obtain ⟨rfl, -⟩ := runM_pure_ok' h4
  have := mapM_denotes xs s rs s2 hd h3
  rw [this]
  rfl

theorem link_list_foldl : RustLink .list_foldl := by
  intro f init xs g ap p s s' v hd h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h
  dsimp only at h
  obtain ⟨⟨ys, arr⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  have h1' : (Except.ok ((xs, false), s) : Res (List Val × Bool)) = .ok ((ys, arr), s1) := h1
  cases h1'
  exact foldlM_denotes xs init s v s' hd h2

/-- **Every primitive of the table is linked.** -/
theorem rustLink_of_linked {op : Prim} (h : rustLinked op = true) : RustLink op := by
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
  case prod_mk => exact link_prod_mk
  case prod_fst => exact link_prod_fst
  case prod_snd => exact link_prod_snd
  case string_append => exact link_string_append
  case list_map => exact link_list_map
  case list_foldl => exact link_list_foldl
  all_goals simp [rustLinked, rustLinkedPrims] at h

end Correctness.EndToEnd

/-- info: 'Correctness.EndToEnd.rustLink_of_linked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Correctness.EndToEnd.rustLink_of_linked
