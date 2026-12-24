import Leanto.Backend.Rust.HostRust
import Leanto.Backend.TypeScript.TS
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-!
# Rust runtime `Nat`/`Int` equal Lean's (link 4 of the end-to-end chain, proofs-0.8)

Model-based proofs about `Leanto/Backend/Rust/num.rs` (the `bigint` feature): the `Nat`
and `Int` types with their small/big representation, the arithmetic and
comparison operators, the conversions the generated Rust calls, and the
`Int8`..`Int64` helpers `sint_of_int*` and `sint_pow*`.

Method (as `Go.lean`):
* Each runtime function is transcribed and quoted verbatim in a source block
  (checked by tests/fixtures/small/quotes.py).
* The representation invariant (`N.Ok`, `Z.Ok`): `Small` holds values that fit
  a `u64` (`i64`), `Big` only values outside. Each operation preserves it and
  denotes Lean's primitive on the values, e.g. `(natAdd a b).val = a.val + b.val`.
* `let ... else` and `expect` panics are `Option`: `none` is the runtime's
  panic (a refusal, not a value).

## Trusted: host clauses (HostRust.lean) and three more

* `N.toBig`/`Z.toBig` read a value as the `BigUint`/`BigInt` it denotes
  (`BigUint::from`, `Clone`); the `Arc` is not modelled.
* H-size: a `BigUint` is below `2^(2^64)` (it would need more than 2 EiB of
  memory). Used only for `a >> b` with `b` big, where the runtime answers 0.
* Out-of-memory (`a << 2^60`) aborts the process in the host; the theorems are
  about the values the functions return.
* `FromStr` is in RustRtParse.lean, `Display` in RustNumber.lean. Not proved: `Hash`.
-/

namespace Correctness.Runtime.Rust
open HostRust Correctness.Runtime.HostTS

/-! ## Nat -/

/-- `enum N` (rt.rs): `Small(u64)` or `Big(BigUint)`. -/
inductive N where
  | small (x : Nat)
  | big (b : Nat)
  deriving DecidableEq

/-- The invariant: `Big` only holds values above `u64::MAX`; `Small` holds a `u64`. -/
def N.Ok : N → Prop
  | .small x => x < 2 ^ 64
  | .big b => 2 ^ 64 ≤ b

def N.val : N → Nat
  | .small x => x
  | .big b => b

/- source: Leanto/Backend/Rust/num.rs
    fn of_big(b: BigUint) -> Nat {
        match b.to_u64() {
            Some(n) => Nat(N::Small(n)),
            None => Nat(N::Big(Arc::new(b))),
        }
    }
-/
def N.ofBig (b : Nat) : N :=
  match bigUToU64 b with
  | some n => .small n
  | none => .big b

/- source: Leanto/Backend/Rust/num.rs
    fn to_big(&self) -> BigUint {
        match &self.0 {
            N::Small(n) => BigUint::from(*n),
            N::Big(b) => (**b).clone(),
        }
    }
-/
def N.toBig (n : N) : Nat :=
  match n with
  | .small n => n
  | .big b => b

theorem N.ofBig_spec (b : Nat) : (N.ofBig b).Ok ∧ (N.ofBig b).val = b := by
  unfold N.ofBig bigUToU64
  by_cases h : b < 2 ^ 64
  · simp [h, N.Ok, N.val]
  · simp [h, N.Ok, N.val]; omega

theorem N.toBig_val (n : N) : n.toBig = n.val := by cases n <;> rfl

/- source: Leanto/Backend/Rust/num.rs
    pub fn to_u64(&self) -> Option<u64> {
        match &self.0 {
            N::Small(n) => Some(*n),
            N::Big(_) => None,
        }
    }
-/
def N.toU64 (n : N) : Option Nat :=
  match n with
  | .small n => some n
  | .big _ => none

theorem N.toU64_spec {n : N} (h : n.Ok) :
    (n.toU64 = some n.val ∧ n.val < 2 ^ 64) ∨ (n.toU64 = none ∧ 2 ^ 64 ≤ n.val) := by
  cases n with
  | small x => left; exact ⟨rfl, h⟩
  | big b => right; exact ⟨rfl, h⟩

/- source: Leanto/Backend/Rust/num.rs
    pub fn to_u64_wrapping(&self) -> u64 {
        match &self.0 {
            N::Small(n) => *n,
            N::Big(b) => b.iter_u64_digits().next().unwrap_or(0),
        }
    }
-/
def N.toU64Wrapping (n : N) : Nat :=
  match n with
  | .small n => n
  | .big b => (bigULowDigit b).getD 0

theorem N.toU64Wrapping_spec {n : N} (h : n.Ok) : n.toU64Wrapping = n.val % 2 ^ 64 := by
  cases n with
  | small x => simp [N.toU64Wrapping, N.val]; exact (Nat.mod_eq_of_lt h).symm
  | big b =>
    have : b ≠ 0 := by simp [N.Ok] at h; have := Nat.two_pow_pos 64; omega
    simp [N.toU64Wrapping, N.val, bigULowDigit, this]

/-! ### Comparison and the four-way arithmetic -/

/- source: Leanto/Backend/Rust/num.rs
    fn cmp(&self, other: &Nat) -> Ordering {
        match (&self.0, &other.0) {
            (N::Small(a), N::Small(b)) => a.cmp(b),
            (N::Small(_), N::Big(_)) => Ordering::Less,
            (N::Big(_), N::Small(_)) => Ordering::Greater,
            (N::Big(a), N::Big(b)) => a.cmp(b),
        }
    }
-/
def natCmp (a b : N) : Ordering :=
  match a, b with
  | .small a, .small b => compare a b
  | .small _, .big _ => .lt
  | .big _, .small _ => .gt
  | .big a, .big b => compare a b

theorem natCmp_spec {a b : N} (ha : a.Ok) (hb : b.Ok) : natCmp a b = compare a.val b.val := by
  cases a with
  | small x =>
    cases b with
    | small y => rfl
    | big y =>
      simp only [N.Ok] at ha hb
      simp only [natCmp, N.val]
      rw [Nat.compare_eq_lt.mpr (by omega)]
  | big x =>
    cases b with
    | small y =>
      simp only [N.Ok] at ha hb
      simp only [natCmp, N.val]
      rw [Nat.compare_eq_gt.mpr (by omega)]
    | big y => rfl

/-- `a == b` on `Nat`: the derived `PartialEq`. On canonical values it is equality of values. -/
theorem natEq_spec {a b : N} (ha : a.Ok) (hb : b.Ok) : decide (a = b) = decide (a.val = b.val) := by
  cases a with
  | small x =>
    cases b with
    | small y => exact decide_eq_decide.mpr (by simp [N.val])
    | big y =>
      simp only [N.Ok] at ha hb
      have : x ≠ y := by omega
      simp [N.val, this]
  | big x =>
    cases b with
    | small y =>
      simp only [N.Ok] at ha hb
      have : x ≠ y := by omega
      simp [N.val, this]
    | big y => exact decide_eq_decide.mpr (by simp [N.val])

/-- `*b == 0` (`PartialEq<u64>`: `self.0 == N::Small(0)`). -/
def natIsZero (b : N) : Bool := decide (b = .small 0)

theorem natIsZero_spec {b : N} (hb : b.Ok) : natIsZero b = decide (b.val = 0) := by
  cases b with
  | small x => exact decide_eq_decide.mpr (by simp [N.val])
  | big y =>
    simp only [N.Ok] at hb
    have : y ≠ 0 := by omega
    simp [natIsZero, N.val, this]

/- source: Leanto/Backend/Rust/num.rs
fn nat_add(a: &Nat, b: &Nat) -> Nat {
    if let (N::Small(x), N::Small(y)) = (&a.0, &b.0)
        && let Some(z) = x.checked_add(*y)
    {
        return Nat(N::Small(z));
    }
    Nat::of_big(a.to_big() + b.to_big())
}
-/
def natAdd (a b : N) : N :=
  match a, b with
  | .small x, .small y =>
    match u64CheckedAdd x y with
    | some z => .small z
    | none => N.ofBig (bigUAdd a.toBig b.toBig)
  | _, _ => N.ofBig (bigUAdd a.toBig b.toBig)

theorem natAdd_spec {a b : N} (ha : a.Ok) (hb : b.Ok) :
    (natAdd a b).Ok ∧ (natAdd a b).val = a.val + b.val := by
  have key := N.ofBig_spec
  cases a <;> cases b <;> simp only [natAdd, N.Ok, N.val, N.toBig, bigUAdd] at ha hb ⊢
  · rename_i x y
    by_cases hlt : x + y < 2 ^ 64
    · simp [u64CheckedAdd, hlt, N.val]
    · simp only [u64CheckedAdd, hlt, if_false]; exact key _
  all_goals exact key _

/- source: Leanto/Backend/Rust/num.rs
fn nat_sub(a: &Nat, b: &Nat) -> Nat {
    if a <= b {
        return Nat::ZERO;
    }
    if let (N::Small(x), N::Small(y)) = (&a.0, &b.0) {
        return Nat(N::Small(x - y));
    }
    Nat::of_big(a.to_big() - b.to_big())
}
-/
def natSub (a b : N) : N :=
  if natCmp a b ≠ .gt then N.small 0
  else
    match a, b with
    | .small x, .small y => .small (x - y)
    | _, _ => N.ofBig (bigUSub a.toBig b.toBig)

theorem natSub_spec {a b : N} (ha : a.Ok) (hb : b.Ok) :
    (natSub a b).Ok ∧ (natSub a b).val = a.val - b.val := by
  have key := N.ofBig_spec
  have hc := natCmp_spec ha hb
  have hcmp : (natCmp a b ≠ .gt) ↔ a.val ≤ b.val := by rw [hc, Ne, Nat.compare_eq_gt]; omega
  unfold natSub
  by_cases hle : natCmp a b ≠ .gt
  · rw [if_pos hle]
    have := hcmp.mp hle
    refine ⟨by show 0 < 2 ^ 64; omega, ?_⟩
    show 0 = a.val - b.val; omega
  · rw [if_neg hle]
    have hlt : ¬ a.val ≤ b.val := fun h => hle (hcmp.mpr h)
    cases a <;> cases b <;> simp only [N.Ok, N.val, N.toBig, bigUSub] at ha hb hlt ⊢
    · exact ⟨by omega, trivial⟩
    all_goals exact key _

/- source: Leanto/Backend/Rust/num.rs
fn nat_mul(a: &Nat, b: &Nat) -> Nat {
    if let (N::Small(x), N::Small(y)) = (&a.0, &b.0)
        && let Some(z) = x.checked_mul(*y)
    {
        return Nat(N::Small(z));
    }
    Nat::of_big(a.to_big() * b.to_big())
}
-/
def natMul (a b : N) : N :=
  match a, b with
  | .small x, .small y =>
    match u64CheckedMul x y with
    | some z => .small z
    | none => N.ofBig (bigUMul a.toBig b.toBig)
  | _, _ => N.ofBig (bigUMul a.toBig b.toBig)

theorem natMul_spec {a b : N} (ha : a.Ok) (hb : b.Ok) :
    (natMul a b).Ok ∧ (natMul a b).val = a.val * b.val := by
  have key := N.ofBig_spec
  cases a <;> cases b <;> simp only [natMul, N.Ok, N.val, N.toBig, bigUMul] at ha hb ⊢
  · rename_i x y
    by_cases hlt : x * y < 2 ^ 64
    · simp [u64CheckedMul, hlt, N.val]
    · simp only [u64CheckedMul, hlt, if_false]; exact key _
  all_goals exact key _

/- source: Leanto/Backend/Rust/num.rs
fn nat_div(a: &Nat, b: &Nat) -> Nat {
    if *b == 0 {
        return Nat::ZERO;
    }
    if let (N::Small(x), N::Small(y)) = (&a.0, &b.0) {
        return Nat(N::Small(x / y));
    }
    Nat::of_big(a.to_big() / b.to_big())
}
-/
def natDiv (a b : N) : N :=
  if natIsZero b then N.small 0
  else
    match a, b with
    | .small x, .small y => .small (x / y)
    | _, _ => N.ofBig (bigUDiv a.toBig b.toBig)

theorem natDiv_spec {a b : N} (ha : a.Ok) (hb : b.Ok) :
    (natDiv a b).Ok ∧ (natDiv a b).val = a.val / b.val := by
  have key := N.ofBig_spec
  have hz := natIsZero_spec hb
  by_cases hb0 : b.val = 0
  · have hzt : natIsZero b = true := by rw [hz]; simpa using hb0
    unfold natDiv; rw [if_pos hzt, hb0, Nat.div_zero]; simp [N.Ok, N.val]
  · have hzf : ¬ natIsZero b = true := by rw [hz]; simpa using hb0
    unfold natDiv; rw [if_neg hzf]
    cases a <;> cases b <;> simp only [N.Ok, N.val, N.toBig, bigUDiv] at ha hb ⊢
    · exact ⟨Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha, trivial⟩
    all_goals exact key _

/- source: Leanto/Backend/Rust/num.rs
fn nat_rem(a: &Nat, b: &Nat) -> Nat {
    if *b == 0 {
        return a.clone();
    }
    if let (N::Small(x), N::Small(y)) = (&a.0, &b.0) {
        return Nat(N::Small(x % y));
    }
    Nat::of_big(a.to_big() % b.to_big())
}
-/
def natRem (a b : N) : N :=
  if natIsZero b then a
  else
    match a, b with
    | .small x, .small y => .small (x % y)
    | _, _ => N.ofBig (bigURem a.toBig b.toBig)

theorem natRem_spec {a b : N} (ha : a.Ok) (hb : b.Ok) :
    (natRem a b).Ok ∧ (natRem a b).val = a.val % b.val := by
  have key := N.ofBig_spec
  have hz := natIsZero_spec hb
  by_cases hb0 : b.val = 0
  · have hzt : natIsZero b = true := by rw [hz]; simpa using hb0
    unfold natRem; rw [if_pos hzt, hb0, Nat.mod_zero]; exact ⟨ha, rfl⟩
  · have hzf : ¬ natIsZero b = true := by rw [hz]; simpa using hb0
    unfold natRem; rw [if_neg hzf]
    cases a <;> cases b <;> simp only [N.Ok, N.val, N.toBig, bigURem] at ha hb ⊢
    · exact ⟨Nat.lt_of_le_of_lt (Nat.mod_le _ _) ha, trivial⟩
    all_goals exact key _

/-! ## Int -/

/-- `enum I` (rt.rs): `Small(i64)` or `Big(BigInt)`. -/
inductive Z where
  | small (x : Int)
  | big (b : Int)
  deriving DecidableEq

/-- The invariant: `Big` only holds values outside the `i64` range. -/
def Z.Ok : Z → Prop
  | .small x => I64 x
  | .big b => ¬ I64 b

def Z.val : Z → Int
  | .small x => x
  | .big b => b

/- source: Leanto/Backend/Rust/num.rs
    fn of_big(b: BigInt) -> Int {
        match b.to_i64() {
            Some(n) => Int(I::Small(n)),
            None => Int(I::Big(Arc::new(b))),
        }
    }
-/
def Z.ofBig (b : Int) : Z :=
  match bigToI64 b with
  | some n => .small n
  | none => .big b

/- source: Leanto/Backend/Rust/num.rs
    fn to_big(&self) -> BigInt {
        match &self.0 {
            I::Small(n) => BigInt::from(*n),
            I::Big(b) => (**b).clone(),
        }
    }
-/
def Z.toBig (n : Z) : Int :=
  match n with
  | .small n => n
  | .big b => b

theorem Z.ofBig_spec (b : Int) : (Z.ofBig b).Ok ∧ (Z.ofBig b).val = b := by
  unfold Z.ofBig bigToI64
  by_cases h : I64 b
  · simp [h, Z.Ok, Z.val]
  · simp [h, Z.Ok, Z.val]

theorem Z.toBig_val (n : Z) : n.toBig = n.val := by cases n <;> rfl

/- source: Leanto/Backend/Rust/num.rs
    fn cmp(&self, other: &Int) -> Ordering {
        match (&self.0, &other.0) {
            (I::Small(a), I::Small(b)) => a.cmp(b),
            _ => self.to_big().cmp(&other.to_big()),
        }
    }
-/
def intCmp (a b : Z) : Ordering :=
  match a, b with
  | .small a, .small b => compare a b
  | _, _ => compare a.toBig b.toBig

theorem intCmp_spec (a b : Z) : intCmp a b = compare a.val b.val := by
  cases a <;> cases b <;> simp [intCmp, Z.toBig, Z.val]

/-- `a == b`: the derived `PartialEq`, on canonical values equality of values. -/
theorem intEq_spec {a b : Z} (ha : a.Ok) (hb : b.Ok) : decide (a = b) = decide (a.val = b.val) := by
  cases a with
  | small x =>
    cases b with
    | small y => exact decide_eq_decide.mpr (by simp [Z.val])
    | big y =>
      simp only [Z.Ok] at ha hb
      have : x ≠ y := fun h => hb (h ▸ ha)
      simp [Z.val, this]
  | big x =>
    cases b with
    | small y =>
      simp only [Z.Ok] at ha hb
      have : x ≠ y := fun h => ha (h ▸ hb)
      simp [Z.val, this]
    | big y => exact decide_eq_decide.mpr (by simp [Z.val])

/-- `*b == 0` (`PartialEq<i64>`: `self.0 == I::Small(0)`). -/
def intIsZero (b : Z) : Bool := decide (b = .small 0)

theorem intIsZero_spec {b : Z} (hb : b.Ok) : intIsZero b = decide (b.val = 0) := by
  cases b with
  | small x => exact decide_eq_decide.mpr (by simp [Z.val])
  | big y =>
    simp only [Z.Ok] at hb
    have : y ≠ 0 := fun h => hb (by subst h; simp [I64])
    simp [intIsZero, Z.val, this]

/- source: Leanto/Backend/Rust/num.rs
fn int_add(a: &Int, b: &Int) -> Int {
    if let (I::Small(x), I::Small(y)) = (&a.0, &b.0)
        && let Some(z) = x.checked_add(*y)
    {
        return Int(I::Small(z));
    }
    Int::of_big(a.to_big() + b.to_big())
}
-/
def intAdd (a b : Z) : Z :=
  match a, b with
  | .small x, .small y =>
    match i64CheckedAdd x y with
    | some z => .small z
    | none => Z.ofBig (bigAdd a.toBig b.toBig)
  | _, _ => Z.ofBig (bigAdd a.toBig b.toBig)

/- source: Leanto/Backend/Rust/num.rs
fn int_sub(a: &Int, b: &Int) -> Int {
    if let (I::Small(x), I::Small(y)) = (&a.0, &b.0)
        && let Some(z) = x.checked_sub(*y)
    {
        return Int(I::Small(z));
    }
    Int::of_big(a.to_big() - b.to_big())
}
-/
def intSub (a b : Z) : Z :=
  match a, b with
  | .small x, .small y =>
    match i64CheckedSub x y with
    | some z => .small z
    | none => Z.ofBig (bigSub a.toBig b.toBig)
  | _, _ => Z.ofBig (bigSub a.toBig b.toBig)

/- source: Leanto/Backend/Rust/num.rs
fn int_mul(a: &Int, b: &Int) -> Int {
    if let (I::Small(x), I::Small(y)) = (&a.0, &b.0)
        && let Some(z) = x.checked_mul(*y)
    {
        return Int(I::Small(z));
    }
    Int::of_big(a.to_big() * b.to_big())
}
-/
def intMul (a b : Z) : Z :=
  match a, b with
  | .small x, .small y =>
    match i64CheckedMul x y with
    | some z => .small z
    | none => Z.ofBig (bigMul a.toBig b.toBig)
  | _, _ => Z.ofBig (bigMul a.toBig b.toBig)

theorem intAdd_spec {a b : Z} (ha : a.Ok) (hb : b.Ok) :
    (intAdd a b).Ok ∧ (intAdd a b).val = a.val + b.val := by
  have key := Z.ofBig_spec
  cases a <;> cases b <;> simp only [intAdd, Z.Ok, Z.val, Z.toBig, bigAdd] at ha hb ⊢
  · rename_i x y
    by_cases hlt : I64 (x + y)
    · simp [i64CheckedAdd, hlt, Z.Ok, Z.val]
    · simp only [i64CheckedAdd, hlt, if_false]; exact key _
  all_goals exact key _

theorem intSub_spec {a b : Z} (ha : a.Ok) (hb : b.Ok) :
    (intSub a b).Ok ∧ (intSub a b).val = a.val - b.val := by
  have key := Z.ofBig_spec
  cases a <;> cases b <;> simp only [intSub, Z.Ok, Z.val, Z.toBig, bigSub] at ha hb ⊢
  · rename_i x y
    by_cases hlt : I64 (x - y)
    · simp [i64CheckedSub, hlt, Z.Ok, Z.val]
    · simp only [i64CheckedSub, hlt, if_false]; exact key _
  all_goals exact key _

theorem intMul_spec {a b : Z} (ha : a.Ok) (hb : b.Ok) :
    (intMul a b).Ok ∧ (intMul a b).val = a.val * b.val := by
  have key := Z.ofBig_spec
  cases a <;> cases b <;> simp only [intMul, Z.Ok, Z.val, Z.toBig, bigMul] at ha hb ⊢
  · rename_i x y
    by_cases hlt : I64 (x * y)
    · simp [i64CheckedMul, hlt, Z.Ok, Z.val]
    · simp only [i64CheckedMul, hlt, if_false]; exact key _
  all_goals exact key _

/-! ### Euclidean division and remainder

The big path is truncated division corrected to Euclid's. -/

theorem tmod_neg_iff (a b : Int) : a.tmod b < 0 ↔ (a < 0 ∧ ¬ b ∣ a) := by
  constructor
  · intro h
    have ha : a < 0 := by
      apply Classical.byContradiction
      intro hn
      have := Int.tmod_nonneg b (by omega : 0 ≤ a)
      omega
    refine ⟨ha, fun hd => ?_⟩
    rw [Int.tmod_eq_zero_of_dvd hd] at h
    omega
  · rintro ⟨ha, hd⟩
    have hsgn := Int.sign_tmod a b
    rw [if_neg hd, Int.sign_eq_neg_one_of_neg ha] at hsgn
    apply Classical.byContradiction
    intro hge
    have hge0 : 0 ≤ a.tmod b := by omega
    by_cases hz : a.tmod b = 0
    · rw [hz] at hsgn; simp at hsgn
    · have hpos : 0 < a.tmod b := by omega
      rw [Int.sign_eq_one_of_pos hpos] at hsgn; simp at hsgn

theorem cond_iff (a b : Int) : (0 ≤ a ∨ b ∣ a) ↔ ¬ a.tmod b < 0 := by
  rw [tmod_neg_iff]
  by_cases h : 0 ≤ a <;> by_cases h2 : b ∣ a <;> simp [h, h2] <;> omega

/-- Lean's `Int.ediv` as truncated division corrected to Euclid, for a nonzero divisor. -/
theorem tdiv_fix_eq_ediv (a b : Int) (hb : b ≠ 0) :
    (if a.tmod b < 0 then (if 0 < b then a.tdiv b - 1 else a.tdiv b + 1) else a.tdiv b) = a / b := by
  rw [Int.ediv_eq_tdiv]
  by_cases hnn : a.tmod b < 0
  · have hc : ¬ (0 ≤ a ∨ b ∣ a) := fun h => (cond_iff a b).mp h hnn
    rw [if_pos hnn, if_neg hc]
    by_cases hb0 : 0 < b
    · rw [if_pos hb0, Int.sign_eq_one_of_pos hb0]; try omega
    · have hlt : b < 0 := by omega
      rw [if_neg hb0, Int.sign_eq_neg_one_of_neg hlt]; try omega
  · have hc := (cond_iff a b).mpr hnn
    rw [if_neg hnn, if_pos hc]; omega

/-- Lean's `Int.emod` as truncated remainder corrected to Euclid, for a nonzero divisor. -/
theorem tmod_fix_eq_emod (a b : Int) (hb : b ≠ 0) :
    (if a.tmod b < 0 then (if 0 < b then a.tmod b + b else a.tmod b - b) else a.tmod b) = a % b := by
  rw [Int.emod_eq_tmod]
  by_cases hnn : a.tmod b < 0
  · have hc : ¬ (0 ≤ a ∨ b ∣ a) := fun h => (cond_iff a b).mp h hnn
    rw [if_pos hnn, if_neg hc]
    by_cases hb0 : 0 < b
    · have hna : (b.natAbs : Int) = b := Int.natAbs_of_nonneg (by omega)
      rw [if_pos hb0, hna]
    · have hna : (b.natAbs : Int) = -b := Int.ofNat_natAbs_of_nonpos (by omega)
      rw [if_neg hb0, hna]; try omega
  · have hc := (cond_iff a b).mpr hnn
    rw [if_neg hnn, if_pos hc]; simp

/-- The big path of `int_div`: truncated division corrected to Euclid's. -/
def intDivBig (a b : Z) : Z :=
  let (q, r) := bigDivRem a.toBig b.toBig
  Z.ofBig (if r < 0 then (if 0 < b.toBig then q - 1 else q + 1) else q)

/-- The big path of `int_rem`. -/
def intRemBig (a b : Z) : Z :=
  let r := bigRem a.toBig b.toBig
  Z.ofBig (if r < 0 then r + bigAbs b.toBig else r)

/- source: Leanto/Backend/Rust/num.rs
fn int_div(a: &Int, b: &Int) -> Int {
    if *b == 0 {
        return Int::ZERO;
    }
    if let (I::Small(x), I::Small(y)) = (&a.0, &b.0)
        && let Some(q) = x.checked_div_euclid(*y)
    {
        return Int(I::Small(q));
    }
    let (a, b) = (a.to_big(), b.to_big());
    let (q, r) = a.div_rem(&b);
    Int::of_big(if r.is_negative() {
        if b.is_positive() { q - 1 } else { q + 1 }
    } else {
        q
    })
}
-/
def intDiv (a b : Z) : Z :=
  if intIsZero b then .small 0
  else
    match a, b with
    | .small x, .small y =>
      match i64CheckedDivEuclid x y with
      | some q => .small q
      | none => intDivBig a b
    | _, _ => intDivBig a b

/- source: Leanto/Backend/Rust/num.rs
fn int_rem(a: &Int, b: &Int) -> Int {
    if *b == 0 {
        return a.clone();
    }
    if let (I::Small(x), I::Small(y)) = (&a.0, &b.0)
        && let Some(r) = x.checked_rem_euclid(*y)
    {
        return Int(I::Small(r));
    }
    let (a, b) = (a.to_big(), b.to_big());
    let r = &a % &b;
    Int::of_big(if r.is_negative() { r + b.abs() } else { r })
}
-/
def intRem (a b : Z) : Z :=
  if intIsZero b then a
  else
    match a, b with
    | .small x, .small y =>
      match i64CheckedRemEuclid x y with
      | some r => .small r
      | none => intRemBig a b
    | _, _ => intRemBig a b

theorem intDivBig_spec {a b : Z} (hb0 : b.val ≠ 0) :
    intDivBig a b = Z.ofBig (a.val / b.val) := by
  have hfix := tdiv_fix_eq_ediv a.val b.val hb0
  unfold intDivBig
  simp only [Z.toBig_val, bigDivRem]
  rw [hfix]

theorem intRemBig_spec {a b : Z} (hb0 : b.val ≠ 0) :
    intRemBig a b = Z.ofBig (a.val % b.val) := by
  have hfix := tmod_fix_eq_emod a.val b.val hb0
  unfold intRemBig
  simp only [Z.toBig_val, bigRem, bigAbs]
  rw [← hfix]
  congr 1
  split
  · by_cases hp : 0 < b.val
    · rw [if_pos hp, Int.natAbs_of_nonneg (by omega)]
    · rw [if_neg hp, Int.ofNat_natAbs_of_nonpos (by omega)]; omega
  · rfl

theorem intDiv_spec {a b : Z} (ha : a.Ok) (hb : b.Ok) :
    (intDiv a b).Ok ∧ (intDiv a b).val = a.val / b.val := by
  have key := Z.ofBig_spec
  have hz := intIsZero_spec hb
  by_cases hb0 : b.val = 0
  · have hzt : intIsZero b = true := by rw [hz]; simpa using hb0
    unfold intDiv; rw [if_pos hzt, hb0, Int.ediv_zero]
    exact ⟨by show I64 0; simp [I64], rfl⟩
  · have hzf : ¬ intIsZero b = true := by rw [hz]; simpa using hb0
    have hbig := intDivBig_spec (a := a) hb0
    unfold intDiv; rw [if_neg hzf]
    cases a <;> cases b
    · rename_i x y
      have hy : y ≠ 0 := hb0
      dsimp only
      unfold i64CheckedDivEuclid
      rw [if_neg hy]
      by_cases hq : I64 (x / y)
      · rw [if_pos hq]; exact ⟨hq, rfl⟩
      · rw [if_neg hq, hbig]; exact key _
    all_goals (rw [hbig]; exact key _)

theorem intRem_spec {a b : Z} (ha : a.Ok) (hb : b.Ok) :
    (intRem a b).Ok ∧ (intRem a b).val = a.val % b.val := by
  have key := Z.ofBig_spec
  have hz := intIsZero_spec hb
  by_cases hb0 : b.val = 0
  · have hzt : intIsZero b = true := by rw [hz]; simpa using hb0
    unfold intRem; rw [if_pos hzt, hb0, Int.emod_zero]
    exact ⟨ha, rfl⟩
  · have hzf : ¬ intIsZero b = true := by rw [hz]; simpa using hb0
    have hbig := intRemBig_spec (a := a) hb0
    unfold intRem; rw [if_neg hzf]
    cases a <;> cases b
    · rename_i x y
      have hy : y ≠ 0 := hb0
      dsimp only
      unfold i64CheckedRemEuclid
      by_cases hq : y = 0 ∨ ¬ I64 (x / y)
      · rw [if_pos hq, hbig]; exact key _
      · rw [if_neg hq]
        have hr1 := Int.emod_nonneg x hy
        have hr2 := Int.emod_lt x hy
        have hxx : I64 x := ha
        have hyy : I64 y := hb
        simp only [I64] at hxx hyy ⊢
        refine ⟨⟨?_, ?_⟩, rfl⟩ <;> omega
    all_goals (rw [hbig]; exact key _)

/-! ### Conversions between `Nat` and `Int` -/

/- source: Leanto/Backend/Rust/num.rs
    pub fn to_nat(&self) -> Nat {
        match &self.0 {
            I::Small(n) => Nat::from(u64::try_from(*n).unwrap_or(0)),
            I::Big(b) => b.to_biguint().map(Nat::of_big).unwrap_or(Nat::ZERO),
        }
    }
-/
def Z.toNat (n : Z) : N :=
  match n with
  | .small n => .small ((u64TryFromI64 n).getD 0)
  | .big b => (bigToBigUint b).map N.ofBig |>.getD (.small 0)

theorem Z.toNat_spec {a : Z} (ha : a.Ok) : (Z.toNat a).Ok ∧ (Z.toNat a).val = a.val.toNat := by
  have key := N.ofBig_spec
  cases a with
  | small x =>
    have hx : I64 x := ha
    simp only [I64] at hx
    unfold Z.toNat u64TryFromI64
    by_cases h : 0 ≤ x
    · simp only [h, if_true, Option.getD_some]
      exact ⟨by show x.toNat < 2 ^ 64; omega, by show x.toNat = x.toNat; rfl⟩
    · simp only [h, if_false, Option.getD_none]
      exact ⟨by show 0 < 2 ^ 64; omega, by show 0 = x.toNat; omega⟩
  | big b =>
    unfold Z.toNat bigToBigUint
    by_cases h : 0 ≤ b
    · simp only [h, if_true, Option.map_some, Option.getD_some]
      have := key b.toNat
      exact ⟨this.1, by rw [this.2]; rfl⟩
    · simp only [h, if_false, Option.map_none, Option.getD_none]
      exact ⟨by show 0 < 2 ^ 64; omega, by show 0 = b.toNat; omega⟩

/- source: Leanto/Backend/Rust/num.rs
    pub fn nat_abs(&self) -> Nat {
        match &self.0 {
            I::Small(n) => Nat::from(n.unsigned_abs()),
            I::Big(b) => Nat::of_big(b.magnitude().clone()),
        }
    }
-/
def Z.natAbs (n : Z) : N :=
  match n with
  | .small n => .small (i64UnsignedAbs n)
  | .big b => N.ofBig (bigMagnitude b)

/- source: Leanto/Backend/Rust/num.rs
    fn from(n: Nat) -> Int {
        match n.0 {
            N::Small(x) => match i64::try_from(x) {
                Ok(y) => Int(I::Small(y)),
                Err(_) => Int(I::Big(Arc::new(BigInt::from(x)))),
            },
            N::Big(b) => Int(I::Big(Arc::new(BigInt::from((*b).clone())))),
        }
    }
-/
def Z.ofNat (n : N) : Z :=
  match n with
  | .small x =>
    match i64TryFromU64 x with
    | some y => .small y
    | none => .big x
  | .big b => .big b

theorem Z.ofNat_spec {n : N} (hn : n.Ok) : (Z.ofNat n).Ok ∧ (Z.ofNat n).val = (n.val : Int) := by
  cases n with
  | small x =>
    have hx : x < 2 ^ 64 := hn
    unfold Z.ofNat i64TryFromU64
    dsimp only
    by_cases h : x < 2 ^ 63
    · rw [if_pos h]; exact ⟨by show I64 x; simp only [I64]; omega, rfl⟩
    · rw [if_neg h]; exact ⟨by show ¬ I64 x; simp only [I64]; omega, rfl⟩
  | big b =>
    have hb : 2 ^ 64 ≤ b := hn
    exact ⟨by show ¬ I64 b; simp only [I64]; omega, rfl⟩

end Correctness.Runtime.Rust
