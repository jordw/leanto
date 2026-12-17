import Leanto.Runtime.HostRust
import Leanto.Runtime.TS
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-!
# Rust runtime `Nat`/`Int` equal Lean's (link 4 of the end-to-end chain, proofs-0.8)

Model-based proofs about `runtime/rs/rt.rs` (the `bigint` feature): the `Nat`
and `Int` types with their small/big representation, the arithmetic and
comparison operators, the conversions the generated Rust calls, and the
`Int8`..`Int64` helpers `sint_of_int*` and `sint_pow*`.

Method (as `Go.lean`):
* Each runtime function is transcribed and quoted verbatim in a source block
  (checked by tests/correctness/run.sh).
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
* Not proved: `FromStr`/`parse_decimal`, `Display`, `Hash`.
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

/- source: runtime/rs/rt.rs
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

/- source: runtime/rs/rt.rs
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

/- source: runtime/rs/rt.rs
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

/- source: runtime/rs/rt.rs
    pub fn to_usize(&self) -> Option<usize> {
        self.to_u64().and_then(|n| usize::try_from(n).ok())
    }
-/
def N.toUsize (n : N) : Option Nat :=
  (n.toU64).bind (fun n => usizeTryFrom n)

theorem N.toU64_spec {n : N} (h : n.Ok) :
    (n.toU64 = some n.val ∧ n.val < 2 ^ 64) ∨ (n.toU64 = none ∧ 2 ^ 64 ≤ n.val) := by
  cases n with
  | small x => left; exact ⟨rfl, h⟩
  | big b => right; exact ⟨rfl, h⟩

theorem N.toUsize_spec {n : N} (h : n.Ok) :
    (n.val < 2 ^ 64 → n.toUsize = some n.val) ∧ (2 ^ 64 ≤ n.val → n.toUsize = none) := by
  cases n with
  | small x =>
    simp only [N.Ok, N.val] at h ⊢
    refine ⟨fun _ => ?_, fun h' => absurd h (by omega)⟩
    simp [N.toUsize, N.toU64, usizeTryFrom, h]
  | big b =>
    simp only [N.Ok, N.val] at h ⊢
    exact ⟨fun h' => absurd h' (by omega), fun _ => rfl⟩

/- source: runtime/rs/rt.rs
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

/-- `UInt64.ofNat`: `to_u64_wrapping`. -/
theorem N.toU64Wrapping_uint64 {n : N} (h : n.Ok) :
    n.toU64Wrapping = (UInt64.ofNat n.val).toNat := by
  rw [N.toU64Wrapping_spec h]; simp

/- source: runtime/rs/rt.rs
    pub fn to_u32_wrapping(&self) -> u32 {
        self.to_u64_wrapping() as u32
    }
-/
def N.toU32Wrapping (n : N) : Nat := u64AsUN 32 n.toU64Wrapping

/- source: runtime/rs/rt.rs
    pub fn to_u16_wrapping(&self) -> u16 {
        self.to_u64_wrapping() as u16
    }
-/
def N.toU16Wrapping (n : N) : Nat := u64AsUN 16 n.toU64Wrapping

/- source: runtime/rs/rt.rs
    pub fn to_u8_wrapping(&self) -> u8 {
        self.to_u64_wrapping() as u8
    }
-/
def N.toU8Wrapping (n : N) : Nat := u64AsUN 8 n.toU64Wrapping

/- source: runtime/rs/rt.rs
    pub fn to_i64_wrapping(&self) -> i64 {
        self.to_u64_wrapping() as i64
    }
-/
def N.toI64Wrapping (n : N) : Int := u64AsIN 64 n.toU64Wrapping

/- source: runtime/rs/rt.rs
    pub fn to_i32_wrapping(&self) -> i32 {
        self.to_u64_wrapping() as i32
    }
-/
def N.toI32Wrapping (n : N) : Int := u64AsIN 32 n.toU64Wrapping

/- source: runtime/rs/rt.rs
    pub fn to_i16_wrapping(&self) -> i16 {
        self.to_u64_wrapping() as i16
    }
-/
def N.toI16Wrapping (n : N) : Int := u64AsIN 16 n.toU64Wrapping

/- source: runtime/rs/rt.rs
    pub fn to_i8_wrapping(&self) -> i8 {
        self.to_u64_wrapping() as i8
    }
-/
def N.toI8Wrapping (n : N) : Int := u64AsIN 8 n.toU64Wrapping

theorem bmod_congr {x y : Int} {m : Nat} (h : x % (m : Int) = y % (m : Int)) : x.bmod m = y.bmod m := by
  unfold Int.bmod; rw [h]

theorem pow_dvd_mod (w x : Nat) (hw : w ≤ 64) : x % 2 ^ 64 % 2 ^ w = x % 2 ^ w :=
  Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 2 hw)

/-- `UInt32.ofNat`, `UInt16.ofNat`, `UInt8.ofNat`. -/
theorem N.toU32Wrapping_spec {n : N} (h : n.Ok) : n.toU32Wrapping = (UInt32.ofNat n.val).toNat := by
  unfold N.toU32Wrapping u64AsUN; rw [N.toU64Wrapping_spec h, pow_dvd_mod 32 _ (by omega)]; simp
theorem N.toU16Wrapping_spec {n : N} (h : n.Ok) : n.toU16Wrapping = (UInt16.ofNat n.val).toNat := by
  unfold N.toU16Wrapping u64AsUN; rw [N.toU64Wrapping_spec h, pow_dvd_mod 16 _ (by omega)]; simp
theorem N.toU8Wrapping_spec {n : N} (h : n.Ok) : n.toU8Wrapping = (UInt8.ofNat n.val).toNat := by
  unfold N.toU8Wrapping u64AsUN; rw [N.toU64Wrapping_spec h, pow_dvd_mod 8 _ (by omega)]; simp

theorem u64AsIN_val (w : Nat) (hw : w ≤ 64) (x : Nat) : u64AsIN w (x % 2 ^ 64) = (x : Int).bmod (2 ^ w) := by
  unfold u64AsIN
  apply bmod_congr
  have := pow_dvd_mod w x hw
  have h2 : ((x % 2 ^ 64 : Nat) : Int) % ((2 ^ w : Nat) : Int) = ((x % 2 ^ 64 % 2 ^ w : Nat) : Int) := by
    rw [← Int.natCast_emod]
  rw [h2, this, ← Int.natCast_emod]

theorem bv_ofNat_toInt (w k : Nat) : (BitVec.ofNat w k).toInt = (k : Int).bmod (2 ^ w) := by
  rw [← BitVec.ofInt_natCast, BitVec.toInt_ofInt]

/-- `Int8.ofNat` ... `Int64.ofNat`: `BitVec.ofNat w n`, read as a signed value. -/
theorem N.toI8Wrapping_spec {n : N} (h : n.Ok) : n.toI8Wrapping = (Int8.ofNat n.val).toInt := by
  unfold N.toI8Wrapping; rw [N.toU64Wrapping_spec h, u64AsIN_val 8 (by omega)]
  exact (bv_ofNat_toInt 8 n.val).symm
theorem N.toI16Wrapping_spec {n : N} (h : n.Ok) : n.toI16Wrapping = (Int16.ofNat n.val).toInt := by
  unfold N.toI16Wrapping; rw [N.toU64Wrapping_spec h, u64AsIN_val 16 (by omega)]
  exact (bv_ofNat_toInt 16 n.val).symm
theorem N.toI32Wrapping_spec {n : N} (h : n.Ok) : n.toI32Wrapping = (Int32.ofNat n.val).toInt := by
  unfold N.toI32Wrapping; rw [N.toU64Wrapping_spec h, u64AsIN_val 32 (by omega)]
  exact (bv_ofNat_toInt 32 n.val).symm
theorem N.toI64Wrapping_spec {n : N} (h : n.Ok) : n.toI64Wrapping = (Int64.ofNat n.val).toInt := by
  unfold N.toI64Wrapping; rw [N.toU64Wrapping_spec h, u64AsIN_val 64 (by omega)]
  exact (bv_ofNat_toInt 64 n.val).symm

/-! ### Comparison and the four-way arithmetic -/

/- source: runtime/rs/rt.rs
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

/- source: runtime/rs/rt.rs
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

/- source: runtime/rs/rt.rs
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

/- source: runtime/rs/rt.rs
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

/- source: runtime/rs/rt.rs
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

/- source: runtime/rs/rt.rs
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

/-! ### Shifts, bitwise operations, `pow` -/

/- source: runtime/rs/rt.rs
fn nat_shl(a: &Nat, b: &Nat) -> Nat {
    if *a == 0 {
        return Nat::ZERO;
    }
    let s = b.to_usize().expect("leanto: shift amount out of range");
    if let N::Small(x) = &a.0
        && s < 64
        && x.leading_zeros() as usize >= s
    {
        return Nat(N::Small(x << s));
    }
    Nat::of_big(a.to_big() << s)
}
-/
/-- `none` is the runtime's panic (`expect`: a shift amount above `usize`). -/
def natShl (a b : N) : Option N :=
  if natIsZero a then some (.small 0)
  else
    match b.toUsize with
    | none => none
    | some s =>
      match a with
      | .small x =>
        if s < 64 ∧ u64LeadingZeros x ≥ s then some (.small (u64Shl x s))
        else some (N.ofBig (bigUShl a.toBig s))
      | _ => some (N.ofBig (bigUShl a.toBig s))

theorem lz_shift {x s : Nat} (hx : x ≠ 0) (hx64 : x < 2 ^ 64) (hlz : u64LeadingZeros x ≥ s) : x * 2 ^ s < 2 ^ 64 := by
  unfold u64LeadingZeros at hlz
  simp only [hx, if_false] at hlz
  have h1 : x < 2 ^ (Nat.log2 x + 1) := Nat.lt_log2_self
  have h3 : Nat.log2 x < 64 := (Nat.log2_lt hx).mpr hx64
  have h2 : Nat.log2 x + 1 + s ≤ 64 := by omega
  calc x * 2 ^ s < 2 ^ (Nat.log2 x + 1) * 2 ^ s := Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos s)
    _ = 2 ^ (Nat.log2 x + 1 + s) := (Nat.pow_add ..).symm
    _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) h2

theorem natShl_spec {a b : N} (ha : a.Ok) (hb : b.Ok) :
    (∀ r, natShl a b = some r → r.Ok ∧ r.val = a.val * 2 ^ b.val) ∧
    (natShl a b = none → 2 ^ 64 ≤ b.val ∧ a.val ≠ 0) := by
  have key := N.ofBig_spec
  have hz := natIsZero_spec ha
  have hu := N.toUsize_spec hb
  unfold natShl
  by_cases ha0 : a.val = 0
  · have hzt : natIsZero a = true := by rw [hz]; simpa using ha0
    rw [if_pos hzt]
    refine ⟨fun r hr => ?_, fun h => by simp at h⟩
    cases hr
    refine ⟨by show 0 < 2 ^ 64; omega, ?_⟩
    show 0 = a.val * 2 ^ b.val; rw [ha0]; simp
  · have hzf : ¬ natIsZero a = true := by rw [hz]; simpa using ha0
    rw [if_neg hzf]
    by_cases hbs : b.val < 2 ^ 64
    · rw [hu.1 hbs]
      cases a with
      | small x =>
        change x < 2 ^ 64 at ha
        change ¬ x = 0 at ha0
        dsimp only
        by_cases hc : b.val < 64 ∧ u64LeadingZeros x ≥ b.val
        · rw [if_pos hc]
          refine ⟨fun r hr => ?_, fun h => by simp at h⟩
          cases Option.some.inj hr
          have hl := lz_shift ha0 ha hc.2
          unfold u64Shl
          rw [Nat.mod_eq_of_lt hl]
          exact ⟨hl, rfl⟩
        · rw [if_neg hc]
          refine ⟨fun r hr => ?_, fun h => by simp at h⟩
          cases Option.some.inj hr
          exact key _
      | big x =>
        dsimp only
        refine ⟨fun r hr => ?_, fun h => by simp at h⟩
        cases Option.some.inj hr
        exact key _
    · have hbs' : 2 ^ 64 ≤ b.val := by omega
      rw [hu.2 hbs']
      exact ⟨fun r hr => by simp at hr, fun _ => ⟨hbs', ha0⟩⟩

/- source: runtime/rs/rt.rs
fn nat_shr(a: &Nat, b: &Nat) -> Nat {
    let Some(s) = b.to_u64() else {
        return Nat::ZERO;
    };
    match &a.0 {
        N::Small(x) => Nat(N::Small(if s >= 64 { 0 } else { x >> s })),
        N::Big(x) => match usize::try_from(s) {
            Ok(s) => Nat::of_big(&**x >> s),
            Err(_) => Nat::ZERO,
        },
    }
}
-/
def natShr (a b : N) : N :=
  match b.toU64 with
  | none => .small 0
  | some s =>
    match a with
    | .small x => .small (if s ≥ 64 then 0 else u64Shr x s)
    | .big x =>
      match usizeTryFrom s with
      | some s => N.ofBig (bigUShr x s)
      | none => .small 0

/-- H-size, stated without the literal `2^(2^64)` (which the kernel will not evaluate): the
value is below `2^y` for every `y ≥ 2^64`, i.e. below `2^(2^64)`, a bound no `BigUint`
reaches (it would need over 2 EiB of memory). -/
def Huge (n : Nat) : Prop := ∀ y, 2 ^ 64 ≤ y → n < 2 ^ y

/-- `a >> b` is `a / 2^b`. For a big `b` the runtime answers 0, which is right
for every value below `2^(2^64)` (H-size: larger values need more memory than a
`Vec` can hold). -/
theorem natShr_spec {a b : N} (ha : a.Ok) (hb : b.Ok) (hsize : Huge a.val) :
    (natShr a b).Ok ∧ (natShr a b).val = a.val / 2 ^ b.val := by
  have key := N.ofBig_spec
  cases b with
  | big y =>
    have hy : 2 ^ 64 ≤ y := hb
    have : a.val / 2 ^ y = 0 := Nat.div_eq_of_lt
      (hsize y hy)
    unfold natShr
    refine ⟨by show 0 < 2 ^ 64; omega, ?_⟩
    show 0 = a.val / 2 ^ y
    rw [this]
  | small s =>
    have hs : s < 2 ^ 64 := hb
    unfold natShr
    dsimp only [N.toU64]
    cases a with
    | small x =>
      have hx : x < 2 ^ 64 := ha
      dsimp only
      by_cases h64 : s ≥ 64
      · rw [if_pos h64]
        refine ⟨by show 0 < 2 ^ 64; omega, ?_⟩
        show 0 = x / 2 ^ s
        have : x < 2 ^ s := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) h64)
        rw [Nat.div_eq_of_lt this]
      · rw [if_neg h64]
        refine ⟨Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx, ?_⟩
        show x / 2 ^ s = x / 2 ^ s
        rfl
    | big x =>
      dsimp only
      unfold usizeTryFrom
      rw [if_pos hs]
      exact key _

/- source: runtime/rs/rt.rs
fn nat_and(a: &Nat, b: &Nat) -> Nat {
    if let (N::Small(x), N::Small(y)) = (&a.0, &b.0) {
        return Nat(N::Small(x & y));
    }
    Nat::of_big(a.to_big() & b.to_big())
}
-/
def natAnd (a b : N) : N :=
  match a, b with
  | .small x, .small y => .small (u64And x y)
  | _, _ => N.ofBig (bigUAnd a.toBig b.toBig)

/- source: runtime/rs/rt.rs
fn nat_or(a: &Nat, b: &Nat) -> Nat {
    if let (N::Small(x), N::Small(y)) = (&a.0, &b.0) {
        return Nat(N::Small(x | y));
    }
    Nat::of_big(a.to_big() | b.to_big())
}
-/
def natOr (a b : N) : N :=
  match a, b with
  | .small x, .small y => .small (u64Or x y)
  | _, _ => N.ofBig (bigUOr a.toBig b.toBig)

/- source: runtime/rs/rt.rs
fn nat_xor(a: &Nat, b: &Nat) -> Nat {
    if let (N::Small(x), N::Small(y)) = (&a.0, &b.0) {
        return Nat(N::Small(x ^ y));
    }
    Nat::of_big(a.to_big() ^ b.to_big())
}
-/
def natXor (a b : N) : N :=
  match a, b with
  | .small x, .small y => .small (u64Xor x y)
  | _, _ => N.ofBig (bigUXor a.toBig b.toBig)

theorem natAnd_spec {a b : N} (ha : a.Ok) (hb : b.Ok) :
    (natAnd a b).Ok ∧ (natAnd a b).val = a.val &&& b.val := by
  have key := N.ofBig_spec
  cases a <;> cases b <;> simp only [natAnd, N.Ok, N.val, N.toBig, bigUAnd] at ha hb ⊢
  · exact ⟨Nat.lt_of_le_of_lt Nat.and_le_left ha, rfl⟩
  all_goals exact key _

theorem natOr_spec {a b : N} (ha : a.Ok) (hb : b.Ok) :
    (natOr a b).Ok ∧ (natOr a b).val = a.val ||| b.val := by
  have key := N.ofBig_spec
  cases a <;> cases b <;> simp only [natOr, N.Ok, N.val, N.toBig, bigUOr] at ha hb ⊢
  · exact ⟨Nat.or_lt_two_pow ha hb, rfl⟩
  all_goals exact key _

theorem natXor_spec {a b : N} (ha : a.Ok) (hb : b.Ok) :
    (natXor a b).Ok ∧ (natXor a b).val = a.val ^^^ b.val := by
  have key := N.ofBig_spec
  cases a <;> cases b <;> simp only [natXor, N.Ok, N.val, N.toBig, bigUXor] at ha hb ⊢
  · exact ⟨Nat.xor_lt_two_pow ha hb, rfl⟩
  all_goals exact key _

/- source: runtime/rs/rt.rs
    pub fn pow(&self, e: &Nat) -> Nat {
        if let N::Small(x) = &self.0
            && *x <= 1
        {
            return if *e == 0 { Nat::from(1) } else { self.clone() };
        }
        let e = u32::try_from(e.to_u64().expect("leanto: exponent out of range"))
            .expect("leanto: exponent out of range");
        if let N::Small(x) = &self.0
            && let Some(z) = x.checked_pow(e)
        {
            return Nat(N::Small(z));
        }
        Nat::of_big(self.to_big().pow(e))
    }
-/
/-- The part of `pow` after the base-0-or-1 shortcut. `none` is a panic: an exponent
that does not fit `u32` (`expect`). -/
def natPowRest (a e : N) : Option N :=
  match e.toU64 with
  | none => none
  | some e64 =>
    match u32TryFrom e64 with
    | none => none
    | some e32 =>
      match a with
      | .small x =>
        match u64CheckedPow x e32 with
        | some z => some (.small z)
        | none => some (N.ofBig (bigUPow a.toBig e32))
      | _ => some (N.ofBig (bigUPow a.toBig e32))

/-- `pow`, as transcribed: the shortcut, then `natPowRest`. -/
def natPow (a e : N) : Option N :=
  match a with
  | .small x => if x ≤ 1 then some (if natIsZero e then .small 1 else a) else natPowRest a e
  | _ => natPowRest a e

theorem natPowRest_spec {a e : N} (ha : a.Ok) (he : e.Ok) :
    (∀ r, natPowRest a e = some r → r.Ok ∧ r.val = a.val ^ e.val) ∧
    (natPowRest a e = none → 2 ^ 32 ≤ e.val) := by
  have key := N.ofBig_spec
  have hu := N.toU64_spec he
  unfold natPowRest
  rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1]
    dsimp only
    unfold u32TryFrom
    by_cases h32 : e.val < 2 ^ 32
    · rw [if_pos h32]
      refine ⟨fun r hr => ?_, fun h => ?_⟩
      · cases a with
        | small x =>
          dsimp only at hr
          unfold u64CheckedPow at hr
          by_cases hp : x ^ e.val < 2 ^ 64
          · rw [if_pos hp] at hr
            cases Option.some.inj hr
            exact ⟨hp, rfl⟩
          · rw [if_neg hp] at hr
            cases Option.some.inj hr
            exact key _
        | big x =>
          cases Option.some.inj hr
          exact key _
      · cases a with
        | small x =>
          dsimp only at h
          unfold u64CheckedPow at h
          split at h <;> simp at h
        | big x => simp at h
    · rw [if_neg h32]
      exact ⟨fun r hr => by simp at hr, fun _ => by omega⟩
  · rw [h1]
    exact ⟨fun r hr => by simp at hr, fun _ => by omega⟩

/-- `Nat.pow`, with `none` (panic) only for a base above 1 and an exponent of `2^32` or more. -/
theorem natPow_spec {a e : N} (ha : a.Ok) (he : e.Ok) :
    (∀ r, natPow a e = some r → r.Ok ∧ r.val = a.val ^ e.val) ∧
    (natPow a e = none → 2 ≤ a.val ∧ 2 ^ 32 ≤ e.val) := by
  have hz := natIsZero_spec he
  have hr := natPowRest_spec ha he
  unfold natPow
  cases a with
  | big x =>
    have hx : 2 ^ 64 ≤ x := ha
    exact ⟨hr.1, fun h => ⟨by show 2 ≤ x; omega, hr.2 h⟩⟩
  | small x =>
    have hx : x < 2 ^ 64 := ha
    dsimp only
    by_cases hx1 : x ≤ 1
    · rw [if_pos hx1]
      refine ⟨fun r hrr => ?_, fun h => by simp at h⟩
      cases Option.some.inj hrr
      by_cases he0 : e.val = 0
      · have : natIsZero e = true := by rw [hz]; simpa using he0
        rw [if_pos this]
        refine ⟨by show 1 < 2 ^ 64; omega, ?_⟩
        show 1 = x ^ e.val; rw [he0]; simp
      · have : ¬ natIsZero e = true := by rw [hz]; simpa using he0
        rw [if_neg this]
        refine ⟨hx, ?_⟩
        show x = x ^ e.val
        rcases (by omega : x = 0 ∨ x = 1) with h0 | h1
        · subst h0; rw [Nat.zero_pow (by omega)]
        · subst h1; simp
    · rw [if_neg hx1]
      exact ⟨hr.1, fun h => ⟨by show 2 ≤ x; omega, hr.2 h⟩⟩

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

/- source: runtime/rs/rt.rs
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

/- source: runtime/rs/rt.rs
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

/- source: runtime/rs/rt.rs
    pub fn to_i64(&self) -> Option<i64> {
        match &self.0 {
            I::Small(n) => Some(*n),
            I::Big(_) => None,
        }
    }
-/
def Z.toI64 (n : Z) : Option Int :=
  match n with
  | .small n => some n
  | .big _ => none

/- source: runtime/rs/rt.rs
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

/- source: runtime/rs/rt.rs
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

/- source: runtime/rs/rt.rs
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

/- source: runtime/rs/rt.rs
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

/- source: runtime/rs/rt.rs
fn int_neg(a: &Int) -> Int {
    if let I::Small(x) = &a.0
        && let Some(z) = x.checked_neg()
    {
        return Int(I::Small(z));
    }
    Int::of_big(-a.to_big())
}
-/
def intNeg (a : Z) : Z :=
  match a with
  | .small x =>
    match i64CheckedNeg x with
    | some z => .small z
    | none => Z.ofBig (bigNeg a.toBig)
  | _ => Z.ofBig (bigNeg a.toBig)

theorem intNeg_spec {a : Z} (ha : a.Ok) : (intNeg a).Ok ∧ (intNeg a).val = -a.val := by
  have key := Z.ofBig_spec
  cases a <;> simp only [intNeg, Z.Ok, Z.val, Z.toBig, bigNeg] at ha ⊢
  · rename_i x
    by_cases hlt : I64 (-x)
    · simp [i64CheckedNeg, hlt, Z.Ok, Z.val]
    · simp only [i64CheckedNeg, hlt, if_false]; exact key _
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

/- source: runtime/rs/rt.rs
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

/- source: runtime/rs/rt.rs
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

/- source: runtime/rs/rt.rs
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

/- source: runtime/rs/rt.rs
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

theorem Z.natAbs_spec {a : Z} (ha : a.Ok) : (Z.natAbs a).Ok ∧ (Z.natAbs a).val = a.val.natAbs := by
  have key := N.ofBig_spec
  cases a with
  | small x =>
    have hx : I64 x := ha
    simp only [I64] at hx
    exact ⟨by show x.natAbs < 2 ^ 64; omega, rfl⟩
  | big b => exact key _

/- source: runtime/rs/rt.rs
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

/-! ### `IntN.ofInt` and `IntN.pow` -/

/- source: runtime/rs/rt.rs
fn sint_from_big(bits: u32, b: &BigInt) -> i64 {
    let mask = (BigInt::one() << bits) - BigInt::one();
    let masked = b & mask; // the low `bits` bits, twos-complement
    if bits >= 64 {
        return masked.to_u64().unwrap_or(0) as i64;
    }
    let v = masked.to_u64().unwrap_or(0);
    let half = 1i64 << (bits - 1);
    if v >= half as u64 { (v as i64) - (1i64 << bits) } else { v as i64 }
}
-/
def sintFromBig (bits : Nat) (b : Int) : Int :=
  let mask := (2 ^ bits : Int) - 1
  let masked := bigAndLowMask b mask
  if bits ≥ 64 then u64AsIN 64 ((bigToU64 masked).getD 0)
  else
    let v := (bigToU64 masked).getD 0
    let half : Int := 2 ^ (bits - 1)
    if (v : Int) ≥ half then (v : Int) - 2 ^ bits else v

theorem bmod_pow_def (w : Nat) (x : Int) :
    x.bmod (2 ^ w) = if x % (2 ^ w : Int) < (2 ^ w + 1) / 2 then x % (2 ^ w : Int) else x % (2 ^ w : Int) - 2 ^ w := by
  rw [Int.bmod_def]; push_cast; rfl

theorem sintFromBig_lt (bits : Nat) (hb : 1 ≤ bits) (hb' : bits < 64) (b : Int) :
    sintFromBig bits b = b.bmod (2 ^ bits) := by
  unfold sintFromBig bigAndLowMask bigToU64
  have hM : (2 : Int) ^ bits = 2 * 2 ^ (bits - 1) := by
    rw [← Int.pow_succ']; congr 1; omega
  have hlt : (2 : Int) ^ bits < 2 ^ 64 := by
    have : 2 ^ bits < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hb'
    exact_mod_cast this
  have hpos : (0 : Int) < 2 ^ bits := by exact_mod_cast Nat.two_pow_pos bits
  have h1 := Int.emod_nonneg b (by omega : (2 : Int) ^ bits ≠ 0)
  have h2 := Int.emod_lt_of_pos b hpos
  simp only [Int.sub_add_cancel, bmod_pow_def]
  have hc : 0 ≤ b % 2 ^ bits ∧ b % 2 ^ bits < 2 ^ 64 := ⟨h1, by omega⟩
  have hn : ¬ (bits ≥ 64) := by omega
  simp only [hc, hn, and_self, ↓reduceIte, Option.getD_some, Int.toNat_of_nonneg h1]
  generalize (2 : Int) ^ bits = M at *
  generalize (2 : Int) ^ (bits - 1) = H at *
  split <;> split <;> omega

theorem sintFromBig_64 (b : Int) : sintFromBig 64 b = b.bmod (2 ^ 64) := by
  unfold sintFromBig bigAndLowMask bigToU64 u64AsIN
  have h1 := Int.emod_nonneg b (by decide : (2 : Int) ^ 64 ≠ 0)
  have h2 := Int.emod_lt_of_pos b (by decide : (0 : Int) < 2 ^ 64)
  simp only [Int.sub_add_cancel]
  have hc : 0 ≤ b % 2 ^ 64 ∧ b % 2 ^ 64 < 2 ^ 64 := ⟨h1, h2⟩
  simp only [hc, and_self, ↓reduceIte, Option.getD_some, Int.toNat_of_nonneg h1, Nat.le_refl]
  apply bmod_congr
  simp

/-- `IntN.ofInt`: `sint_from_big` is `Int.bmod` by `2^bits` (the signed residue). -/
theorem sintFromBig_spec (bits : Nat) (hb : bits = 8 ∨ bits = 16 ∨ bits = 32 ∨ bits = 64) (b : Int) :
    sintFromBig bits b = b.bmod (2 ^ bits) := by
  rcases hb with rfl | rfl | rfl | rfl
  · exact sintFromBig_lt 8 (by omega) (by omega) b
  · exact sintFromBig_lt 16 (by omega) (by omega) b
  · exact sintFromBig_lt 32 (by omega) (by omega) b
  · exact sintFromBig_64 b


/- source: runtime/rs/rt.rs
pub fn sint_of_int8(i: &Int) -> i8 { sint_from_big(8, &i.to_big()) as i8 }
-/
def sintOfInt8 (i : Z) : Int := i64AsIN 8 (sintFromBig 8 i.toBig)

/- source: runtime/rs/rt.rs
pub fn sint_of_int16(i: &Int) -> i16 { sint_from_big(16, &i.to_big()) as i16 }
-/
def sintOfInt16 (i : Z) : Int := i64AsIN 16 (sintFromBig 16 i.toBig)

/- source: runtime/rs/rt.rs
pub fn sint_of_int32(i: &Int) -> i32 { sint_from_big(32, &i.to_big()) as i32 }
-/
def sintOfInt32 (i : Z) : Int := i64AsIN 32 (sintFromBig 32 i.toBig)

/- source: runtime/rs/rt.rs
pub fn sint_of_int64(i: &Int) -> i64 { sint_from_big(64, &i.to_big()) }
-/
def sintOfInt64 (i : Z) : Int := sintFromBig 64 i.toBig

/-- `x.bmod m` is already in range, so a second `as iN` does not change it. -/
theorem bmod_bmod (x : Int) (m : Nat) : (x.bmod m).bmod m = x.bmod m := by
  exact bmod_congr Int.bmod_emod

theorem sintOfInt8_spec (i : Z) : sintOfInt8 i = (Int8.ofInt i.val).toInt := by
  unfold sintOfInt8 i64AsIN; rw [sintFromBig_spec 8 (by omega), Z.toBig_val, bmod_bmod]; exact Int8.toInt_ofInt.symm
theorem sintOfInt16_spec (i : Z) : sintOfInt16 i = (Int16.ofInt i.val).toInt := by
  unfold sintOfInt16 i64AsIN; rw [sintFromBig_spec 16 (by omega), Z.toBig_val, bmod_bmod]; exact Int16.toInt_ofInt.symm
theorem sintOfInt32_spec (i : Z) : sintOfInt32 i = (Int32.ofInt i.val).toInt := by
  unfold sintOfInt32 i64AsIN; rw [sintFromBig_spec 32 (by omega), Z.toBig_val, bmod_bmod]; exact Int32.toInt_ofInt.symm
theorem sintOfInt64_spec (i : Z) : sintOfInt64 i = (Int64.ofInt i.val).toInt := by
  unfold sintOfInt64; rw [sintFromBig_spec 64 (by omega), Z.toBig_val]; exact Int64.toInt_ofInt.symm


/- source: runtime/rs/rt.rs
fn sint_mul_by(a: i64, b: i64, bits: u32) -> i64 {
    match bits {
        8 => (a as i8).wrapping_mul(b as i8) as i64,
        16 => (a as i16).wrapping_mul(b as i16) as i64,
        32 => (a as i32).wrapping_mul(b as i32) as i64,
        _ => a.wrapping_mul(b),
    }
}
-/
def sintMulBy (a b : Int) (bits : Nat) : Int :=
  match bits with
  | 8 => wrappingMulN 8 (i64AsIN 8 a) (i64AsIN 8 b)
  | 16 => wrappingMulN 16 (i64AsIN 16 a) (i64AsIN 16 b)
  | 32 => wrappingMulN 32 (i64AsIN 32 a) (i64AsIN 32 b)
  | _ => wrappingMulN 64 a b

theorem sintMulBy_spec (bits : Nat) (hb : bits = 8 ∨ bits = 16 ∨ bits = 32 ∨ bits = 64) (a b : Int) :
    sintMulBy a b bits = (a * b).bmod (2 ^ bits) := by
  have gen : ∀ w : Nat, wrappingMulN w (i64AsIN w a) (i64AsIN w b) = (a * b).bmod (2 ^ w) := by
    intro w
    unfold wrappingMulN i64AsIN
    apply bmod_congr
    rw [Int.mul_emod, Int.bmod_emod, Int.bmod_emod, ← Int.mul_emod]
  rcases hb with rfl | rfl | rfl | rfl
  · exact gen 8
  · exact gen 16
  · exact gen 32
  · rfl

/-- The loop of `sint_pow_generic`: `for i in 0..e.bits()`, `i` the bit index, `k` the bits left. -/
def powLoop (bits : Nat) (e : Nat) : Nat → Nat → Int → Int → Int
  | _, 0, acc, _ => acc
  | i, k + 1, acc, base =>
    powLoop bits e (i + 1) k (if bigUBit e i then sintMulBy acc base bits else acc)
      (sintMulBy base base bits)

/- source: runtime/rs/rt.rs
fn sint_pow_generic(bits: u32, a: i64, n: &Nat) -> i64 {
    let mut acc = sint_from_big(bits, &BigInt::from(1));
    let mut base = a;
    let e = n.to_big();
    for i in 0..e.bits() {
        if e.bit(i) { acc = sint_mul_by(acc, base, bits); }
        base = sint_mul_by(base, base, bits);
    }
    acc
}
-/
def sintPowGeneric (bits : Nat) (a : Int) (n : N) : Int :=
  let acc := sintFromBig bits 1
  let e := n.toBig
  powLoop bits e 0 (bigUBits e) acc a

open Correctness.Runtime.TS in
theorem powLoop_eq (bits : Nat) (hb : bits = 8 ∨ bits = 16 ∨ bits = 32 ∨ bits = 64) (e : Nat) :
    ∀ k i : Nat, ∀ acc base : Int, e / 2 ^ i < 2 ^ k →
      powLoop bits e i k acc base = sintPowLoop bits acc base (e / 2 ^ i) := by
  have hw : 1 ≤ bits := by omega
  have hm : ∀ x y : Int, sintMulBy x y bits = asIntN bits (x * y) := by
    intro x y; rw [sintMulBy_spec bits hb, bmod_eq_asIntN bits hw]
  intro k
  induction k with
  | zero =>
    intro i acc base h
    have : e / 2 ^ i = 0 := by simpa using h
    rw [this, sintPowLoop_zero]; rfl
  | succ k ih =>
    intro i acc base h
    have hdiv : e / 2 ^ (i + 1) = e / 2 ^ i / 2 := by rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
    have hbit : bigUBit e i = decide (e / 2 ^ i % 2 = 1) := by
      unfold bigUBit
      rw [Nat.testBit_eq_decide_div_mod_eq]
    unfold powLoop
    by_cases h0 : e / 2 ^ i = 0
    · have hf : bigUBit e i = false := by rw [hbit, h0]; rfl
      rw [hf, h0, sintPowLoop_zero]
      simp only [Bool.false_eq_true, if_false]
      rw [ih (i + 1) acc _ (by rw [hdiv, h0]; simpa using Nat.two_pow_pos k), hdiv, h0]
      simp [sintPowLoop_zero]
    · rw [sintPowLoop_ne bits acc base _ h0, hbit, ← hdiv]
      have hlt : e / 2 ^ (i + 1) < 2 ^ k := by
        rw [hdiv]; rw [Nat.pow_succ] at h; omega
      have := ih (i + 1) (if decide (e / 2 ^ i % 2 = 1) = true then sintMulBy acc base bits else acc)
        (sintMulBy base base bits) hlt
      rw [this, hm base base]
      congr 1
      by_cases hp : e / 2 ^ i % 2 = 1
      · simp [hp, hm]
      · simp [hp]


theorem i64AsIN_toInt {w : Nat} (hw : 1 ≤ w) (v : BitVec w) : i64AsIN w v.toInt = v.toInt := by
  unfold i64AsIN
  have h1 := BitVec.le_toInt v
  have h2 := BitVec.toInt_lt (x := v)
  have hM : (2 : Int) ^ w = 2 * 2 ^ (w - 1) := by
    rw [← Int.pow_succ']; congr 1; omega
  apply Int.bmod_eq_of_le_mul_two
  · push_cast; omega
  · push_cast; omega

theorem bigUBits_spec (e : Nat) : e / 2 ^ 0 < 2 ^ (bigUBits e) := by
  unfold bigUBits
  rw [Nat.pow_zero, Nat.div_one]
  by_cases h : e = 0
  · simp [h]
  · rw [if_neg h]; exact Nat.lt_log2_self

/-- `IntN.pow` as the runtime computes it: the bit loop over `n`, every product wrapped. -/
theorem sintPowGeneric_spec (bits : Nat) (hb : bits = 8 ∨ bits = 16 ∨ bits = 32 ∨ bits = 64)
    (a : Int) (n : N) :
    sintPowGeneric bits a n = (BitVec.ofInt bits a ^ n.val).toInt := by
  have h1 : sintFromBig bits 1 = 1 := by
    rw [sintFromBig_spec bits hb]
    rcases hb with rfl | rfl | rfl | rfl <;> decide
  unfold sintPowGeneric
  simp only [h1, N.toBig_val]
  rw [powLoop_eq bits hb n.val _ 0 _ _ (bigUBits_spec n.val), Nat.pow_zero, Nat.div_one]
  exact Correctness.Runtime.TS.sintPow_correct bits hb a n.val

/- source: runtime/rs/rt.rs
pub fn sint_pow8(a: i8, n: &Nat) -> i8 { sint_pow_generic(8, a as i64, n) as i8 }
-/
def sintPow8 (a : Int) (n : N) : Int := i64AsIN 8 (sintPowGeneric 8 a n)

theorem int8_pow_bv (x : Int8) (n : Nat) : (Int8.pow x n).toBitVec = x.toBitVec ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (Int8.pow x n).toBitVec * x.toBitVec = x.toBitVec ^ (n + 1)
    rw [ih, BitVec.pow_succ]

/-- `Int8.pow`: `sint_pow8` on the value of an `Int8`, for any `Nat` exponent. -/
theorem sintPow8_spec (x : Int8) (n : N) :
    sintPow8 x.toInt n = (Int8.pow x n.val).toInt := by
  have hx : BitVec.ofInt 8 x.toInt = x.toBitVec := by
    show BitVec.ofInt 8 x.toBitVec.toInt = _
    exact BitVec.ofInt_toInt
  unfold sintPow8
  rw [sintPowGeneric_spec 8 (by omega), hx, i64AsIN_toInt (by omega)]
  show _ = (Int8.pow x n.val).toBitVec.toInt
  rw [int8_pow_bv]

/- source: runtime/rs/rt.rs
pub fn sint_pow16(a: i16, n: &Nat) -> i16 { sint_pow_generic(16, a as i64, n) as i16 }
-/
def sintPow16 (a : Int) (n : N) : Int := i64AsIN 16 (sintPowGeneric 16 a n)

theorem int16_pow_bv (x : Int16) (n : Nat) : (Int16.pow x n).toBitVec = x.toBitVec ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (Int16.pow x n).toBitVec * x.toBitVec = x.toBitVec ^ (n + 1)
    rw [ih, BitVec.pow_succ]

/-- `Int16.pow`: `sint_pow16` on the value of an `Int16`, for any `Nat` exponent. -/
theorem sintPow16_spec (x : Int16) (n : N) :
    sintPow16 x.toInt n = (Int16.pow x n.val).toInt := by
  have hx : BitVec.ofInt 16 x.toInt = x.toBitVec := by
    show BitVec.ofInt 16 x.toBitVec.toInt = _
    exact BitVec.ofInt_toInt
  unfold sintPow16
  rw [sintPowGeneric_spec 16 (by omega), hx, i64AsIN_toInt (by omega)]
  show _ = (Int16.pow x n.val).toBitVec.toInt
  rw [int16_pow_bv]

/- source: runtime/rs/rt.rs
pub fn sint_pow32(a: i32, n: &Nat) -> i32 { sint_pow_generic(32, a as i64, n) as i32 }
-/
def sintPow32 (a : Int) (n : N) : Int := i64AsIN 32 (sintPowGeneric 32 a n)

theorem int32_pow_bv (x : Int32) (n : Nat) : (Int32.pow x n).toBitVec = x.toBitVec ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (Int32.pow x n).toBitVec * x.toBitVec = x.toBitVec ^ (n + 1)
    rw [ih, BitVec.pow_succ]

/-- `Int32.pow`: `sint_pow32` on the value of an `Int32`, for any `Nat` exponent. -/
theorem sintPow32_spec (x : Int32) (n : N) :
    sintPow32 x.toInt n = (Int32.pow x n.val).toInt := by
  have hx : BitVec.ofInt 32 x.toInt = x.toBitVec := by
    show BitVec.ofInt 32 x.toBitVec.toInt = _
    exact BitVec.ofInt_toInt
  unfold sintPow32
  rw [sintPowGeneric_spec 32 (by omega), hx, i64AsIN_toInt (by omega)]
  show _ = (Int32.pow x n.val).toBitVec.toInt
  rw [int32_pow_bv]

/- source: runtime/rs/rt.rs
pub fn sint_pow64(a: i64, n: &Nat) -> i64 { sint_pow_generic(64, a, n) }
-/
def sintPow64 (a : Int) (n : N) : Int := sintPowGeneric 64 a n

theorem int64_pow_bv (x : Int64) (n : Nat) : (Int64.pow x n).toBitVec = x.toBitVec ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (Int64.pow x n).toBitVec * x.toBitVec = x.toBitVec ^ (n + 1)
    rw [ih, BitVec.pow_succ]

/-- `Int64.pow`: `sint_pow64` on the value of an `Int64`, for any `Nat` exponent. -/
theorem sintPow64_spec (x : Int64) (n : N) :
    sintPow64 x.toInt n = (Int64.pow x n.val).toInt := by
  have hx : BitVec.ofInt 64 x.toInt = x.toBitVec := by
    show BitVec.ofInt 64 x.toBitVec.toInt = _
    exact BitVec.ofInt_toInt
  unfold sintPow64
  rw [sintPowGeneric_spec 64 (by omega), hx]
  show _ = (Int64.pow x n.val).toBitVec.toInt
  rw [int64_pow_bv]

end Correctness.Runtime.Rust
