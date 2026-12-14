import Correctness.Runtime.Rust
import Leanto.Bounded

/-!
# Rust runtime: `Nat53`/`Int53`, `char`, `List` and `Map`/`TreeMap` equal Lean's

Model-based proofs about `runtime/rs/rt.rs` (continued from `Rust.lean`): the
`Nat53`/`Int53` islands (Kani checks the add, sub, mul, neg and conversions;
the division and remainder it left open are proved here), `char_of_nat`, and
the `List` and ordered-map operations the generated Rust calls.

Each function is quoted verbatim in a source block (checked by
tests/correctness/run.sh) and transcribed over the host clauses below.

## Trusted: host clauses (the `-- model:` definitions of this file)

* H-i128: `i128`/`u128` `+ - *` on values that came from an `i64`/`u64` are
  exact (no operation here overflows: the products are below 2^127).
* H-ord: `Ord::min`, `max`, `clamp`; `u64::saturating_sub`, `checked_div`,
  `checked_rem`; `i128::div_euclid`, `rem_euclid` for a nonzero divisor.
* H-vec: `VecDeque`/`Vec` operations behave as the corresponding `List`
  operations (the standard library's documented behaviour); a closure that is
  a Rust `FnMut` is a pure function (generated closures are pure; the
  statefulness of `FnMut` is not modelled).
* H-btree: `BTreeMap<K, V>` is a finite map ordered by `K: Ord`, kept as a
  strictly increasing association list; `get`, `insert`, `remove`, `range`
  and iteration are the standard library's documented behaviour.
-/

namespace Correctness.Runtime.RustStd
open HostRust Correctness.Runtime.Rust

/-! ## Nat53 and Int53 -/

/-- The bound of `Nat53` and `Int53`. -/
def MAX53 : Nat := 9007199254740991

-- model: Rust `Ord::min`/`Ord::max` on integers, and `Ord::clamp(lo, hi)` (`lo` if below, `hi` if above, else the value).
def hostMin (a b : Nat) : Nat := if a ≤ b then a else b
def hostClamp (x lo hi : Int) : Int := if x < lo then lo else if x > hi then hi else x
-- model: Rust `u64::saturating_sub`: `a - b`, or 0 if it would be negative.
def u64SaturatingSub (a b : Nat) : Nat := a - b
-- model: Rust `u64::checked_div` / `checked_rem`: `None` when the divisor is 0, else the quotient / remainder.
def u64CheckedDiv (a b : Nat) : Option Nat := if b = 0 then none else some (a / b)
def u64CheckedRem (a b : Nat) : Option Nat := if b = 0 then none else some (a % b)
-- model: Rust `i128::div_euclid` / `rem_euclid` (divisor ≠ 0): Euclidean division, `a = b*q + r`, `0 ≤ r < |b|`.
def i128DivEuclid (a b : Int) : Int := a / b
def i128RemEuclid (a b : Int) : Int := a % b

/- source: runtime/rs/rt.rs
fn sat53(x: i128) -> i64 {
    x.clamp(-(MAX53 as i128), MAX53 as i128) as i64
}
-/
def sat53 (x : Int) : Int := hostClamp x (-(MAX53 : Int)) MAX53

/- source: runtime/rs/rt.rs
fn satn53(x: u128) -> u64 {
    x.min(MAX53 as u128) as u64
}
-/
def satn53 (x : Nat) : Nat := hostMin x MAX53

/- source: runtime/rs/rt.rs
pub fn n53_of_nat(n: &Nat) -> u64 {
    n.to_u64().map_or(MAX53, |v| v.min(MAX53))
}
-/
def n53OfNat (n : N) : Nat := (n.toU64.map (fun v => hostMin v MAX53)).getD MAX53

/- source: runtime/rs/rt.rs
pub fn i53_of_int(n: &Int) -> i64 {
    match n.to_i64() {
        Some(v) => sat53(v as i128),
        None if *n > 0i64 => MAX53_I,
        None => -MAX53_I,
    }
}
-/
def i53OfInt (n : Z) : Int :=
  match n.toI64 with
  | some v => sat53 v
  | none => if 0 < n.toBig then MAX53 else -(MAX53 : Int)

/- source: runtime/rs/rt.rs
pub fn add_n53(a: u64, b: u64) -> u64 {
    satn53(a as u128 + b as u128)
}
-/
def addN53 (a b : Nat) : Nat := satn53 (a + b)

/- source: runtime/rs/rt.rs
pub fn sub_n53(a: u64, b: u64) -> u64 {
    a.saturating_sub(b).min(MAX53)
}
-/
def subN53 (a b : Nat) : Nat := hostMin (u64SaturatingSub a b) MAX53

/- source: runtime/rs/rt.rs
pub fn mul_n53(a: u64, b: u64) -> u64 {
    satn53(a as u128 * b as u128)
}
-/
def mulN53 (a b : Nat) : Nat := satn53 (a * b)

/- source: runtime/rs/rt.rs
pub fn div_n53(a: u64, b: u64) -> u64 {
    a.checked_div(b).unwrap_or(0).min(MAX53)
}
-/
def divN53 (a b : Nat) : Nat := hostMin ((u64CheckedDiv a b).getD 0) MAX53

/- source: runtime/rs/rt.rs
pub fn mod_n53(a: u64, b: u64) -> u64 {
    a.checked_rem(b).unwrap_or(a).min(MAX53)
}
-/
def modN53 (a b : Nat) : Nat := hostMin ((u64CheckedRem a b).getD a) MAX53

/- source: runtime/rs/rt.rs
pub fn add_i53(a: i64, b: i64) -> i64 {
    sat53(a as i128 + b as i128)
}
-/
def addI53 (a b : Int) : Int := sat53 (a + b)

/- source: runtime/rs/rt.rs
pub fn sub_i53(a: i64, b: i64) -> i64 {
    sat53(a as i128 - b as i128)
}
-/
def subI53 (a b : Int) : Int := sat53 (a - b)

/- source: runtime/rs/rt.rs
pub fn mul_i53(a: i64, b: i64) -> i64 {
    sat53(a as i128 * b as i128)
}
-/
def mulI53 (a b : Int) : Int := sat53 (a * b)

/- source: runtime/rs/rt.rs
pub fn neg_i53(a: i64) -> i64 {
    sat53(-(a as i128))
}
-/
def negI53 (a : Int) : Int := sat53 (-a)

/- source: runtime/rs/rt.rs
pub fn div_i53(a: i64, b: i64) -> i64 {
    if b == 0 { 0 } else { sat53((a as i128).div_euclid(b as i128)) }
}
-/
def divI53 (a b : Int) : Int := if b = 0 then 0 else sat53 (i128DivEuclid a b)

/- source: runtime/rs/rt.rs
pub fn mod_i53(a: i64, b: i64) -> i64 {
    if b == 0 { sat53(a as i128) } else { sat53((a as i128).rem_euclid(b as i128)) }
}
-/
def modI53 (a b : Int) : Int := if b = 0 then sat53 a else sat53 (i128RemEuclid a b)

/- source: runtime/rs/rt.rs
pub fn n53_to_i53(a: u64) -> i64 {
    a.min(MAX53) as i64
}
-/
def n53ToI53 (a : Nat) : Int := (hostMin a MAX53 : Nat)

/- source: runtime/rs/rt.rs
pub fn i53_to_n53(a: i64) -> u64 {
    (a.max(0) as u64).min(MAX53)
}
-/
def i53ToN53 (a : Int) : Nat := hostMin (max a 0).toNat MAX53

theorem sat53_eq (x : Int) : sat53 x = Leanto.Int53.clamp x := by
  unfold sat53 hostClamp Leanto.Int53.clamp MAX53 Leanto.max53
  simp only [Int.min_def, Int.max_def]
  repeat' split
  all_goals omega

theorem satn53_eq (x : Nat) : satn53 x = Nat.min x Leanto.max53 := by
  unfold satn53 hostMin MAX53 Leanto.max53
  simp only [Nat.min_def]

theorem n53OfNat_correct {n : N} (hn : n.Ok) :
    n53OfNat n = (Leanto.Nat53.ofNat n.val).val := by
  rw [Leanto.Nat53.val_ofNat]
  have h := N.toU64_spec hn
  unfold n53OfNat
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1]; simp only [Option.map_some, Option.getD_some]
    unfold hostMin MAX53 Leanto.max53; simp only [Nat.min_def]
  · rw [h1]; simp only [Option.map_none, Option.getD_none]
    unfold MAX53 Leanto.max53; simp only [Nat.min_def]
    have : 2 ^ 64 ≤ n.val := h2
    split <;> omega

theorem i53OfInt_correct {n : Z} (hn : n.Ok) :
    i53OfInt n = (Leanto.Int53.ofInt n.val).val := by
  rw [Leanto.Int53.val_ofInt, ← sat53_eq]
  unfold i53OfInt
  cases n with
  | small v => rfl
  | big b =>
    have hb : ¬ I64 b := hn
    simp only [I64] at hb
    simp only [Z.toI64, Z.toBig, Z.val]
    unfold sat53 hostClamp MAX53
    repeat' split
    all_goals omega

theorem addN53_correct (a b : Leanto.Nat53) : addN53 a.val b.val = (a + b).val := by
  unfold addN53; rw [satn53_eq, Leanto.Nat53.val_add]

theorem subN53_correct (a b : Leanto.Nat53) : subN53 a.val b.val = (a - b).val := by
  have := a.le
  unfold subN53 hostMin u64SaturatingSub MAX53
  rw [Leanto.Nat53.val_sub]
  unfold Leanto.max53 at this
  split <;> omega

theorem mulN53_correct (a b : Leanto.Nat53) : mulN53 a.val b.val = (a * b).val := by
  unfold mulN53; rw [satn53_eq, Leanto.Nat53.val_mul]

theorem divN53_correct (a b : Leanto.Nat53) : divN53 a.val b.val = (a / b).val := by
  have := a.le
  rw [Leanto.Nat53.val_div]
  unfold divN53 hostMin u64CheckedDiv MAX53
  unfold Leanto.max53 at this
  by_cases hb : b.val = 0
  · simp [hb]
  · have : a.val / b.val ≤ a.val := Nat.div_le_self _ _
    simp [hb]; first | omega | (split <;> omega)

theorem modN53_correct (a b : Leanto.Nat53) : modN53 a.val b.val = (a % b).val := by
  have := a.le
  rw [Leanto.Nat53.val_mod]
  unfold modN53 hostMin u64CheckedRem MAX53
  unfold Leanto.max53 at this
  by_cases hb : b.val = 0
  · simp [hb]; first | omega | (split <;> omega)
  · have : a.val % b.val ≤ a.val := Nat.mod_le _ _
    simp [hb]; first | omega | (split <;> omega)

theorem addI53_correct (a b : Leanto.Int53) : addI53 a.val b.val = (a + b).val := by
  unfold addI53; rw [sat53_eq, Leanto.Int53.val_add]
theorem subI53_correct (a b : Leanto.Int53) : subI53 a.val b.val = (a - b).val := by
  unfold subI53; rw [sat53_eq, Leanto.Int53.val_sub]
theorem mulI53_correct (a b : Leanto.Int53) : mulI53 a.val b.val = (a * b).val := by
  unfold mulI53; rw [sat53_eq, Leanto.Int53.val_mul]

theorem negI53_correct (a : Leanto.Int53) : negI53 a.val = (-a).val := by
  have := a.le
  unfold negI53; rw [sat53_eq, Leanto.Int53.val_neg]
  exact (Leanto.Int53.clamp_of_le (by simpa using this))

theorem divI53_correct (a b : Leanto.Int53) : divI53 a.val b.val = (a / b).val := by
  rw [Leanto.Int53.val_div]
  unfold divI53 i128DivEuclid
  by_cases hb : b.val = 0
  · rw [if_pos hb, hb, Int.ediv_zero]
    unfold Leanto.Int53.clamp; unfold Leanto.max53; omega
  · rw [if_neg hb, sat53_eq]

theorem modI53_correct (a b : Leanto.Int53) : modI53 a.val b.val = (a % b).val := by
  rw [Leanto.Int53.val_mod]
  unfold modI53 i128RemEuclid
  by_cases hb : b.val = 0
  · rw [if_pos hb, sat53_eq, hb, Int.emod_zero]
  · rw [if_neg hb, sat53_eq]

theorem n53ToI53_correct (a : Leanto.Nat53) : n53ToI53 a.val = (Leanto.Nat53.toInt53 a).val := by
  have := a.le
  unfold n53ToI53 hostMin MAX53; unfold Leanto.max53 at this
  show _ = (a.val : Int)
  split <;> omega

theorem i53ToN53_correct (a : Leanto.Int53) : i53ToN53 a.val = (Leanto.Int53.toNat53 a).val := by
  have := a.le
  unfold i53ToN53 hostMin MAX53; unfold Leanto.max53 at this
  show _ = a.val.toNat
  split <;> omega

end Correctness.Runtime.RustStd
