import Leanto.Backend.Rust.RustStd
import Leanto.Backend.Rust.RustState
/-!
# The Rust runtime reads a number's digits as Lean does, and writes them so

Taken for granted: `parse::<u64>`, `parse::<i64>` and num-bigint's `parse` and `parse_bytes` give the number that decimal digits
write, if the type has it (`ofDigitChars`), and `Display` of `u64`, `i64`, `BigUint` and `BigInt` writes `Nat.repr`'s and
`Int.repr`'s digits.
-/
namespace Correctness.Runtime.RustNumber
open HostRust Correctness.Runtime.Rust Leanto.Backend.Rust.Model Leanto.Verification

/-- The number that digits write. -/
abbrev value (ds : List Char) : Nat := Nat.ofDigitChars 10 ds 0
def DIRECT : Nat := 1000

/-- `pows` when the `while` ends: `pows[k]` is `10 ^ (1000 * 2 ^ k)`. -/
def grow (len : Nat) (pows : List Nat) : List Nat :=
  if DIRECT <<< pows.length < len then
    let last := pows.getLastD 0
    grow len (pows ++ [last * last])
  else pows
termination_by len - pows.length
decreasing_by
  rename_i h; rw [Nat.shiftLeft_eq] at h
  have : pows.length < 2 ^ pows.length := Nat.lt_two_pow_self
  simp only [List.length_append, List.length_singleton, DIRECT] at *; omega
/-- `k` when the `while` ends. -/
def half (len k : Nat) : Nat := if DIRECT <<< (k + 1) < len then half len (k + 1) else k
termination_by len - k
decreasing_by
  rename_i h; rw [Nat.shiftLeft_eq] at h
  have : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
  simp only [DIRECT] at *; omega
theorem half_ok (len k : Nat) (h : DIRECT * 2 ^ k < len) : DIRECT * 2 ^ half len k < len ∧ len ≤ DIRECT * 2 ^ (half len k + 1) := by
  fun_induction half len k with
  | case1 k h' ih => exact ih (by rwa [Nat.shiftLeft_eq] at h')
  | case2 k h' => rw [Nat.shiftLeft_eq] at h'; exact ⟨h, Nat.le_of_not_lt h'⟩

/- source: Leanto/Backend/Rust/num.rs
fn parse_decimal(d: &[u8]) -> BigUint {
    // pows[k] = 10^(DIGITS_DIRECT · 2^k), up to the first at least as long as `d`
    let mut pows = vec![BigUint::from(10u32).pow(DIGITS_DIRECT as u32)];
    while DIGITS_DIRECT << pows.len() < d.len() {
        let last = &pows[pows.len() - 1];
        let next = last * last;
        pows.push(next);
    }
    fn go(d: &[u8], pows: &[BigUint]) -> BigUint {
        if d.len() <= DIGITS_DIRECT {
            return BigUint::parse_bytes(d, 10).unwrap_or_default();
        }
        // the largest k with DIGITS_DIRECT · 2^k < len: the high part is at
        // most as long as the low one
        let mut k = 0;
        while DIGITS_DIRECT << (k + 1) < d.len() {
            k += 1;
        }
        let (hi, lo) = d.split_at(d.len() - (DIGITS_DIRECT << k));
        go(hi, pows) * &pows[k] + go(lo, pows)
    }
    go(d, &pows)
}
-/
/-- `none`: the panic of an index out of range. -/
def go (pows : List Nat) (d : List Char) : Option Nat :=
  if h : d.length ≤ DIRECT then some (value d)
  else
    let k := half d.length 0
    have h1 : DIRECT * 2 ^ k < d.length := (half_ok d.length 0 (by omega)).1
    let at_ := d.length - DIRECT <<< k
    match go pows (d.take at_), pows[k]?, go pows (d.drop at_) with
    | some hi, some p, some lo => some (hi * p + lo)
    | _, _, _ => none
termination_by d.length
decreasing_by
  all_goals
    have : 0 < 2 ^ half d.length 0 := Nat.two_pow_pos _
    simp only [k, List.length_take, List.length_drop, Nat.shiftLeft_eq, DIRECT] at *
    omega
def parseDecimal (d : List Char) : Option Nat := go (grow d.length [10 ^ DIRECT]) d

/-- Each power is what the comment says. -/
def Pows (pows : List Nat) : Prop := 0 < pows.length ∧ ∀ k, k < pows.length → pows[k]? = some (10 ^ (DIRECT * 2 ^ k))
theorem grow_ok (len : Nat) (pows : List Nat) (h : Pows pows) : Pows (grow len pows) ∧ len ≤ DIRECT * 2 ^ (grow len pows).length := by
  fun_induction grow len pows with
  | case1 pows h' last ih =>
    apply ih
    obtain ⟨h0, hp⟩ := h
    refine ⟨by simp, fun k hk => ?_⟩
    by_cases e : k < pows.length
    · rw [List.getElem?_append_left e]; exact hp k e
    · have e : k = pows.length := by simp at hk; omega
      subst e
      have hl : last = 10 ^ (DIRECT * 2 ^ (pows.length - 1)) := by
        have := hp (pows.length - 1) (by omega)
        simp only [last, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, this, Option.getD_some]
      have e2 : 2 ^ pows.length = 2 ^ (pows.length - 1) + 2 ^ (pows.length - 1) := by
        rw [← Nat.two_mul, ← Nat.pow_succ']; congr 1; omega
      rw [List.getElem?_concat_length, hl, ← Nat.pow_add, ← Nat.mul_add, e2]
  | case2 pows h' => rw [Nat.shiftLeft_eq] at h'; exact ⟨h, Nat.le_of_not_lt h'⟩
theorem go_ok {pows : List Nat} (hp : Pows pows) (d : List Char) (hd : d.length ≤ DIRECT * 2 ^ pows.length) : go pows d = some (value d) := by
  fun_induction go pows d with
  | case1 d h => rfl
  | case2 d h k h1 at_ hi p lo e1 e2 e3 ih1 ih2 =>
    have hk : k < pows.length := by
      by_cases hk : k < pows.length
      · exact hk
      · have := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_of_not_lt hk)
        have := Nat.mul_le_mul_left DIRECT this; omega
    rw [hp.2 k hk] at e2; cases e2
    have a := ih1 (by simp; omega); have b := ih2 (by simp; omega)
    rw [a] at e3; rw [b] at e1; cases e1; cases e3
    have hl : (d.drop at_).length = DIRECT * 2 ^ k := by simp only [at_, List.length_drop, Nat.shiftLeft_eq]; omega
    congr 1
    conv => rhs; rw [← List.take_append_drop at_ d]
    show _ = Nat.ofDigitChars 10 (d.take at_ ++ d.drop at_) 0
    rw [Nat.ofDigitChars_append, Nat.ofDigitChars_eq_ofDigitChars_zero (l := d.drop at_), hl, Nat.mul_comm]
  | case3 d h k h1 at_ hn ih1 ih2 =>
    have hk : k < pows.length := by
      by_cases hk : k < pows.length
      · exact hk
      · have := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_of_not_lt hk)
        have := Nat.mul_le_mul_left DIRECT this; omega
    exact (hn _ _ _ (ih1 (by simp; omega)) (hp.2 k hk) (ih2 (by simp; omega))).elim
theorem parseDecimal_ok (d : List Char) : parseDecimal d = some (value d) := by
  have h : Pows [10 ^ DIRECT] := by
    refine ⟨by simp, fun k hk => ?_⟩
    have : k = 0 := by simpa using hk
    subst this; simp
  obtain ⟨a, b⟩ := grow_ok d.length _ h
  exact go_ok a d b

/-! ## `parse` -/

-- model: `parse::<u64>`, `parse::<BigUint>` of digits
def parseU64 (d : List Char) : Option Nat := (decimal d).bind fun n => if n < 2 ^ 64 then some n else none
/- source: Leanto/Backend/Rust/num.rs
    fn from_str(s: &str) -> Result<Nat, Self::Err> {
        match s.parse::<u64>() {
            Ok(n) => Ok(Nat(N::Small(n))),
            Err(_) if s.len() > DIGITS_DIRECT && s.bytes().all(|b| b.is_ascii_digit()) => {
                Ok(Nat::of_big(parse_decimal(s.as_bytes())))
            }
            Err(_) => s.parse::<BigUint>().map(Nat::of_big),
        }
    }
-/
def natParse (d : List Char) : Option N := match parseU64 d with
  | some n => some (.small n)
  | none => if d.length > DIRECT ∧ d.all Char.isDigit then (parseDecimal d).map N.ofBig else (decimal d).map N.ofBig
theorem natParse_ok {d : List Char} {n : Nat} (h : decimal d = some n) : ∃ m, natParse d = some m ∧ m.Ok ∧ m.val = n := by
  unfold natParse parseU64
  rw [h]; simp only [Option.bind_some]
  by_cases hn : n < 2 ^ 64
  · rw [ite_eq_left hn]; exact ⟨_, rfl, hn, rfl⟩
  · rw [ite_eq_right hn]
    have e : value d = n := by unfold decimal at h; split at h <;> simp_all
    simp only [parseDecimal_ok, e]
    refine ⟨N.ofBig n, by split <;> rfl, N.ofBig_spec n⟩

-- model: `parse::<i64>`, `parse::<BigInt>` of digits, after a `-` or not
def parseI64 (d : List Char) : Option Int := (signed d).bind fun i => if I64 i then some i else none
/- source: Leanto/Backend/Rust/num.rs
    fn from_str(s: &str) -> Result<Int, Self::Err> {
        match s.parse::<i64>() {
            Ok(n) => Ok(Int(I::Small(n))),
            Err(_) => {
                let (neg, d) = match s.strip_prefix('-') {
                    Some(d) => (true, d),
                    None => (false, s),
                };
                if d.len() > DIGITS_DIRECT && d.bytes().all(|b| b.is_ascii_digit()) {
                    let m = BigInt::from(parse_decimal(d.as_bytes()));
                    Ok(Int::of_big(if neg { -m } else { m }))
                } else {
                    s.parse::<BigInt>().map(Int::of_big)
                }
            }
        }
    }
-/
def intParse (s : List Char) : Option Z := match parseI64 s with
  | some n => some (.small n)
  | none =>
    let (neg, d) := match s with | '-' :: d => (true, d) | _ => (false, s)
    if d.length > DIRECT ∧ d.all Char.isDigit then (parseDecimal d).map fun m : Nat => Z.ofBig (if neg then -(m : Int) else m)
    else (signed s).map Z.ofBig
theorem value_of {d : List Char} {n : Nat} (h : decimal d = some n) : value d = n := by unfold decimal at h; split at h <;> simp_all
theorem intParse_ok {s : List Char} {i : Int} (h : signed s = some i) : ∃ m, intParse s = some m ∧ m.Ok ∧ m.val = i := by
  unfold intParse parseI64
  rw [h]; simp only [Option.bind_some]
  by_cases hi : I64 i
  · rw [ite_eq_left hi]; exact ⟨_, rfl, hi, rfl⟩
  · rw [ite_eq_right hi]
    refine ⟨Z.ofBig i, ?_, Z.ofBig_spec i⟩
    simp only [parseDecimal_ok]
    unfold signed at h; split at h
    · obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.1 h
      simp only [value_of hn]; split <;> simp
    · rename_i ds hm
      obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.1 h
      split
      · exact (hm _ rfl).elim
      · simp only [value_of hn]; split <;> simp

/-! ## `to_string` -/

/- source: Leanto/Backend/Rust/num.rs
impl fmt::Display for Nat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.0 {
            N::Small(n) => fmt::Display::fmt(n, f),
            N::Big(b) => fmt::Display::fmt(b, f),
        }
    }
}
-/
def natToString : N → String | .small n => Nat.repr n | .big b => Nat.repr b
theorem natToString_ok (n : N) : natToString n = Nat.repr n.val := by cases n <;> rfl

end Correctness.Runtime.RustNumber
