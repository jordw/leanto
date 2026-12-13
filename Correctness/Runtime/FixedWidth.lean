/-!
# Runtime/FixedWidth: the arithmetic of fixed-width integers, shared by the runtimes

The Python and Ruby backends print each fixed-width operation as integer
arithmetic followed by a mask or a sign wrap (`Correctness/Runtime/Python.lean`
and `Ruby.lean` quote the printers). This file proves, once, the facts those
printed forms rely on, for every width `w ≥ 1`, over Lean's `BitVec` (the
representation of `IntN` and `UIntN` in Lean 4.36):

* `sintWrap w e` is the signed wrap `((e + 2^(w-1)) mod 2^w) - 2^(w-1)`: the
  unique value in `[-2^(w-1), 2^(w-1))` congruent to `e` modulo `2^w`
  (`sintWrap_range`, `sintWrap_id`, `sintWrap_eq_of_cong`).
* Each signed operation's Lean value is `sintWrap` of the integer operation on
  the operands' `toInt`s (`sint_add`, `sint_shl`, `sint_shr`, ...).
* Each unsigned operation's Lean value is the `Nat` operation reduced modulo
  `2^w` (`uint_add`, `uint_shl`, ...).

The host operations (floor division, two's-complement `&`, `<<`, `>>`, `~`)
are the runtimes' business: `Python.lean` and `Ruby.lean` define them as
trusted models and reduce their printed forms to the statements here.
-/

namespace Correctness.Runtime.FixedWidth

/-- The signed wrap of an integer to `w` bits, in closed form. -/
def sintWrap (w : Nat) (e : Int) : Int := (e + 2 ^ (w - 1)) % 2 ^ w - 2 ^ (w - 1)

/-- `(2:Int)^w` as a cast of the `Nat` power, which `Int.bmod` takes. -/
theorem pow_cast_nat (w : Nat) : (2:Int) ^ w = ((2 ^ w : Nat) : Int) := by simp

/-- `bmod` reduces modulo `2^w`. -/
theorem bmod_emod_pow (z : Int) (w : Nat) :
    z.bmod (2 ^ w) % (2:Int) ^ w = z % (2:Int) ^ w := by
  rw [pow_cast_nat w, Int.bmod_emod]

/-- `2^w = 2 · 2^(w-1)` for `w ≥ 1`. -/
theorem two_pow_eq (w : Nat) (hw : 1 ≤ w) : (2:Int) ^ w = 2 * 2 ^ (w - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, w = k + 1 := ⟨w - 1, by omega⟩
  rw [Nat.add_sub_cancel, Int.pow_succ, Int.mul_comm]

/-- Two integers that differ by a multiple of `M` have the same residue. -/
theorem emod_eq_of_dvd {a b M : Int} (h : M ∣ a - b) : a % M = b % M := by
  obtain ⟨q, hq⟩ := h
  have e : a = b + M * q := by omega
  rw [e, Int.add_mul_emod_self_left]

/-- Two integers in `[-H, H)` that agree modulo `M = 2H` are equal. -/
theorem eq_of_range_cong {H M a b : Int} (hM : M = 2 * H)
    (ha1 : -H ≤ a) (ha2 : a < H) (hb1 : -H ≤ b) (hb2 : b < H) (hab : a % M = b % M) : a = b := by
  have hdvd : M ∣ (a - b) :=
    Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hab, Int.sub_self, Int.zero_emod])
  have h0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd (by omega)
  omega

/-- The signed wrap lands in `[-2^(w-1), 2^(w-1))`. -/
theorem sintWrap_range (w : Nat) (hw : 1 ≤ w) (e : Int) :
    -(2 ^ (w - 1) : Int) ≤ sintWrap w e ∧ sintWrap w e < 2 ^ (w - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, w = k + 1 := ⟨w - 1, by omega⟩
  simp only [sintWrap, Nat.add_sub_cancel]
  have hk : (0:Int) < 2 ^ k := by exact_mod_cast Nat.two_pow_pos k
  have hpow : (2:Int) ^ (k + 1) = 2 ^ k * 2 := Int.pow_succ 2 k
  have h0 := Int.emod_nonneg (e + 2 ^ k) (show (2:Int) ^ (k + 1) ≠ 0 by omega)
  have h1 := Int.emod_lt_of_pos (e + 2 ^ k) (show (0:Int) < 2 ^ (k + 1) by omega)
  constructor <;> omega

/-- The signed wrap is congruent to its argument modulo `2^w`. -/
theorem sintWrap_cong (w : Nat) (hw : 1 ≤ w) (e : Int) :
    sintWrap w e % (2:Int) ^ w = e % (2:Int) ^ w := by
  obtain ⟨k, rfl⟩ : ∃ k, w = k + 1 := ⟨w - 1, by omega⟩
  simp only [sintWrap, Nat.add_sub_cancel]
  rw [Int.emod_def (e + 2 ^ k) ((2:Int) ^ (k + 1))]
  have f : e + 2 ^ k - (2:Int) ^ (k + 1) * ((e + 2 ^ k) / (2:Int) ^ (k + 1)) - 2 ^ k
      = e + (2:Int) ^ (k + 1) * (-((e + 2 ^ k) / (2:Int) ^ (k + 1))) := by
    rw [Int.mul_neg]; omega
  rw [f, Int.add_mul_emod_self_left]

/-- An in-range integer is its own signed wrap. -/
theorem sintWrap_id (w : Nat) (hw : 1 ≤ w) (v : Int)
    (h1 : -(2 ^ (w - 1) : Int) ≤ v) (h2 : v < 2 ^ (w - 1)) : sintWrap w v = v := by
  obtain ⟨k, rfl⟩ : ∃ k, w = k + 1 := ⟨w - 1, by omega⟩
  simp only [sintWrap, Nat.add_sub_cancel] at h1 h2 ⊢
  have hpow : (2:Int) ^ (k + 1) = 2 ^ k * 2 := Int.pow_succ 2 k
  have hk : (0:Int) < 2 ^ k := by exact_mod_cast Nat.two_pow_pos k
  rw [Int.emod_eq_of_lt (a := v + 2 ^ k) (b := 2 ^ (k + 1)) (by omega) (by omega)]
  omega

/-- A signed wrap equals a `BitVec`'s value when the two are congruent. This is the
one fact every signed operation below reduces to. -/
theorem sintWrap_eq_of_cong (w : Nat) (hw : 1 ≤ w) (z : Int) (v : BitVec w)
    (h : v.toInt % (2:Int) ^ w = z % (2:Int) ^ w) : sintWrap w z = v.toInt := by
  have hr := sintWrap_range w hw z
  have hv1 := BitVec.le_toInt v
  have hv2 := BitVec.toInt_lt (x := v)
  exact eq_of_range_cong (two_pow_eq w hw) hr.1 hr.2 hv1 hv2
    ((sintWrap_cong w hw z).trans h.symm)

/-- `BitVec.toInt` and `BitVec.toNat` agree modulo `2^w`. -/
theorem toInt_mod_eq_toNat (w : Nat) (x : BitVec w) :
    x.toInt % (2:Int) ^ w = ((x.toNat : Nat) : Int) % (2:Int) ^ w := by
  rw [BitVec.toInt_eq_toNat_bmod, bmod_emod_pow]

/-- `2^w` divides the difference of a `BitVec`'s `toNat` and `toInt`. -/
theorem toInt_dvd (w : Nat) (x : BitVec w) :
    (2:Int) ^ w ∣ ((x.toNat : Nat) : Int) - x.toInt := by
  apply Int.dvd_of_emod_eq_zero
  rw [Int.sub_emod, ← toInt_mod_eq_toNat w x, Int.sub_self, Int.zero_emod]

/-! ### Signed operations: the printed wrap of the integer operation -/

theorem sint_add (w : Nat) (hw : 1 ≤ w) (x y : BitVec w) :
    sintWrap w (x.toInt + y.toInt) = (x + y).toInt := by
  apply sintWrap_eq_of_cong w hw
  rw [BitVec.toInt_add, bmod_emod_pow]

theorem sint_sub (w : Nat) (hw : 1 ≤ w) (x y : BitVec w) :
    sintWrap w (x.toInt - y.toInt) = (x - y).toInt := by
  apply sintWrap_eq_of_cong w hw
  rw [BitVec.toInt_sub, bmod_emod_pow]

theorem sint_mul (w : Nat) (hw : 1 ≤ w) (x y : BitVec w) :
    sintWrap w (x.toInt * y.toInt) = (x * y).toInt := by
  apply sintWrap_eq_of_cong w hw
  rw [BitVec.toInt_mul, bmod_emod_pow]

theorem sint_neg (w : Nat) (hw : 1 ≤ w) (x : BitVec w) :
    sintWrap w (-x.toInt) = (-x).toInt := by
  apply sintWrap_eq_of_cong w hw
  rw [BitVec.toInt_neg, bmod_emod_pow]

theorem sint_not (w : Nat) (hw : 1 ≤ w) (x : BitVec w) :
    sintWrap w (-x.toInt - 1) = (~~~x).toInt := by
  apply sintWrap_eq_of_cong w hw
  rw [BitVec.toInt_not, bmod_emod_pow]
  apply emod_eq_of_dvd
  have hd := toInt_dvd w x
  have hn : x.toNat < 2 ^ w := x.isLt
  have hp := pow_cast_nat w
  have e : (2:Int) ^ w - 1 - ((x.toNat : Nat) : Int) - (-x.toInt - 1)
      = -(((x.toNat : Nat) : Int) - x.toInt) + (2:Int) ^ w := by
    omega
  rw [e]
  exact Int.dvd_add (Int.dvd_neg.mpr hd) (Int.dvd_refl _)

/-- Python's `abs` (`if a < 0 then -a else a`) is the `Nat` absolute value. -/
theorem ite_abs_eq_natAbs (a : Int) : (if a < 0 then -a else a) = ((a.natAbs : Nat) : Int) := by
  by_cases h : a < 0
  · simp only [h, ↓reduceIte]
    exact (Int.ofNat_natAbs_of_nonpos (Int.le_of_lt h)).symm ▸ rfl
  · simp only [h, ↓reduceIte]
    exact (Int.ofNat_natAbs_of_nonneg (by omega)).symm

theorem sint_abs (w : Nat) (hw : 1 ≤ w) (x : BitVec w) :
    sintWrap w (if x.toInt < 0 then -x.toInt else x.toInt) = x.abs.toInt := by
  apply sintWrap_eq_of_cong w hw
  rw [ite_abs_eq_natAbs, BitVec.toInt_abs_eq_natAbs]
  split
  · rename_i hx
    have hH : (0:Int) < 2 ^ (w - 1) := by exact_mod_cast Nat.two_pow_pos (w - 1)
    have hM := two_pow_eq w hw
    have hxi : x.toInt = -2 ^ (w - 1) := by rw [hx, BitVec.toInt_intMin_of_pos (by omega)]
    rw [hxi, Int.ofNat_natAbs_of_nonpos (show -(2:Int) ^ (w - 1) ≤ 0 by omega),
      BitVec.toInt_intMin_of_pos (by omega)]
    apply emod_eq_of_dvd
    exact ⟨-1, by omega⟩
  · rfl

/-- A left shift by `s` (with `s.toNat = amt`): the signed wrap of `x * 2^amt`. -/
theorem sint_shl (w : Nat) (hw : 1 ≤ w) (x s : BitVec w) (amt : Nat) (hs : s.toNat = amt) :
    sintWrap w (x.toInt * 2 ^ amt) = (x <<< s).toInt := by
  apply sintWrap_eq_of_cong w hw
  rw [BitVec.shiftLeft_eq', hs, BitVec.toInt_shiftLeft, bmod_emod_pow]
  apply emod_eq_of_dvd
  have hd := toInt_dvd w x
  have e : ((x.toNat <<< amt : Nat) : Int) - x.toInt * 2 ^ amt
      = (((x.toNat : Nat) : Int) - x.toInt) * 2 ^ amt := by
    rw [Nat.shiftLeft_eq, Int.sub_mul]; push_cast; rfl
  rw [e]
  obtain ⟨q, hq⟩ := hd
  exact ⟨q * 2 ^ amt, by rw [hq, Int.mul_assoc]⟩

/-- A right shift by `s` (with `s.toNat = amt`): the signed wrap of the floor
division by `2^amt`, which is what Python's `>>` computes. -/
theorem sint_shr (w : Nat) (hw : 1 ≤ w) (x s : BitVec w) (amt : Nat) (hs : s.toNat = amt) :
    sintWrap w (Int.fdiv x.toInt (2 ^ amt)) = (x.sshiftRight' s).toInt := by
  apply sintWrap_eq_of_cong w hw
  have hp : (0:Int) < 2 ^ amt := by exact_mod_cast Nat.two_pow_pos amt
  have e : (x.sshiftRight' s).toInt = Int.fdiv x.toInt (2 ^ amt) := by
    rw [BitVec.toInt_sshiftRight', hs, Int.shiftRight_eq_div_pow,
      Int.fdiv_eq_ediv_of_nonneg _ (Int.le_of_lt hp)]
    simp
  rw [e]

/-! ### Unsigned operations: the `Nat` operation reduced modulo `2^w` -/

/-- Unsigned addition: the `Int` sum of the operands, reduced modulo `2^w`. -/
theorem uint_add (w : Nat) (x y : BitVec w) :
    (((x + y).toNat : Nat) : Int) = (((x.toNat : Nat) : Int) + ((y.toNat : Nat) : Int)) % (2:Int) ^ w := by
  rw [BitVec.toNat_add, pow_cast_nat w, ← Int.natCast_add, ← Int.natCast_emod]

/-! ### Conversions and the shift amount -/

/-- `ofInt` then `toNat` is the integer reduced modulo `2^w`. -/
theorem ofInt_toNat (w : Nat) (a : Int) :
    (((BitVec.ofInt w a).toNat : Nat) : Int) = a % (2:Int) ^ w := by
  have h0 := toInt_mod_eq_toNat w (BitVec.ofInt w a)
  rw [BitVec.toInt_ofInt, bmod_emod_pow] at h0
  have hlt : (((BitVec.ofInt w a).toNat : Nat) : Int) < (2:Int) ^ w := by
    rw [pow_cast_nat w]; exact_mod_cast (BitVec.ofInt w a).isLt
  rw [h0, Int.emod_eq_of_lt (Int.natCast_nonneg _) hlt]

/-- The signed wrap of `a` is the value of `BitVec.ofInt`. -/
theorem sintWrap_eq_ofInt (w : Nat) (hw : 1 ≤ w) (a : Int) :
    sintWrap w a = (BitVec.ofInt w a).toInt := by
  apply sintWrap_eq_of_cong w hw
  rw [BitVec.toInt_ofInt, bmod_emod_pow]

/-- An in-range value reduced modulo `2^w` is its own `toNat`, read as an integer. -/
theorem toNat_eq_toInt_mod (w : Nat) (x : BitVec w) :
    ((x.toNat : Nat) : Int) = x.toInt % (2:Int) ^ w := by
  rw [toInt_mod_eq_toNat w x, Int.emod_eq_of_lt (Int.natCast_nonneg _)]
  rw [pow_cast_nat w]; exact_mod_cast x.isLt

/-- The shift amount: `BitVec.ofInt w b` smod `k` (for `k ∣ 2^w`, `k` in range) is `b % k`. This is
the amount Lean's `IntN.shiftLeft` moves by, and the Python printer's `b % w`. -/
theorem smod_amount (w k : Nat) (hk : k ∣ 2 ^ w) (hkr : (BitVec.ofNat w k).toInt = k)
    (b : Int) : ((BitVec.ofInt w b).smod (BitVec.ofNat w k)).toInt = b % (k : Int) := by
  rw [BitVec.toInt_smod, hkr, BitVec.toInt_ofInt, Int.fmod_eq_emod_of_nonneg _ (Int.natCast_nonneg _)]
  have hkM : (k : Int) ∣ (2:Int) ^ w := by
    rw [pow_cast_nat w]; exact Int.natCast_dvd_natCast.mpr hk
  rw [← Int.emod_emod_of_dvd (Int.bmod b (2 ^ w)) hkM, bmod_emod_pow, Int.emod_emod_of_dvd _ hkM]

/-! ### Unsigned operations on `BitVec` -/

theorem uint_sub (w : Nat) (x y : BitVec w) :
    (((x - y).toNat : Nat) : Int) = (((x.toNat : Nat) : Int) - ((y.toNat : Nat) : Int)) % (2:Int) ^ w := by
  have hy : y.toNat ≤ 2 ^ w := Nat.le_of_lt y.isLt
  rw [BitVec.toNat_sub, Int.natCast_emod, pow_cast_nat w]
  apply emod_eq_of_dvd
  have e : ((2 ^ w - y.toNat + x.toNat : Nat) : Int) - (((x.toNat : Nat) : Int) - ((y.toNat : Nat) : Int))
      = ((2 ^ w : Nat) : Int) := by
    omega
  rw [e]
  exact Int.dvd_refl _

theorem uint_mul (w : Nat) (x y : BitVec w) :
    (((x * y).toNat : Nat) : Int) = (((x.toNat : Nat) : Int) * ((y.toNat : Nat) : Int)) % (2:Int) ^ w := by
  rw [BitVec.toNat_mul, pow_cast_nat w, ← Int.natCast_mul, ← Int.natCast_emod]

theorem uint_shl (w : Nat) (x s : BitVec w) (k : Nat) (hs : s.toNat = k) :
    (((x <<< s).toNat : Nat) : Int) = (((x.toNat : Nat) : Int) * 2 ^ k) % (2:Int) ^ w := by
  rw [BitVec.shiftLeft_eq', hs, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, pow_cast_nat w,
    Int.natCast_emod]
  push_cast
  rfl

theorem uint_shr (w : Nat) (x s : BitVec w) (k : Nat) (hs : s.toNat = k) :
    (((x >>> s).toNat : Nat) : Int) = Int.fdiv ((x.toNat : Nat) : Int) (2 ^ k) := by
  rw [BitVec.ushiftRight_eq', hs, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hp : (0:Int) ≤ 2 ^ k := by exact_mod_cast Nat.zero_le (2 ^ k)
  rw [Int.fdiv_eq_ediv_of_nonneg _ hp]
  push_cast
  rfl

theorem uint_not (w : Nat) (x : BitVec w) :
    (((~~~x).toNat : Nat) : Int) = (-((x.toNat : Nat) : Int) - 1) % (2:Int) ^ w := by
  rw [BitVec.toNat_not]
  have hn : x.toNat < 2 ^ w := x.isLt
  have hp := pow_cast_nat w
  have hM : (0:Int) < (2:Int) ^ w := by rw [hp]; exact_mod_cast Nat.two_pow_pos w
  have hlt : (x.toNat : Int) < (2:Int) ^ w := by rw [hp]; exact_mod_cast hn
  have e : (-((x.toNat : Nat) : Int) - 1) = (((2 ^ w - 1 - x.toNat : Nat)) : Int) + (2:Int) ^ w * (-1) := by
    omega
  have hlt' : (((2 ^ w - 1 - x.toNat : Nat)) : Int) < (2:Int) ^ w := by
    rw [hp]; exact_mod_cast (show 2 ^ w - 1 - x.toNat < 2 ^ w by omega)
  rw [e, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg _) hlt']

/-- A signed bitwise operation, on in-range operands, wraps to its `BitVec` value. -/
theorem sint_bitop (w : Nat) (hw : 1 ≤ w) (f : BitVec w → BitVec w → BitVec w) (x y : BitVec w) :
    sintWrap w ((f (BitVec.ofInt w x.toInt) (BitVec.ofInt w y.toInt)).toInt) = (f x y).toInt := by
  rw [BitVec.ofInt_toInt, BitVec.ofInt_toInt]
  exact sintWrap_id w hw _ (BitVec.le_toInt _) (BitVec.toInt_lt)

/-- A shift amount `y.smod k` (with `0 < k < 2^(w-1)`) is nonnegative, so its `toNat` is its
`toInt`. -/
theorem smod_toNat_eq_toInt (w k : Nat) (hw : 1 ≤ w) (hkw : (BitVec.ofNat w k).toInt = k)
    (hk0 : 0 < k) (hkr : (k : Int) < 2 ^ (w - 1)) (y : BitVec w) :
    (y.smod (BitVec.ofNat w k)).toInt.toNat = (y.smod (BitVec.ofNat w k)).toNat := by
  have hnn : 0 ≤ (y.smod (BitVec.ofNat w k)).toInt := by
    rw [BitVec.toInt_smod, hkw, Int.fmod_eq_emod_of_nonneg _ (Int.natCast_nonneg _)]
    exact Int.emod_nonneg _ (by omega)
  have hlt1 : (y.smod (BitVec.ofNat w k)).toInt < k := by
    rw [BitVec.toInt_smod, hkw, Int.fmod_eq_emod_of_nonneg _ (Int.natCast_nonneg _)]
    exact Int.emod_lt_of_pos _ (by omega)
  have hpos : (0:Int) < 2 ^ (w - 1) := by
    have : (0:Int) < 2 ^ (w - 1) := by
      have h := Nat.two_pow_pos (w - 1)
      exact_mod_cast h
    exact this
  have hw2 := two_pow_eq w hw
  have hlt : (y.smod (BitVec.ofNat w k)).toInt < 2 ^ w := by omega
  have h2 := toNat_eq_toInt_mod w (y.smod (BitVec.ofNat w k))
  rw [Int.emod_eq_of_lt hnn hlt] at h2
  rw [← h2]
  simp


end Correctness.Runtime.FixedWidth
