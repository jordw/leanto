import Correctness.Runtime.TSStringFindStr

/-!
# `runtime/ts/runtime.ts`: the argument checks accept exactly Lean's values

`ckStr` (and `ckChar`) accept a string only if it is well-formed UTF-16, which is the model
the string proofs rest on ("a JS string is `enc xs` for a Lean `String`"). `wf_iff` proves that
the loop `wellFormed` runs for short strings accepts exactly the units that are `enc xs` for
some character list `xs`. (The long-string branch is the host's `isWellFormed`; trusted.)
-/

namespace Correctness.Runtime.TSString

/- source: runtime/ts/runtime.ts
function wellFormed(s: string): boolean {
  if (s.length > 64) {
    const w = s as string & { isWellFormed?: () => boolean };
    return w.isWellFormed !== undefined ? w.isWellFormed() : !/[\uD800-\uDFFF]/u.test(s);
  }
  for (let i = 0; i < s.length; i++) {
    const c = s.charCodeAt(i);
    if (c < 0xd800 || c > 0xdfff) continue;
    if (c > 0xdbff) return false;
    const d = s.charCodeAt(i + 1);
    if (!(d >= 0xdc00 && d <= 0xdfff)) return false;
    i++;
  }
  return true;
}
-/
/-- The loop over the units (`charCodeAt` past the end is `NaN`, so the comparisons fail). -/
def wf : Units → Bool
  | [] => true
  | c :: rest =>
    if c < 0xd800 ∨ 0xdfff < c then wf rest
    else if 0xdbff < c then false
    else match rest with
      | d :: rest' => if 0xdc00 ≤ d ∧ d ≤ 0xdfff then wf rest' else false
      | [] => false

theorem wf_enc (xs : List Char) : wf (enc xs) = true := by
  induction xs with
  | nil => simp [enc, wf]
  | cons c cs ih =>
    rw [enc_cons]
    have hv := char_valid c
    have hlt := c.valid
    generalize c.val.toNat = n at hv hlt ⊢
    unfold encCP
    split
    · rename_i h
      have : n < 0xd800 ∨ 0xdfff < n := by omega
      simp only [List.cons_append, List.nil_append]
      unfold wf; simp [this, ih]
    · rename_i h
      simp only [List.cons_append, List.nil_append]
      have h1 : ¬ (0xD800 + (n - 0x10000) / 0x400 < 0xd800 ∨ 0xdfff < 0xD800 + (n - 0x10000) / 0x400) := by
        omega
      have h2 : ¬ (0xdbff < 0xD800 + (n - 0x10000) / 0x400) := by omega
      have h3 : 0xdc00 ≤ 0xDC00 + (n - 0x10000) % 0x400 ∧ 0xDC00 + (n - 0x10000) % 0x400 ≤ 0xdfff := by
        omega
      unfold wf; simp [h1, h2, h3, ih]

theorem enc_of_wf : ∀ (n : Nat) (A : Units), A.length = n → (∀ u ∈ A, u < 0x10000) → wf A = true →
    ∃ xs, A = enc xs := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro A hn hb hw
    cases A with
    | nil => exact ⟨[], rfl⟩
    | cons c rest =>
      unfold wf at hw
      by_cases h1 : c < 0xd800 ∨ 0xdfff < c
      · simp only [h1, ↓reduceIte] at hw
        obtain ⟨xs, hxs⟩ := ih rest.length (by simp at hn; omega) rest rfl
          (fun u hu => hb u (List.mem_cons_of_mem _ hu)) hw
        have hcu := hb c List.mem_cons_self
        refine ⟨Char.ofNat c :: xs, ?_⟩
        have hv : c.isValidChar := by unfold Nat.isValidChar; omega
        rw [enc_cons, ofNat_val_valid c hv, ← hxs]
        unfold encCP; simp [hcu]
      · simp only [h1, ↓reduceIte] at hw
        by_cases h2 : 0xdbff < c
        · simp [h2] at hw
        · simp only [h2, ↓reduceIte] at hw
          cases rest with
          | nil => simp at hw
          | cons d rest' =>
            by_cases h3 : 0xdc00 ≤ d ∧ d ≤ 0xdfff
            · simp only [h3, and_self, ↓reduceIte] at hw
              obtain ⟨xs, hxs⟩ := ih rest'.length (by simp at hn; omega) rest' rfl
                (fun u hu => hb u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu))) hw
              have cp : (0x10000 + (c - 0xd800) * 0x400 + (d - 0xdc00)).isValidChar := by
                unfold Nat.isValidChar; omega
              refine ⟨Char.ofNat (0x10000 + (c - 0xd800) * 0x400 + (d - 0xdc00)) :: xs, ?_⟩
              rw [enc_cons, ofNat_val_valid _ cp, ← hxs]
              unfold encCP
              have h4 : ¬ (0x10000 + (c - 0xd800) * 0x400 + (d - 0xdc00) < 0x10000) := by omega
              simp only [h4, ↓reduceIte, List.cons_append, List.nil_append]
              have e1 : (0x10000 + (c - 0xd800) * 0x400 + (d - 0xdc00) - 0x10000) / 0x400 = c - 0xd800 := by omega
              have e2 : (0x10000 + (c - 0xd800) * 0x400 + (d - 0xdc00) - 0x10000) % 0x400 = d - 0xdc00 := by omega
              rw [e1, e2]
              have e3 : 0xD800 + (c - 0xd800) = c := by omega
              have e4 : 0xDC00 + (d - 0xdc00) = d := by omega
              rw [e3, e4]
            · simp [h3] at hw

/-- The loop `wellFormed` runs accepts exactly the units of Lean strings. -/
theorem wf_iff (A : Units) (hb : ∀ u ∈ A, u < 0x10000) : wf A = true ↔ ∃ xs, A = enc xs :=
  ⟨enc_of_wf _ A rfl hb, fun ⟨xs, h⟩ => h ▸ wf_enc xs⟩

/-! ## The numeric checks -/

/-- -- model: the host values the checks tell apart: a `bigint`, a `number` (with its integer value
when `Number.isSafeInteger` holds, else none), anything else. -/
inductive JV
  | big (v : Int)
  | num (safe : Option Int)
  | other

/-- -- model: `BigInt.asUintN(bits, v)` (ECMA-262 21.2.2.1): `v` modulo `2^bits`. -/
def asUintN (bits : Nat) (v : Int) : Int := v % (2 ^ bits : Nat)

/-- -- model: `BigInt.asIntN(bits, v)` (ECMA-262 21.2.2.2): the residue, minus `2^bits` if it is
at least `2^(bits-1)`. -/
def asIntN (bits : Nat) (v : Int) : Int :=
  if asUintN bits v ≥ (2 ^ (bits - 1) : Nat) then asUintN bits v - (2 ^ bits : Nat) else asUintN bits v

/- source: runtime/ts/runtime.ts
export function ckUint(bits: number, v: unknown, p: string, f = ""): void {
  if (typeof v !== "bigint") argError(p + f, `a UInt${bits} (a bigint)`, v);
  if (BigInt.asUintN(bits, v) !== v) throw new RangeError(`leanto: ${p + f}: ${v} is out of range for UInt${bits}`);
}
-/
/-- `ckUint` accepts (does not throw) exactly `0 ≤ v < 2^bits`, the values of `UIntN`. -/
def ckUintOk (bits : Nat) : JV → Bool
  | .big v => decide (asUintN bits v = v)
  | _ => false

theorem ckUint_iff (bits : Nat) (v : JV) :
    ckUintOk bits v = true ↔ ∃ n : Int, v = .big n ∧ 0 ≤ n ∧ n < (2 ^ bits : Nat) := by
  cases v with
  | big n =>
    have key : ckUintOk bits (.big n) = true ↔ n % ((2 ^ bits : Nat) : Int) = n := by
      simp [ckUintOk, asUintN]
      exact decide_eq_true_iff
    rw [key]
    have hp : (0 : Int) < (2 ^ bits : Nat) := by exact_mod_cast Nat.two_pow_pos bits
    constructor
    · intro h
      have h1 := Int.emod_nonneg n (Int.ne_of_gt hp)
      have h2 := Int.emod_lt_of_pos n hp
      rw [h] at h1 h2; exact ⟨n, rfl, h1, h2⟩
    · rintro ⟨m, hm, h1, h2⟩
      cases hm
      exact Int.emod_eq_of_lt h1 h2
  | num _ => simp [ckUintOk]
  | other => simp [ckUintOk]

/- source: runtime/ts/runtime.ts
export function ckSint(bits: number, v: unknown, p: string, f = ""): void {
  if (typeof v !== "bigint") argError(p + f, `an Int${bits} (a bigint)`, v);
  if (BigInt.asIntN(bits, v) !== v) throw new RangeError(`leanto: ${p + f}: ${v} is out of range for Int${bits}`);
}
-/
/-- `ckSint` accepts exactly `-2^(bits-1) ≤ v < 2^(bits-1)`, the values of `IntN`. -/
def ckSintOk (bits : Nat) : JV → Bool
  | .big v => decide (asIntN bits v = v)
  | _ => false

theorem ckSint_iff (bits : Nat) (hb : 0 < bits) (v : JV) :
    ckSintOk bits v = true ↔ ∃ n : Int, v = .big n ∧ -(2 ^ (bits - 1) : Nat) ≤ n ∧ n < (2 ^ (bits - 1) : Nat) := by
  cases v with
  | big n =>
    obtain ⟨k, rfl⟩ : ∃ k, bits = k + 1 := ⟨bits - 1, by omega⟩
    obtain ⟨H, hH⟩ : ∃ H : Nat, H = 2 ^ k := ⟨_, rfl⟩
    have hpos : 0 < H := by rw [hH]; exact Nat.two_pow_pos k
    have e1 : (2 ^ (k + 1) : Nat) = 2 * H := by rw [hH, Nat.pow_succ]; omega
    have key : ckSintOk (k + 1) (.big n) = true ↔
        (if n % ((2 * H : Nat) : Int) ≥ (H : Int) then
          n % ((2 * H : Nat) : Int) - ((2 * H : Nat) : Int) else n % ((2 * H : Nat) : Int)) = n := by
      simp only [ckSintOk, asIntN, asUintN, e1, Nat.add_sub_cancel, ← hH]
      exact decide_eq_true_iff
    rw [key]
    simp only [Nat.add_sub_cancel, ← hH]
    push_cast
    have hM : (0 : Int) < 2 * (H : Int) := by omega
    have h1 := Int.emod_nonneg n (Int.ne_of_gt hM)
    have h2 := Int.emod_lt_of_pos n hM
    constructor
    · intro h
      generalize n % (2 * (H : Int)) = r at *
      refine ⟨n, rfl, ?_, ?_⟩ <;> split at h <;> omega
    · rintro ⟨m, hm, h3, h4⟩
      cases hm
      by_cases hn : 0 ≤ n
      · rw [Int.emod_eq_of_lt hn (by omega)]
        simp only [show ¬ (n ≥ (H : Int)) by omega, ↓reduceIte]
      · have : n % (2 * (H : Int)) = n + 2 * H := by
          have a := Int.add_mul_emod_self_left n (2 * (H : Int)) 1
          rw [Int.mul_one] at a
          rw [← a]
          exact Int.emod_eq_of_lt (by omega) (by omega)
        rw [this]
        simp only [show (n + 2 * (H : Int) ≥ (H : Int)) by omega, ↓reduceIte]
        omega
  | num _ => simp [ckSintOk]
  | other => simp [ckSintOk]

/- source: runtime/ts/runtime.ts
export function ckNat(v: unknown, p: string, f = ""): void {
  if (typeof v === "number") {
    throw new TypeError(`leanto: ${p + f}: expected a Nat (a bigint), got ${showArg(v)}: convert it with rt.nat(${v}), or declare it Leanto.Nat53 in Lean to pass a number (docs/guide.md, "Numbers")`);
  }
  if (typeof v !== "bigint") argError(p + f, "a Nat (a bigint)", v);
  if (v < 0n) throw new RangeError(`leanto: ${p + f}: expected a natural number, got ${v}`);
}
-/
/-- `ckNat` accepts exactly the bigints that are natural numbers. -/
def ckNatOk : JV → Bool
  | .big v => decide (0 ≤ v)
  | _ => false

theorem ckNat_iff (v : JV) : ckNatOk v = true ↔ ∃ n : Nat, v = .big n := by
  cases v with
  | big n =>
    simp only [ckNatOk, decide_eq_true_eq, JV.big.injEq]
    exact ⟨fun h => ⟨n.toNat, by omega⟩, fun ⟨m, hm⟩ => by omega⟩
  | num _ => simp [ckNatOk]
  | other => simp [ckNatOk]

/- source: runtime/ts/runtime.ts
export function ckFin(v: unknown, n: bigint, p: string, f = ""): void {
  ckNat(v, p, f);
  if ((v as bigint) >= n) throw new RangeError(`leanto: ${p + f}: ${v as bigint} is not below ${n} (a Fin ${n})`);
}
-/
/-- `ckFin` accepts exactly the naturals below `n`. -/
def ckFinOk (n : Int) (v : JV) : Bool :=
  ckNatOk v && (match v with | .big x => decide (x < n) | _ => false)

theorem ckFin_iff (n : Nat) (v : JV) : ckFinOk n v = true ↔ ∃ i : Fin n, v = .big i := by
  cases v with
  | big x =>
    simp only [ckFinOk, ckNatOk, Bool.and_eq_true, decide_eq_true_eq, JV.big.injEq]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨x.toNat, by omega⟩, by show x = ((x.toNat : Nat) : Int); omega⟩, fun ⟨i, hi⟩ => by
      have := i.isLt; subst hi; exact ⟨by omega, by omega⟩⟩
  | num _ => simp [ckFinOk, ckNatOk]
  | other => simp [ckFinOk, ckNatOk]

/- source: runtime/ts/runtime.ts
export function ckInt(v: unknown, p: string, f = ""): void {
  if (typeof v === "number") {
    throw new TypeError(`leanto: ${p + f}: expected an Int (a bigint), got ${showArg(v)}: convert it with rt.int(${v}), or declare it Leanto.Int53 in Lean to pass a number (docs/guide.md, "Numbers")`);
  }
  if (typeof v !== "bigint") argError(p + f, "an Int (a bigint)", v);
}
-/
/-- `ckInt` accepts exactly the bigints. -/
def ckIntOk : JV → Bool
  | .big _ => true
  | _ => false

theorem ckInt_iff (v : JV) : ckIntOk v = true ↔ ∃ n : Int, v = .big n := by
  cases v with
  | big n => simp [ckIntOk]
  | num _ => simp [ckIntOk]
  | other => simp [ckIntOk]

/- source: runtime/ts/runtime.ts
export function ckN53(v: unknown, signed: boolean, p: string, f = ""): void {
  const want = signed ? "an Int53 (a whole number of magnitude at most 2^53 - 1)" : "a Nat53 (a whole number from 0 to 2^53 - 1)";
  if (typeof v === "bigint") {
    throw new TypeError(`leanto: ${p + f}: expected ${want}, got ${showArg(v)}: pass a number, rt.toNumber(${v}n)`);
  }
  if (typeof v !== "number" || !Number.isSafeInteger(v)) argError(p + f, want, v);
  if (!signed && v < 0) throw new RangeError(`leanto: ${p + f}: expected ${want}, got ${v}`);
}
-/
/-- `ckN53` accepts exactly the numbers that are safe integers (`-(2^53 - 1) ≤ v ≤ 2^53 - 1`, ECMA-262
`Number.isSafeInteger`, the `num (some i)` values), and for `Nat53` also `0 ≤ i`. -/
def ckN53Ok (signed : Bool) : JV → Bool
  | .num (some i) => decide (-(2 ^ 53 - 1) ≤ i ∧ i ≤ 2 ^ 53 - 1) && (signed || decide (0 ≤ i))
  | _ => false

theorem ckN53_iff (signed : Bool) (v : JV) :
    ckN53Ok signed v = true ↔ ∃ i : Int, v = .num (some i) ∧ (-(2 ^ 53 - 1) ≤ i ∧ i ≤ 2 ^ 53 - 1) ∧ (signed = true ∨ 0 ≤ i) := by
  cases v with
  | big _ => simp [ckN53Ok]
  | num o =>
    cases o with
    | none => simp [ckN53Ok]
    | some i => cases signed <;> simp [ckN53Ok, and_assoc]
  | other => simp [ckN53Ok]

end Correctness.Runtime.TSString
