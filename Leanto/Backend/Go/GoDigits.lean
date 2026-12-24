import Leanto.Backend.Go.GoStd
import Leanto.Verification.Digits
/-!
# The Go runtime reads a number's digits as Lean does, and writes them so

Taken for granted: math/big's `SetString(s, 10)` gives the number that decimal digits write, after a `-` or not, and `FormatInt`
writes `Int.repr`'s digits. A digit is one byte.
-/
namespace RuntimeGo.Digits
open HostGo Leanto.Verification

/-- The number that digits write. -/
abbrev value (ds : List Char) : Nat := Nat.ofDigitChars 10 ds 0
@[irreducible] def splitDigits : Nat := 1024
theorem split_pos : 0 < splitDigits := by unfold splitDigits; decide
-- model: `new(big.Int).SetString(s, 10)`, where `s` is digits, after a `-` or not
def setString (s : List Char) : Option Int := signed s

/-- `for 2*k < n { k *= 2 }` -/
def half (n k : Nat) : Nat := if 0 < k ∧ 2 * k < n then half n (2 * k) else k
termination_by n - k
theorem half_ok (n k : Nat) (h0 : 0 < k) (h : k < n) : 0 < half n k ∧ half n k < n := by
  fun_induction half n k with
  | case1 k h' ih => exact ih (by omega) h'.2
  | case2 k h' => exact ⟨h0, h⟩

/- source: Leanto/Backend/Go/rt/num.go
	pow10 := map[int]*big.Int{}
	var conv func(s string) (*big.Int, bool)
	conv = func(s string) (*big.Int, bool) {
		n := len(s)
		if n <= splitDigits {
			return new(big.Int).SetString(s, 10)
		}
		k := splitDigits
		for 2*k < n {
			k *= 2
		}
		hi, ok1 := conv(s[:n-k])
		lo, ok2 := conv(s[n-k:])
		if !ok1 || !ok2 {
			return nil, false
		}
		p, ok := pow10[k]
		if !ok {
			p = new(big.Int).Exp(big.NewInt(10), big.NewInt(int64(k)), nil)
			pow10[k] = p
		}
		return hi.Add(hi.Mul(hi, p), lo), true
	}
	return conv(s)
-/
abbrev Pows := List (Nat × Int)
/-- What `conv` gives, and what is in `pow10` then. It goes no deeper than `n`, if `d` has no more digits. -/
def conv : Nat → List Char → Pows → Option (Int × Pows)
  | 0, _, _ => none
  | n + 1, d, pows =>
    if d.length ≤ splitDigits then (setString d).map (·, pows) else
    let k := half d.length splitDigits
    match conv n (d.take (d.length - k)) pows with
    | none => none
    | some (hi, pows) => match conv n (d.drop (d.length - k)) pows with
      | none => none
      | some (lo, pows) => match pows.lookup k with
        | some p => some (hi * p + lo, pows)
        | none => some (hi * 10 ^ k + lo, (k, 10 ^ k) :: pows)

/-- `pow10` has powers of ten. -/
def Pows.Ok (pows : Pows) : Prop := ∀ k p, pows.lookup k = some p → p = 10 ^ k
theorem isDigit_minus {d : List Char} (h : d.all Char.isDigit) : ∀ ds, d ≠ '-' :: ds := by rintro ds rfl; simp at h
theorem setString_digits {d : List Char} (h : d.all Char.isDigit) (h0 : d ≠ []) : setString d = some (value d : Int) := by
  unfold setString signed; split
  · exact (isDigit_minus h _ rfl).elim
  · rw [decimal, ite_eq_left ⟨h0, h⟩]; rfl
theorem conv_ok : ∀ (n : Nat) (d : List Char) (pows : Pows), d.length ≤ n → d.all Char.isDigit → d ≠ [] → pows.Ok →
    ∃ pows', conv n d pows = some ((value d : Int), pows') ∧ pows'.Ok
  | 0, d, _, hn, _, h0, _ => (h0 (List.length_eq_zero_iff.1 (by omega))).elim
  | n + 1, d, pows, hn, h, h0, hp => by
    rw [conv]; split
    · exact ⟨pows, by rw [setString_digits h h0]; rfl, hp⟩
    · rename_i hl
      obtain ⟨k0, k1⟩ := half_ok d.length splitDigits split_pos (by omega)
      dsimp only
      generalize half d.length splitDigits = k at k0 k1 ⊢
      have ha : ∀ x ∈ d, x.isDigit := List.all_eq_true.1 h
      obtain ⟨p1, e1, h1⟩ := conv_ok n (d.take (d.length - k)) pows (by simp; omega) (List.all_eq_true.2 fun x hx => ha x (List.mem_of_mem_take hx))
        (fun e => by have := congrArg List.length e; simp at this; omega) hp
      obtain ⟨p2, e2, h2⟩ := conv_ok n (d.drop (d.length - k)) p1 (by simp; omega) (List.all_eq_true.2 fun x hx => ha x (List.mem_of_mem_drop hx))
        (fun e => by have := congrArg List.length e; simp at this; omega) h1
      have hv : (value (d.take (d.length - k)) : Int) * 10 ^ k + value (d.drop (d.length - k)) = value d := by
        have hl : (d.drop (d.length - k)).length = k := by simp; omega
        conv => rhs; rw [← List.take_append_drop (d.length - k) d]
        show _ = ((Nat.ofDigitChars 10 (d.take (d.length - k) ++ d.drop (d.length - k)) 0 : Nat) : Int)
        rw [Nat.ofDigitChars_append, Nat.ofDigitChars_eq_ofDigitChars_zero (l := d.drop (d.length - k)), hl, Nat.mul_comm]
        push_cast; rfl
      simp only [e1, e2]
      split
      · rename_i p hk; rw [h2 _ _ hk, hv]; exact ⟨p2, rfl, h2⟩
      · rw [hv]
        refine ⟨_, rfl, fun k' p' e => ?_⟩
        rw [List.lookup_cons] at e; split at e
        · rename_i hk; cases e; rw [eq_of_beq hk]
        · exact h2 _ _ e

/- source: Leanto/Backend/Go/rt/num.go
func bigOfDigits(s string) (*big.Int, bool) {
	if len(s) <= splitDigits {
		return new(big.Int).SetString(s, 10)
	}
	if s[0] == '-' {
		b, ok := bigOfDigits(s[1:])
		return b.Neg(b), ok
	}
-/
def bigOfDigits (s : List Char) : Option Int :=
  if s.length ≤ splitDigits then setString s
  else match s with
    | '-' :: d => (bigOfDigits d).map (- ·)
    | s => (conv s.length s []).map (·.1)
termination_by s.length
theorem bigOfDigits_digits {d : List Char} (h : d.all Char.isDigit) (h0 : d ≠ []) : bigOfDigits d = some (value d : Int) := by
  rw [bigOfDigits]; split
  · exact setString_digits h h0
  · obtain ⟨p, e, _⟩ := conv_ok d.length d [] (Nat.le_refl _) h h0 nofun; rw [e]; rfl
  · exact fun ds e => isDigit_minus h ds e
theorem decimal_some {d : List Char} {n : Nat} (h : decimal d = some n) : d ≠ [] ∧ d.all Char.isDigit ∧ value d = n := by
  unfold decimal at h; split at h
  · rename_i h'; cases h; exact ⟨h'.1, h'.2, rfl⟩
  · cases h
theorem bigOfDigits_ok {s : List Char} {i : Int} (h : signed s = some i) : bigOfDigits s = some i := by
  unfold signed at h; split at h
  · obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨a, b, rfl⟩ := decimal_some hn
    rw [bigOfDigits]; split
    · simp [setString, signed, hn]
    · simp [bigOfDigits_digits b a]
  · obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨a, b, rfl⟩ := decimal_some hn
    exact bigOfDigits_digits b a

/- source: Leanto/Backend/Go/rt/num.go
func NatFromString(s string) Nat {
	b, ok := bigOfDigits(s)
	if !ok || b.Sign() < 0 {
		panic(fmt.Sprintf("rt.NatFromString: %q", s))
	}
	return natOwned(b)
}
-/
def natFromString (s : List Char) : Option GoNat := (bigOfDigits s).bind fun b => if b < 0 then none else some (natOwned b)
theorem natFromString_ok {s : List Char} {n : Nat} (h : decimal s = some n) : ∃ m, natFromString s = some m ∧ m.Ok ∧ m.val = n := by
  obtain ⟨a, b, rfl⟩ := decimal_some h
  refine ⟨natOf (value s), ?_, natOf_spec _⟩
  rw [natFromString, bigOfDigits_digits b a, Option.bind_some, ite_eq_right (by omega), natOwned_nat]
/- source: Leanto/Backend/Go/rt/num.go
func IntFromString(s string) Int {
	b, ok := bigOfDigits(s)
	if !ok {
		panic(fmt.Sprintf("rt.IntFromString: %q", s))
	}
	return intOwned(b)
}
-/
def intFromString (s : List Char) : Option GoInt := (bigOfDigits s).map intOwned
theorem intFromString_ok {s : List Char} {i : Int} (h : signed s = some i) : ∃ m, intFromString s = some m ∧ m.Ok ∧ m.val = i :=
  ⟨intOwned i, by rw [intFromString, bigOfDigits_ok h]; rfl, intOwned_spec i⟩

end RuntimeGo.Digits
