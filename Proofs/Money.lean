import Specs.Money

/-!
# Proofs: formatting and parsing money (`Specs/Money.lean`)

The core is `parse_eq`: `parse s = some x` exactly when `s` is the sign,
`$`, and `body |x|` (what `format` writes after the `$`) or `plain |x|` (the
same without separators). Its two halves: `parseUnsigned_body`/`_plain`
(round trip), and `parseUnsigned_sound`, whose key step is
`digits_digitsValue`: digits without leading zeros are `digits` of their
value, so whatever `parse` accepts, `format` writes back.
-/

namespace Examples.Money.Proof
open Examples.Money

/-! ## Digit characters -/

theorem toNat_dc {d : Nat} (h : d < 10) : (Char.ofNat (48 + d)).toNat = 48 + d := by
  rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem isDigit_iff {c : Char} : c.isDigit = true ↔ 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
  rw [Char.isDigit_iff_toNat]; rfl

theorem dc_isDigit {d : Nat} (h : d < 10) : (Char.ofNat (48 + d)).isDigit = true := by
  rw [isDigit_iff, toNat_dc h]; omega

theorem dc_toNat {c : Char} (h : c.isDigit = true) : Char.ofNat (48 + (c.toNat - 48)) = c := by
  rw [isDigit_iff] at h
  rw [show 48 + (c.toNat - 48) = c.toNat by omega, Char.ofNat_toNat]

theorem digit_ne {c : Char} (h : c.isDigit = true) : c ≠ ',' ∧ c ≠ '.' ∧ c ≠ '0' ∨ c = '0' := by
  rw [isDigit_iff] at h
  by_cases h0 : c = '0'
  · exact .inr h0
  · refine .inl ⟨?_, ?_, h0⟩ <;> intro e <;> subst e <;> revert h <;> decide

theorem comma_of_digit {c : Char} (h : c.isDigit = true) : c ≠ ',' := by
  rcases digit_ne h with ⟨h, _⟩ | h
  · exact h
  · subst h; decide

theorem dot_of_digit {c : Char} (h : c.isDigit = true) : c ≠ '.' := by
  rcases digit_ne h with ⟨_, h, _⟩ | h
  · exact h
  · subst h; decide

theorem dc_ne_zero {d : Nat} (h : d < 10) (h0 : d ≠ 0) : Char.ofNat (48 + d) ≠ '0' := by
  intro e
  have := congrArg Char.toNat e
  rw [toNat_dc h] at this
  revert this; change 48 + d = 48 → False; omega

/-! ## `digits` and `digitsValue` -/

theorem digits_small {n : Nat} (h : n < 10) : digits n = [Char.ofNat (48 + n)] := by
  rw [digits]; simp [h]

theorem digits_big {n : Nat} (h : ¬ n < 10) :
    digits n = digits (n / 10) ++ [Char.ofNat (48 + n % 10)] := by
  rw [digits]; simp [h]

theorem digits_isDigit (n : Nat) : ∀ c ∈ digits n, c.isDigit = true := by
  induction n using digits.induct with
  | case1 n h => rw [digits_small h]; simp [dc_isDigit h]
  | case2 n h ih =>
    rw [digits_big h]
    simp only [List.mem_append, List.mem_singleton]
    rintro c (hc | rfl)
    · exact ih c hc
    · exact dc_isDigit (by omega)

theorem digitsValue_append (l : List Char) (c : Char) :
    digitsValue (l ++ [c]) = digitsValue l * 10 + (c.toNat - 48) := by
  simp [digitsValue]

theorem digitsValue_digits (n : Nat) : digitsValue (digits n) = n := by
  induction n using digits.induct with
  | case1 n h => rw [digits_small h]; simp [digitsValue, toNat_dc h]
  | case2 n h ih =>
    rw [digits_big h, digitsValue_append, ih, toNat_dc (by omega)]; omega

theorem digits_head (n : Nat) : ∃ d tl, digits n = d :: tl ∧ (d = '0' → n = 0) := by
  induction n using digits.induct with
  | case1 n h =>
    refine ⟨_, [], by rw [digits_small h], fun e => ?_⟩
    by_cases h0 : n = 0
    · exact h0
    · exact absurd e (dc_ne_zero h h0)
  | case2 n h ih =>
    obtain ⟨d, tl, e, hd⟩ := ih
    refine ⟨d, tl ++ [Char.ofNat (48 + n % 10)], by rw [digits_big h, e]; rfl, fun e => ?_⟩
    have := hd e; omega

theorem canonical_cons {d : Char} {tl : List Char} (h : d ≠ '0') :
    canonical (d :: tl) = (d :: tl).all Char.isDigit := by
  simp [canonical]
  split <;> simp_all

theorem canonical_digits (n : Nat) : canonical (digits n) = true := by
  obtain ⟨d, tl, e, hd⟩ := digits_head n
  by_cases h0 : d = '0'
  · have := hd h0; subst this; rw [digits_small (by omega)]; decide
  · rw [e, canonical_cons h0, ← e, List.all_eq_true]; exact digits_isDigit n

/-- The heart of `parse`'s soundness: canonical digits are `digits` of their value. -/
theorem foldl_ge (l : List Char) (a : Nat) :
    a ≤ l.foldl (fun acc c => acc * 10 + (c.toNat - 48)) a := by
  induction l generalizing a with
  | nil => simp
  | cons c l ih => simp only [List.foldl_cons]; have := ih (a * 10 + (c.toNat - 48)); omega

theorem digitsValue_pos {d : Char} {tl : List Char} (hd : d.isDigit = true) (h0 : d ≠ '0') :
    1 ≤ digitsValue (d :: tl) := by
  have hn : d.toNat ≠ 48 := fun e => h0 (Char.toNat_inj.1 (by rw [e]; rfl))
  rw [isDigit_iff] at hd
  have := foldl_ge tl (0 * 10 + (d.toNat - 48))
  simp only [digitsValue, List.foldl_cons]
  omega

/-- Induction from the right (`List.reverseRecOn` is not in core). -/
theorem snoc_induction {motive : List Char → Prop} (nil : motive [])
    (snoc : ∀ l c, motive l → motive (l ++ [c])) (l : List Char) : motive l := by
  rw [← l.reverse_reverse]
  induction l.reverse with
  | nil => exact nil
  | cons c m ih => rw [List.reverse_cons]; exact snoc _ c ih

theorem digits_digitsValue_of {ds : List Char} :
    ds ≠ [] → (∀ c ∈ ds, c.isDigit = true) → ds.head? ≠ some '0' → digits (digitsValue ds) = ds := by
  induction ds using snoc_induction with
  | nil => intro h; exact absurd rfl h
  | snoc l c ih =>
    intro _ hall hhead
    have hc : c.isDigit = true := hall c (by simp)
    have hc' := isDigit_iff.1 hc
    rw [digitsValue_append]
    match l, ih, hall, hhead with
    | [], _, _, _ =>
      simp only [digitsValue, List.foldl_nil, List.nil_append]
      rw [digits_small (by omega), Nat.zero_mul, Nat.zero_add, dc_toNat hc]
    | d :: tl, ih, hall, hhead =>
      have hd : d.isDigit = true := hall d (by simp)
      have h0 : d ≠ '0' := fun e => hhead (by simp [e])
      have hpos := digitsValue_pos (tl := tl) hd h0
      have ih := ih (by simp) (fun c hc => hall c (List.mem_append_left _ hc)) (by simpa using h0)
      rw [digits_big (by omega)]
      rw [show (digitsValue (d :: tl) * 10 + (c.toNat - 48)) / 10 = digitsValue (d :: tl) by omega,
        show (digitsValue (d :: tl) * 10 + (c.toNat - 48)) % 10 = c.toNat - 48 by omega, ih, dc_toNat hc]

theorem canonical_iff {ds : List Char} :
    canonical ds = true ↔ ds = ['0'] ∨ (ds ≠ [] ∧ (∀ c ∈ ds, c.isDigit = true) ∧ ds.head? ≠ some '0') := by
  match ds with
  | [] => simp [canonical]
  | d :: tl =>
    by_cases h0 : d = '0'
    · subst h0
      cases tl with
      | nil => simp [canonical]
      | cons e tl => simp [canonical]
    · rw [canonical_cons h0]; simp [h0]


theorem digits_digitsValue {ds : List Char} (h : canonical ds = true) : digits (digitsValue ds) = ds := by
  rcases canonical_iff.1 h with rfl | ⟨h1, h2, h3⟩
  · rw [show digitsValue ['0'] = 0 by rfl, digits_small (by omega)]
  · exact digits_digitsValue_of h1 h2 h3


/-! ## Separators -/

theorem gt_small {ds : List Char} (h : ds.length ≤ 3) : groupThousands ds = ds := by
  rw [groupThousands]; simp [h]

theorem gt_big {ds : List Char} (h : ¬ ds.length ≤ 3) : groupThousands ds =
    groupThousands (ds.take (ds.length - 3)) ++ ',' :: ds.drop (ds.length - 3) := by
  rw [groupThousands]; simp [h]

theorem gt_mem {ds : List Char} {c : Char} (h : c ∈ groupThousands ds) : c ∈ ds ∨ c = ',' := by
  induction ds using groupThousands.induct with
  | case1 ds hle => rw [gt_small hle] at h; exact .inl h
  | case2 ds hgt ih =>
    rw [gt_big hgt] at h
    simp only [List.mem_append, List.mem_cons] at h
    rcases h with h | h | h
    · rcases ih h with h | h
      · exact .inl (List.mem_of_mem_take h)
      · exact .inr h
    · exact .inr h
    · exact .inl (List.mem_of_mem_drop h)

theorem gt_filter {ds : List Char} (h : ',' ∉ ds) : (groupThousands ds).filter (· != ',') = ds := by
  induction ds using groupThousands.induct with
  | case1 ds hle =>
    rw [gt_small hle, List.filter_eq_self]
    intro c hc; have : c ≠ ',' := fun e => h (e ▸ hc); simpa using this
  | case2 ds hgt ih =>
    rw [gt_big hgt, List.filter_append, ih (fun hm => h (List.mem_of_mem_take hm))]
    have : (ds.drop (ds.length - 3)).filter (· != ',') = ds.drop (ds.length - 3) := by
      rw [List.filter_eq_self]
      intro c hc; have : c ≠ ',' := fun e => h (e ▸ List.mem_of_mem_drop hc); simpa using this
    simp [this]

/-! ## Cents -/

/-- The two cent digits `format` writes for `m < 100`. -/
def frac (m : Nat) : List Char := if m < 10 then '0' :: digits m else digits m

theorem frac_spec {m : Nat} (h : m < 100) :
    ∃ a b, frac m = [a, b] ∧ a.isDigit = true ∧ b.isDigit = true ∧ digitsValue [a, b] = m := by
  by_cases h10 : m < 10
  · refine ⟨'0', Char.ofNat (48 + m), by simp [frac, h10, digits_small h10], by decide, dc_isDigit h10, ?_⟩
    simp [digitsValue, toNat_dc h10]
  · refine ⟨Char.ofNat (48 + m / 10), Char.ofNat (48 + m % 10), ?_, dc_isDigit (by omega),
      dc_isDigit (by omega), ?_⟩
    · simp [frac, h10, digits_big h10, digits_small (show m / 10 < 10 by omega)]
    · simp [digitsValue, toNat_dc (show m / 10 < 10 by omega), toNat_dc (show m % 10 < 10 by omega)]
      omega

theorem frac_inv {a b : Char} (ha : a.isDigit = true) (hb : b.isDigit = true) :
    frac (digitsValue [a, b]) = [a, b] := by
  have ha' := isDigit_iff.1 ha
  have hb' := isDigit_iff.1 hb
  have hv : digitsValue [a, b] = (a.toNat - 48) * 10 + (b.toNat - 48) := by simp [digitsValue]
  rw [hv]
  by_cases h10 : (a.toNat - 48) * 10 + (b.toNat - 48) < 10
  · have : a = '0' := Char.toNat_inj.1 (by rw [show '0'.toNat = 48 by rfl]; omega)
    subst this
    simp only [frac, h10, ite_true, digits_small h10]
    rw [show (('0' : Char).toNat - 48) * 10 + (b.toNat - 48) = b.toNat - 48 by
      rw [show ('0' : Char).toNat = 48 by rfl]; omega, dc_toNat hb]
  · simp only [frac, h10, ite_false, digits_big h10]
    rw [digits_small (by omega),
      show ((a.toNat - 48) * 10 + (b.toNat - 48)) / 10 = a.toNat - 48 by omega,
      show ((a.toNat - 48) * 10 + (b.toNat - 48)) % 10 = b.toNat - 48 by omega, dc_toNat ha, dc_toNat hb]
    rfl

/-! ## `parseUnsigned` -/

/-- What `format` writes after `$`, and the same without separators. -/
def body (n : Nat) : List Char := groupThousands (digits (n / 100)) ++ '.' :: frac (n % 100)
def plain (n : Nat) : List Char := digits (n / 100) ++ '.' :: frac (n % 100)

theorem no_dot_digits (n : Nat) : ∀ c ∈ digits n, (c != '.') = true := by
  intro c hc; simpa using dot_of_digit (digits_isDigit n c hc)

theorem no_dot_gt (n : Nat) : ∀ c ∈ groupThousands (digits n), (c != '.') = true := by
  intro c hc
  rcases gt_mem hc with h | h
  · exact no_dot_digits n c h
  · subst h; decide

theorem no_comma_digits (n : Nat) : ',' ∉ digits n := fun h => comma_of_digit (digits_isDigit n _ h) rfl

theorem parseUnsigned_split {G : List Char} (hG : ∀ c ∈ G, (c != '.') = true) (a b : Char) :
    parseUnsigned (G ++ ['.', a, b]) =
      if canonical (G.filter (· != ',')) && a.isDigit && b.isDigit &&
          (G == G.filter (· != ',') || G == groupThousands (G.filter (· != ',')))
      then some (digitsValue (G.filter (· != ',')) * 100 + digitsValue [a, b]) else none := by
  simp only [parseUnsigned, List.takeWhile_append_of_pos hG, List.dropWhile_append_of_pos hG]
  simp

theorem parseUnsigned_body (n : Nat) : parseUnsigned (body n) = some n := by
  obtain ⟨a, b, hf, ha, hb, hv⟩ := frac_spec (Nat.mod_lt n (show 100 > 0 by omega))
  rw [body, hf, parseUnsigned_split (no_dot_gt _), gt_filter (no_comma_digits _)]
  simp [canonical_digits, ha, hb, digitsValue_digits, hv]
  omega

theorem parseUnsigned_plain (n : Nat) : parseUnsigned (plain n) = some n := by
  obtain ⟨a, b, hf, ha, hb, hv⟩ := frac_spec (Nat.mod_lt n (show 100 > 0 by omega))
  have hfil : (digits (n / 100)).filter (· != ',') = digits (n / 100) := by
    rw [← gt_filter (no_comma_digits (n / 100)), List.filter_filter]; simp [gt_filter (no_comma_digits _)]
  rw [plain, hf, parseUnsigned_split (no_dot_digits _), hfil]
  simp [canonical_digits, ha, hb, digitsValue_digits, hv]
  omega

theorem parseUnsigned_sound {cs : List Char} {n : Nat} (h : parseUnsigned cs = some n) :
    cs = body n ∨ cs = plain n := by
  have hG : ∀ c ∈ cs.takeWhile (· != '.'), (c != '.') = true :=
    List.all_eq_true.1 List.all_takeWhile
  have hcs := (List.takeWhile_append_dropWhile (p := (· != '.')) (l := cs)).symm
  unfold parseUnsigned at h
  split at h
  · rename_i a b hD
    rw [hD] at hcs
    generalize cs.takeWhile (· != '.') = G at hcs hG h
    subst hcs
    simp only at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨⟨hcan, ha⟩, hb⟩, hw⟩ := hc
      cases h
      have ha' := isDigit_iff.1 ha
      have hb' := isDigit_iff.1 hb
      have hv : digitsValue [a, b] = (a.toNat - 48) * 10 + (b.toNat - 48) := by simp [digitsValue]
      have hq : (digitsValue (G.filter (· != ',')) * 100 + digitsValue [a, b]) / 100 =
          digitsValue (G.filter (· != ',')) := by omega
      have hr : (digitsValue (G.filter (· != ',')) * 100 + digitsValue [a, b]) % 100 =
          digitsValue [a, b] := by omega
      simp only [body, plain, hq, hr, digits_digitsValue hcan, frac_inv ha hb]
      rcases hw with hw | hw
      · exact .inr (by rw [← hw])
      · exact .inl (by rw [← hw])
    · cases h
  · cases h

/-! ## `format` and `parse` -/

def sgn (x : Int) : List Char := if x < 0 then ['-'] else []

theorem format_toList (x : Int) : (format x).toList = sgn x ++ '$' :: body x.natAbs := by
  simp only [format, String.toList_append, String.toList_ofList, body, frac, sgn]
  split <;> simp

theorem frac_filter (m : Nat) (h : m < 100) : (frac m).filter (· != ',') = frac m := by
  obtain ⟨a, b, hf, ha, hb, _⟩ := frac_spec h
  rw [hf]; simp [comma_of_digit ha, comma_of_digit hb]

theorem format_filter (x : Int) :
    (format x).toList.filter (· != ',') = sgn x ++ '$' :: plain x.natAbs := by
  rw [format_toList, body, plain]
  have := frac_filter (x.natAbs % 100) (Nat.mod_lt _ (by omega))
  simp only [sgn]; split <;> simp [List.filter_append, gt_filter (no_comma_digits _), this]

theorem parse_eq (s : String) (x : Int) :
    parse s = some x ↔ s.toList = sgn x ++ '$' :: body x.natAbs ∨ s.toList = sgn x ++ '$' :: plain x.natAbs := by
  constructor
  · intro h
    unfold parse at h
    split at h
    · rename_i rest hs
      split at h
      · rename_i n hn
        split at h
        · cases h
        · cases h
          rename_i h0
          have : (-(n : Int)).natAbs = n := by omega
          simp only [sgn, this, show -(n : Int) < 0 by simp at h0; omega, ite_true, hs]
          rcases parseUnsigned_sound hn with e | e <;> simp [e]
      · cases h
    · rename_i _ rest hs
      cases hn : parseUnsigned rest with
      | none => simp [hn] at h
      | some n =>
        simp only [hn, Option.map_some, Option.some.injEq] at h
        subst h
        simp only [Int.ofNat_eq_natCast, sgn, hs]
        simp only [show ¬ ((n : Int) < 0) by omega, ite_false, List.nil_append, Int.natAbs_natCast,
          List.cons.injEq, true_and]
        exact parseUnsigned_sound hn
    · cases h
  · intro h
    unfold parse
    by_cases hx : x < 0
    · have hn : x.natAbs ≠ 0 := by omega
      have hx' : -((x.natAbs : Nat) : Int) = x := by omega
      rcases h with h | h <;> simp only [sgn, hx, ite_true, List.cons_append, List.nil_append] at h <;>
        simp [h, parseUnsigned_body, parseUnsigned_plain, hn, hx']
    · have hx' : ((x.natAbs : Nat) : Int) = x := by omega
      rcases h with h | h <;> simp only [sgn, hx, ite_false, List.nil_append] at h <;>
        simp [h, parseUnsigned_body, parseUnsigned_plain, hx']

end Examples.Money.Proof

open Examples.Money.Proof

theorem Examples.Money.parseExact : Examples.Money.Spec.parseExact := by
  intro s x
  rw [parse_eq, ← String.toList_inj, format_filter, format_toList]

theorem Examples.Money.roundTrip : Examples.Money.Spec.roundTrip := fun x =>
  (Examples.Money.parseExact _ x).2 (.inl rfl)

theorem Examples.Money.rejectsNoDigits : Examples.Money.Spec.rejectsNoDigits := by
  intro s h
  cases hp : Examples.Money.parse s with
  | none => rfl
  | some x =>
    exfalso
    obtain ⟨a, b, hf, ha, _, _⟩ := frac_spec (Nat.mod_lt x.natAbs (by omega : 100 > 0))
    have hmem : a ∈ s.toList := by
      rcases (parse_eq s x).1 hp with e | e <;> rw [e] <;> simp [body, plain, hf]
    simp [h a hmem] at ha

theorem Examples.Money.separatorsExact : Examples.Money.Spec.separatorsExact := by
  intro s x hc hp
  rcases (Examples.Money.parseExact s x).1 hp with e | e
  · exact e
  · rw [e] at hc; simp at hc

/-! ## Rounding and splitting -/

/-- `roundDiv n d` is within half of `n / d`. -/
theorem Examples.Money.roundDiv_near (n : Int) (d : Nat) (h : 0 < d) :
    2 * (Examples.Money.roundDiv n d * d - n).natAbs ≤ d := by
  have hm := Nat.div_add_mod (2 * n.natAbs + d) (2 * d)
  have hl := Nat.mod_lt (2 * n.natAbs + d) (show 0 < 2 * d by omega)
  simp only [Examples.Money.roundDiv]
  generalize (2 * n.natAbs + d) / (2 * d) = q at *
  have e : 2 * d * q = 2 * (q * d) := by rw [Nat.mul_assoc, Nat.mul_comm d q]
  have c : ((q * d : Nat) : Int) = (q : Int) * d := by simp
  rw [e] at hm
  split
  · rw [Int.neg_mul, ← c]; omega
  · rw [← c]; omega

/-- A half rounds away from zero. -/
theorem Examples.Money.roundDiv_half (k : Nat) (d : Nat) (h : 0 < d) :
    Examples.Money.roundDiv ((2 * k + 1) * d : Nat) (2 * d) = k + 1 ∧
    Examples.Money.roundDiv (-((2 * k + 1) * d : Nat)) (2 * d) = -(k + 1) := by
  have hp : 0 < (2 * k + 1) * d := Nat.mul_pos (by omega) h
  have q : (2 * ((2 * k + 1) * d) + 2 * d) / (2 * (2 * d)) = k + 1 := by
    rw [show 2 * ((2 * k + 1) * d) + 2 * d = (k + 1) * (2 * (2 * d)) by grind]
    exact Nat.mul_div_cancel _ (by omega)
  simp only [Examples.Money.roundDiv]
  constructor
  · rw [if_neg (by omega), Int.natAbs_natCast, q]; rfl
  · rw [if_pos (by omega), Int.natAbs_neg, Int.natAbs_natCast, q]; rfl

/-- `splitCharge` is Lean's division toward zero. -/
theorem Examples.Money.splitCharge_eq (a n : Int) : Examples.Money.splitCharge a n = a.tdiv n := by
  cases a <;> cases n <;> simp [Examples.Money.splitCharge, Int.tdiv] <;> grind

theorem Examples.Money.chargeRemainder_eq (a n : Int) : Examples.Money.chargeRemainder a n = a.tmod n := by
  rw [Examples.Money.chargeRemainder, Examples.Money.splitCharge_eq, Int.tmod_def, Int.mul_comm]

/-- Nothing is lost: the charges and the remainder are the amount. -/
theorem Examples.Money.split_exact (a n : Int) :
    Examples.Money.splitCharge a n * n + Examples.Money.chargeRemainder a n = a := by
  simp only [Examples.Money.chargeRemainder]; omega
