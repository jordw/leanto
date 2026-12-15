import Correctness.Runtime.TSValueMap

/-!
# `runtime/ts/runtime.ts`: `keyOf` is injective

`keyOf` is the index of a `ValueMap` that has no `KeyFn`: two keys are one key exactly when their
`keyOf` strings are equal. Here: the string case through `JSON.stringify`'s quoting, bigints and
the constants, arrays (nested), by the property that each encoding is prefix-free
(`keyOf a ++ r = keyOf b ++ r'` gives `a = b` and `r = r'` when the rest begins with a
delimiter).
-/

namespace Correctness.Runtime.TSString

/-- -- model: `hexDigit` of ECMA-262 `UnicodeEscape` (lowercase). -/
def hexDigit (d : Nat) : Nat := if d < 10 then 48 + d else 87 + d

/-- -- model: `QuoteJSONString`'s treatment of one code point (ECMA-262 25.5.2.3): `"` and `\`
and the control characters are escaped, any other code point stands for itself. -/
def esc (n : Nat) : Units :=
  if n = 34 then [92, 34]
  else if n = 92 then [92, 92]
  else if n = 8 then [92, 98]
  else if n = 9 then [92, 116]
  else if n = 10 then [92, 110]
  else if n = 12 then [92, 102]
  else if n = 13 then [92, 114]
  else if n < 32 then [92, 117, 48, 48, hexDigit (n / 16), hexDigit (n % 16)]
  else encCP n

theorem hexDigit_inj (a b : Nat) (ha : a < 16) (hb : b < 16) (h : hexDigit a = hexDigit b) : a = b := by
  unfold hexDigit at h; split at h <;> split at h <;> omega

/-- The second character of the two-character escapes. -/
def escCode (n : Nat) : Nat :=
  if n = 34 then 34 else if n = 92 then 92 else if n = 8 then 98 else if n = 9 then 116
  else if n = 10 then 110 else if n = 12 then 102 else 114

def Special (n : Nat) : Prop := n = 34 ∨ n = 92 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 12 ∨ n = 13

theorem esc_special (n : Nat) (h : Special n) : esc n = [92, escCode n] := by
  unfold Special at h; unfold esc escCode
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem esc_hex (n : Nat) (h : ¬ Special n) (hl : n < 32) :
    esc n = [92, 117, 48, 48, hexDigit (n / 16), hexDigit (n % 16)] := by
  unfold Special at h; unfold esc
  have : ¬ n = 34 := fun e => h (Or.inl e)
  have : ¬ n = 92 := fun e => h (Or.inr (Or.inl e))
  have : ¬ n = 8 := fun e => h (Or.inr (Or.inr (Or.inl e)))
  have : ¬ n = 9 := fun e => h (Or.inr (Or.inr (Or.inr (Or.inl e))))
  have : ¬ n = 10 := fun e => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e)))))
  have : ¬ n = 12 := fun e => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))))
  have : ¬ n = 13 := fun e => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e))))))
  simp [*]

theorem esc_raw (n : Nat) (h : ¬ Special n) (hl : 32 ≤ n) : esc n = encCP n := by
  unfold Special at h; unfold esc
  have : ¬ n = 34 := fun e => h (Or.inl e)
  have : ¬ n = 92 := fun e => h (Or.inr (Or.inl e))
  have : ¬ n = 8 := fun e => h (Or.inr (Or.inr (Or.inl e)))
  have : ¬ n = 9 := fun e => h (Or.inr (Or.inr (Or.inr (Or.inl e))))
  have : ¬ n = 10 := fun e => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e)))))
  have : ¬ n = 12 := fun e => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))))
  have : ¬ n = 13 := fun e => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e))))))
  have : ¬ n < 32 := by omega
  simp [*]

theorem escCode_inj (n m : Nat) (hn : Special n) (hm : Special m) (h : escCode n = escCode m) : n = m := by
  unfold Special at hn hm; unfold escCode at h
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at h ⊢

theorem escCode_mem (n : Nat) (h : Special n) : escCode n ≠ 117 ∧ escCode n ≠ 0 := by
  unfold Special at h; unfold escCode
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem raw_prefix (n m : Nat) (hn : n < 0xD800 ∨ (0xDFFF < n ∧ n < 0x110000))
    (hm : m < 0xD800 ∨ (0xDFFF < m ∧ m < 0x110000)) (r r' : Units) (h : encCP n ++ r = encCP m ++ r') :
    n = m ∧ r = r' := by
  unfold encCP at h
  by_cases h1 : n < 0x10000 <;> by_cases h2 : m < 0x10000 <;> simp only [h1, h2, ↓reduceIte] at h <;>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
  · exact ⟨h.1, h.2⟩
  · omega
  · omega
  · obtain ⟨e1, e2, e3⟩ := h
    refine ⟨by omega, e3⟩

theorem ne92 (n : Nat) (h : ¬ Special n) : n ≠ 92 := fun e => h (Or.inr (Or.inl e))

theorem esc_prefix (n m : Nat) (hn : n < 0xD800 ∨ (0xDFFF < n ∧ n < 0x110000))
    (hm : m < 0xD800 ∨ (0xDFFF < m ∧ m < 0x110000)) (r r' : Units) (h : esc n ++ r = esc m ++ r') :
    n = m ∧ r = r' := by
  by_cases sn : Special n <;> by_cases sm : Special m
  · rw [esc_special n sn, esc_special m sm] at h
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
    exact ⟨escCode_inj n m sn sm h.2.1, h.2.2⟩
  · by_cases lm : m < 32
    · rw [esc_special n sn, esc_hex m sm lm] at h
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      have := (escCode_mem n sn).1
      exact absurd h.2.1 this
    · have := ne92 m sm
      rw [esc_special n sn, esc_raw m sm (by omega)] at h
      unfold encCP at h
      by_cases h2 : m < 0x10000 <;> simp only [h2, ↓reduceIte, List.cons_append, List.nil_append, List.cons.injEq] at h <;> omega
  · by_cases ln : n < 32
    · rw [esc_hex n sn ln, esc_special m sm] at h
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      have := (escCode_mem m sm).1
      exact absurd h.2.1.symm this
    · have := ne92 n sn
      rw [esc_raw n sn (by omega), esc_special m sm] at h
      unfold encCP at h
      by_cases h2 : n < 0x10000 <;> simp only [h2, ↓reduceIte, List.cons_append, List.nil_append, List.cons.injEq] at h <;> omega
  · by_cases ln : n < 32 <;> by_cases lm : m < 32
    · rw [esc_hex n sn ln, esc_hex m sm lm] at h
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      obtain ⟨-, -, -, -, e1, e2, e3⟩ := h
      have a1 := hexDigit_inj _ _ (by omega) (by omega) e1
      have a2 := hexDigit_inj _ _ (by omega) (by omega) e2
      exact ⟨by omega, e3⟩
    · have := ne92 m sm
      rw [esc_hex n sn ln, esc_raw m sm (by omega)] at h
      unfold encCP at h
      by_cases h2 : m < 0x10000 <;> simp only [h2, ↓reduceIte, List.cons_append, List.nil_append, List.cons.injEq] at h <;> omega
    · have := ne92 n sn
      rw [esc_raw n sn (by omega), esc_hex m sm lm] at h
      unfold encCP at h
      by_cases h2 : n < 0x10000 <;> simp only [h2, ↓reduceIte, List.cons_append, List.nil_append, List.cons.injEq] at h <;> omega
    · rw [esc_raw n sn (by omega), esc_raw m sm (by omega)] at h
      exact raw_prefix n m hn hm r r' h

theorem esc_ne_34 (n : Nat) (hn : n < 0xD800 ∨ (0xDFFF < n ∧ n < 0x110000)) (r : Units) :
    ∀ r', esc n ++ r ≠ 34 :: r' := by
  intro r' h
  by_cases sn : Special n
  · rw [esc_special n sn] at h
    simp at h
  · by_cases ln : n < 32
    · rw [esc_hex n sn ln] at h; simp at h
    · rw [esc_raw n sn (by omega)] at h
      unfold encCP at h
      have h34 : n ≠ 34 := fun e => sn (Or.inl e)
      by_cases h2 : n < 0x10000 <;> simp only [h2, ↓reduceIte, List.cons_append, List.nil_append, List.cons.injEq] at h <;> omega

/-- The body of `JSON.stringify(s)`: each code point through `esc`. -/
def jbody (xs : List Char) : Units := xs.flatMap fun c => esc c.val.toNat

theorem jbody_prefix : ∀ (xs ys : List Char) (r r' : Units),
    jbody xs ++ 34 :: r = jbody ys ++ 34 :: r' → xs = ys ∧ r = r'
  | [], [], r, r', h => by
    simp only [jbody, List.flatMap_nil, List.nil_append, List.cons.injEq, true_and] at h
    exact ⟨rfl, h⟩
  | [], c :: ys, r, r', h => by
    exfalso
    simp only [jbody, List.flatMap_nil, List.flatMap_cons, List.nil_append] at h
    rw [List.append_assoc] at h
    exact esc_ne_34 c.val.toNat (char_valid c) _ _ h.symm
  | c :: xs, [], r, r', h => by
    exfalso
    simp only [jbody, List.flatMap_nil, List.flatMap_cons, List.nil_append] at h
    rw [List.append_assoc] at h
    exact esc_ne_34 c.val.toNat (char_valid c) _ _ h
  | c :: xs, d :: ys, r, r', h => by
    simp only [jbody, List.flatMap_cons] at h
    rw [List.append_assoc, List.append_assoc] at h
    obtain ⟨h1, h2⟩ := esc_prefix _ _ (char_valid c) (char_valid d) _ _ h
    have hc : c = d := char_eq_of_toNat c d h1
    subst hc
    obtain ⟨e1, e2⟩ := jbody_prefix xs ys r r' h2
    exact ⟨by rw [e1], e2⟩

/-! ## Decimal integers -/

/-- A digit unit. -/
def IsDigit (x : Nat) : Prop := 48 ≤ x ∧ x ≤ 57

instance (x : Nat) : Decidable (IsDigit x) := by unfold IsDigit; infer_instance

/-- -- model: the decimal digits of a natural number (`BigInt::toString`, `Number::toString` of a
safe integer), most significant first. -/
def decN (n : Nat) : Units :=
  if h : n < 10 then [48 + n] else decN (n / 10) ++ [48 + n % 10]
termination_by n
decreasing_by omega

/-- The value of a digit string. -/
def val (l : Units) : Nat := l.foldl (fun a u => a * 10 + (u - 48)) 0

theorem decN_digits (n : Nat) : ∀ x ∈ decN n, IsDigit x := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [decN]
    split
    · intro x hx; simp at hx; unfold IsDigit; omega
    · rename_i h
      intro x hx
      rw [List.mem_append] at hx
      rcases hx with hx | hx
      · exact ih (n / 10) (by omega) x hx
      · simp at hx; unfold IsDigit; omega

theorem decN_ne_nil (n : Nat) : decN n ≠ [] := by
  rw [decN]; split <;> simp

theorem val_decN (n : Nat) : val (decN n) = n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [decN]
    split
    · simp [val]
    · rename_i h
      unfold val at ih ⊢
      rw [List.foldl_append, ih (n / 10) (by omega)]
      simp only [List.foldl_cons, List.foldl_nil]
      omega

/-- -- model: `${v}` for an integer `v`. -/
def decZ : Int → Units
  | .ofNat k => decN k
  | .negSucc k => 45 :: decN (k + 1)

theorem takeWhile_digits (ds r ds' r' : Units) (hd : ∀ x ∈ ds, IsDigit x)
    (hr : ∀ x t, r = x :: t → ¬ IsDigit x) (hd' : ∀ x ∈ ds', IsDigit x)
    (hr' : ∀ x t, r' = x :: t → ¬ IsDigit x) (h : ds ++ r = ds' ++ r') : ds = ds' ∧ r = r' := by
  induction ds generalizing ds' with
  | nil =>
    cases ds' with
    | nil => simpa using h
    | cons y ys =>
      exfalso
      simp only [List.nil_append, List.cons_append] at h
      cases r with
      | nil => cases h
      | cons x t => exact hr x t rfl (by simp at h; rw [h.1]; exact hd' y List.mem_cons_self)
  | cons x xs ih =>
    cases ds' with
    | nil =>
      exfalso
      simp only [List.nil_append, List.cons_append] at h
      cases r' with
      | nil => cases h
      | cons y t => exact hr' y t rfl (by simp at h; rw [← h.1]; exact hd x List.mem_cons_self)
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨e1, e2⟩ := h
      subst e1
      obtain ⟨a, b⟩ := ih ys (fun z hz => hd z (List.mem_cons_of_mem _ hz))
        (fun z hz => hd' z (List.mem_cons_of_mem _ hz)) e2
      exact ⟨by rw [a], b⟩

theorem decZ_cases (z : Int) : (∃ n, z = Int.ofNat n ∧ decZ z = decN n) ∨
    (∃ n, z = Int.negSucc n ∧ decZ z = 45 :: decN (n + 1)) := by
  cases z with
  | ofNat n => exact Or.inl ⟨n, rfl, rfl⟩
  | negSucc n => exact Or.inr ⟨n, rfl, rfl⟩

/-- A rest that cannot continue a number: empty, or begins with `,` or `]`. -/
def Dl (r : Units) : Prop := ∀ x t, r = x :: t → x = 44 ∨ x = 93

theorem Dl_nil : Dl [] := fun x t h => by cases h

theorem Dl_nodigit {r : Units} (h : Dl r) : ∀ x t, r = x :: t → ¬ IsDigit x := by
  intro x t e hd; rcases h x t e with h | h <;> (unfold IsDigit at hd; omega)

theorem decZ_prefix (z w : Int) (r r' : Units) (hr : ∀ x t, r = x :: t → ¬ IsDigit x)
    (hr' : ∀ x t, r' = x :: t → ¬ IsDigit x) (h : decZ z ++ r = decZ w ++ r') : z = w ∧ r = r' := by
  rcases decZ_cases z with ⟨n, rfl, e⟩ | ⟨n, rfl, e⟩ <;> rcases decZ_cases w with ⟨m, rfl, e'⟩ | ⟨m, rfl, e'⟩ <;>
    rw [e, e'] at h
  · obtain ⟨a, b⟩ := takeWhile_digits _ _ _ _ (decN_digits n) hr (decN_digits m) hr' h
    have := val_decN n; rw [a, val_decN] at this; subst this; exact ⟨rfl, b⟩
  · exfalso
    obtain ⟨u, t, e1⟩ : ∃ u t, decN n = u :: t := by
      cases hn : decN n with
      | nil => exact absurd hn (decN_ne_nil n)
      | cons u t => exact ⟨u, t, rfl⟩
    rw [e1] at h
    simp only [List.cons_append, List.cons.injEq] at h
    have := decN_digits n u (by rw [e1]; exact List.mem_cons_self)
    unfold IsDigit at this; omega
  · exfalso
    obtain ⟨u, t, e1⟩ : ∃ u t, decN m = u :: t := by
      cases hn : decN m with
      | nil => exact absurd hn (decN_ne_nil m)
      | cons u t => exact ⟨u, t, rfl⟩
    rw [e1] at h
    simp only [List.cons_append, List.cons.injEq] at h
    have := decN_digits m u (by rw [e1]; exact List.mem_cons_self)
    unfold IsDigit at this; omega
  · simp only [List.cons_append, List.cons.injEq, true_and] at h
    obtain ⟨a, b⟩ := takeWhile_digits _ _ _ _ (decN_digits _) hr (decN_digits _) hr' h
    have := val_decN (n + 1); rw [a, val_decN] at this
    exact ⟨by rw [show n = m by omega], b⟩

/-- The values `keyOf` can see, floats left out: the scalars and arrays. -/
inductive KV where
  | big (z : Int) | str (xs : List Char) | bool (b : Bool) | undef | num (z : Int) | null
  | arr (l : List KV)

/- source: runtime/ts/runtime.ts
export function keyOf(v: unknown): string {
  switch (typeof v) {
    case "bigint": return `${v}n`;
    case "string": return JSON.stringify(v);
    case "boolean": return v ? "t" : "f";
    case "undefined": return "u";
    case "number": return `${v}`;
    default:
      if (v === null) return "z";
      if (Array.isArray(v)) return `[${v.map(keyOf).join(",")}]`;
      return `{${Object.keys(v as object).sort().map((k) =>
        `${JSON.stringify(k)}:${keyOf((v as Record<string, unknown>)[k])}`).join(",")}}`;
  }
}
-/
/-- `keyOf` of `runtime/ts/runtime.ts` on `KV`, as the units of the string it returns. -/
def keyU : KV → Units
  | .big z => decZ z ++ [110]
  | .str xs => 34 :: (jbody xs ++ [34])
  | .bool true => [116]
  | .bool false => [102]
  | .undef => [117]
  | .num z => decZ z
  | .null => [122]
  | .arr l => 91 :: (itemsU l ++ [93])
where
  /-- `v.map(keyOf).join(",")` -/
  itemsU : List KV → Units
    | [] => []
    | [x] => keyU x
    | x :: y :: l => keyU x ++ 44 :: itemsU (y :: l)

def cls : KV → Nat
  | .big _ | .num _ => 0 | .str _ => 1 | .bool _ => 2 | .undef => 4
  | .null => 5 | .arr _ => 6

def HdOk (c u : Nat) : Prop :=
  (c = 0 ∧ (IsDigit u ∨ u = 45)) ∨ (c = 1 ∧ u = 34) ∨ (c = 2 ∧ (u = 116 ∨ u = 102)) ∨
  (c = 4 ∧ u = 117) ∨ (c = 5 ∧ u = 122) ∨ (c = 6 ∧ u = 91)

theorem keyU_head (a : KV) : ∃ u t, keyU a = u :: t ∧ HdOk (cls a) u := by
  have dz : ∀ z : Int, ∃ u t, decZ z = u :: t ∧ (IsDigit u ∨ u = 45) := by
    intro z
    rcases decZ_cases z with ⟨n, rfl, e⟩ | ⟨n, rfl, e⟩
    · rw [e]
      cases hn : decN n with
      | nil => exact absurd hn (decN_ne_nil n)
      | cons u t => exact ⟨u, t, rfl, Or.inl (decN_digits n u (by rw [hn]; exact List.mem_cons_self))⟩
    · exact ⟨45, _, e, Or.inr rfl⟩
  cases a with
  | big z =>
    obtain ⟨u, t, e, h⟩ := dz z
    exact ⟨u, t ++ [110], by simp [keyU, e], Or.inl ⟨rfl, h⟩⟩
  | num z =>
    obtain ⟨u, t, e, h⟩ := dz z
    exact ⟨u, t, by simp [keyU, e], Or.inl ⟨rfl, h⟩⟩
  | str xs => exact ⟨34, jbody xs ++ [34], by simp [keyU], by simp [cls, HdOk]⟩
  | bool b =>
    cases b
    · exact ⟨102, [], by simp [keyU], by simp [cls, HdOk]⟩
    · exact ⟨116, [], by simp [keyU], by simp [cls, HdOk]⟩
  | undef => exact ⟨117, [], by simp [keyU], by simp [cls, HdOk]⟩
  | null => exact ⟨122, [], by simp [keyU], by simp [cls, HdOk]⟩
  | arr l => exact ⟨91, keyU.itemsU l ++ [93], by simp [keyU], by simp [cls, HdOk]⟩

theorem cls_eq {a b : KV} {r r' : Units} (h : keyU a ++ r = keyU b ++ r') : cls a = cls b := by
  obtain ⟨u, t, e, hu⟩ := keyU_head a
  obtain ⟨v, t', e', hv⟩ := keyU_head b
  rw [e, e'] at h
  simp only [List.cons_append, List.cons.injEq] at h
  obtain ⟨rfl, -⟩ := h
  unfold HdOk IsDigit at hu hv
  omega

theorem itemsU_cons (x : KV) (l : List KV) :
    keyU.itemsU (x :: l) = keyU x ++ (match l with | [] => [] | _ :: _ => 44 :: keyU.itemsU l) := by
  cases l <;> simp [keyU.itemsU]

theorem itemsU_head (x : KV) (l : List KV) (r : Units) :
    ∃ u t, keyU.itemsU (x :: l) ++ r = u :: t ∧ u ≠ 93 ∧ u ≠ 44 := by
  obtain ⟨u, t, e, hu⟩ := keyU_head x
  refine ⟨u, t ++ (match l with | [] => [] | _ :: _ => 44 :: keyU.itemsU l) ++ r, ?_, ?_, ?_⟩
  · rw [itemsU_cons, e]; simp
  all_goals (unfold HdOk IsDigit at hu; omega)

theorem Dl_cons_ne {r : Units} (h : Dl r) (x t) (e : r = x :: t) : x = 44 ∨ x = 93 := h x t e

theorem prefix_big_big (z w : Int) (r r' : Units) (hr : Dl r) (hr' : Dl r')
    (h : keyU (.big z) ++ r = keyU (.big w) ++ r') : KV.big z = KV.big w ∧ r = r' := by
  simp only [keyU, List.append_assoc, List.singleton_append] at h
  have nd : ∀ r : Units, ∀ x t, 110 :: r = x :: t → ¬ IsDigit x := by
    intro r x t e hd; simp at e; rw [← e.1] at hd; unfold IsDigit at hd; omega
  obtain ⟨a, b⟩ := decZ_prefix z w _ _ (nd r) (nd r') h
  simp only [List.cons.injEq, true_and] at b
  exact ⟨by rw [a], b⟩

theorem prefix_big_num (z w : Int) (r r' : Units) (hr' : Dl r')
    (h : keyU (.big z) ++ r = keyU (.num w) ++ r') : False := by
  simp only [keyU, List.append_assoc, List.singleton_append] at h
  have nd : ∀ r : Units, ∀ x t, 110 :: r = x :: t → ¬ IsDigit x := by
    intro r x t e hd; simp at e; rw [← e.1] at hd; unfold IsDigit at hd; omega
  obtain ⟨-, b⟩ := decZ_prefix z w _ _ (nd r) (Dl_nodigit hr') h
  rcases hr' 110 r b.symm with e | e <;> cases e

theorem prefix_num_num (z w : Int) (r r' : Units) (hr : Dl r) (hr' : Dl r')
    (h : keyU (.num z) ++ r = keyU (.num w) ++ r') : KV.num z = KV.num w ∧ r = r' := by
  simp only [keyU] at h
  obtain ⟨a, b⟩ := decZ_prefix z w _ _ (Dl_nodigit hr) (Dl_nodigit hr') h
  exact ⟨by rw [a], b⟩

mutual
theorem keyU_prefix : ∀ (a b : KV) (r r' : Units), Dl r → Dl r' → keyU a ++ r = keyU b ++ r' →
    a = b ∧ r = r'
  | .big z, b, r, r', hr, hr', h => by
    have hc := cls_eq h
    cases b <;> simp only [cls] at hc <;> try (exfalso; omega)
    · exact prefix_big_big _ _ r r' hr hr' h
    · exact (prefix_big_num _ _ r r' hr' h).elim
  | .num z, b, r, r', hr, hr', h => by
    have hc := cls_eq h
    cases b <;> simp only [cls] at hc <;> try (exfalso; omega)
    · exact (prefix_big_num _ _ r' r hr h.symm).elim
    · exact prefix_num_num _ _ r r' hr hr' h
  | .str xs, b, r, r', hr, hr', h => by
    have hc := cls_eq h
    cases b <;> simp only [cls] at hc <;> try (exfalso; omega)
    · rename_i ys
      simp only [keyU, List.cons_append, List.cons.injEq, true_and, List.append_assoc,
        List.singleton_append] at h
      obtain ⟨a, b⟩ := jbody_prefix xs ys r r' h
      exact ⟨by rw [a], b⟩
  | .bool x, b, r, r', hr, hr', h => by
    have hc := cls_eq h
    cases b <;> simp only [cls] at hc <;> try (exfalso; omega)
    · rename_i y
      cases x <;> cases y <;> simp [keyU] at h ⊢ <;> exact h
  | .undef, b, r, r', hr, hr', h => by
    have hc := cls_eq h
    cases b <;> simp only [cls] at hc <;> try (exfalso; omega)
    · simp [keyU] at h ⊢; exact h
  | .null, b, r, r', hr, hr', h => by
    have hc := cls_eq h
    cases b <;> simp only [cls] at hc <;> try (exfalso; omega)
    · simp [keyU] at h ⊢; exact h
  | .arr l, b, r, r', hr, hr', h => by
    have hc := cls_eq h
    cases b <;> simp only [cls] at hc <;> try (exfalso; omega)
    · rename_i l'
      simp only [keyU, List.cons_append, List.cons.injEq, true_and, List.append_assoc,
        List.singleton_append] at h
      obtain ⟨a, b⟩ := itemsU_prefix l l' r r' h
      exact ⟨by rw [a], b⟩
termination_by a b r r' _ _ _ => sizeOf a
decreasing_by all_goals simp_wf <;> omega
theorem itemsU_prefix : ∀ (l l' : List KV) (r r' : Units),
    keyU.itemsU l ++ 93 :: r = keyU.itemsU l' ++ 93 :: r' → l = l' ∧ r = r'
  | [], [], r, r', h => by
    simp only [keyU.itemsU, List.nil_append, List.cons.injEq, true_and] at h
    exact ⟨rfl, h⟩
  | [], y :: l', r, r', h => by
    exfalso
    obtain ⟨u, t, e, h1, -⟩ := itemsU_head y l' (93 :: r')
    simp only [keyU.itemsU, List.nil_append] at h
    rw [e] at h
    simp at h; exact h1 h.1.symm
  | x :: l, [], r, r', h => by
    exfalso
    obtain ⟨u, t, e, h1, -⟩ := itemsU_head x l (93 :: r)
    simp only [keyU.itemsU, List.nil_append] at h
    rw [e] at h
    simp at h; exact h1 h.1
  | [x], [y], r, r', h => by
    simp only [keyU.itemsU] at h
    have d : ∀ r : Units, Dl (93 :: r) := fun r z t e => by simp at e; exact Or.inr e.1.symm
    obtain ⟨a, b⟩ := keyU_prefix x y _ _ (d r) (d r') h
    simp only [List.cons.injEq, true_and] at b
    exact ⟨by rw [a], b⟩
  | [x], y :: y2 :: l2, r, r', h => by
    exfalso
    simp only [keyU.itemsU, List.append_assoc, List.cons_append] at h
    have d : ∀ r : Units, Dl (93 :: r) := fun r z t e => by simp at e; exact Or.inr e.1.symm
    have d2 : ∀ r : Units, Dl (44 :: r) := fun r z t e => by simp at e; exact Or.inl e.1.symm
    obtain ⟨-, b⟩ := keyU_prefix x y _ _ (d r) (d2 _) h
    simp at b
  | x :: x2 :: l2, [y], r, r', h => by
    exfalso
    simp only [keyU.itemsU, List.append_assoc, List.cons_append] at h
    have d : ∀ r : Units, Dl (93 :: r) := fun r z t e => by simp at e; exact Or.inr e.1.symm
    have d2 : ∀ r : Units, Dl (44 :: r) := fun r z t e => by simp at e; exact Or.inl e.1.symm
    obtain ⟨-, b⟩ := keyU_prefix x y _ _ (d2 _) (d r') h
    simp at b
  | x :: x2 :: l2, y :: y2 :: l2', r, r', h => by
    simp only [keyU.itemsU, List.append_assoc, List.cons_append] at h
    have d2 : ∀ r : Units, Dl (44 :: r) := fun r z t e => by simp at e; exact Or.inl e.1.symm
    obtain ⟨a, b⟩ := keyU_prefix x y _ _ (d2 _) (d2 _) h
    simp only [List.cons.injEq, true_and] at b
    obtain ⟨a2, b2⟩ := itemsU_prefix (x2 :: l2) (y2 :: l2') r r' b
    exact ⟨by rw [a, a2], b2⟩
termination_by l l' r r' _ => sizeOf l
decreasing_by all_goals simp_wf <;> omega
end

/-- `keyOf` is injective on the scalars and arrays (floats and objects left out): equal key
strings come only from equal values. -/
theorem keyU_inj (a b : KV) (h : keyU a = keyU b) : a = b :=
  (keyU_prefix a b [] [] Dl_nil Dl_nil (by simpa using h)).1

end Correctness.Runtime.TSString
