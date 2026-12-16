import Correctness.Eval.TypingEval

/-!
# What a typed value is (part (c) of the typing invariant)

The facts each backend's link 4 reads off `HasTy`, one lemma per family: a
fixed width's range (`uint_range`, `sint_range`), the 53-bit bounds of
`Nat53`/`Int53` (`n53_bound`, `i53_bound`), the kind of a value of a scalar,
list, array, option, pair or function type, and a map's keys (`map_keys`).
With `evalCall_hasTy`/`evalExpr_hasTy` they hold of every result, and with
`evalOperands_argTy` of every primitive's operands (`argTy_uint`, ...: an
operand of a fixed width is in range or a numeral).
-/

namespace Correctness.Eval.Typing

open Leanto.IR Leanto.IR.Eval Leanto.IR.Typing

variable {E : Typing.Env} {v : Val}

/-! ## Widths -/

theorem uint_range {b : Nat} (h : HasTy E v (.uint b)) :
    ∃ n, v = .uint b n ∧ isWidth b = true ∧ n < 2 ^ b := by
  cases h with
  | uint _ n hb hn => exact ⟨n, rfl, hb, hn⟩

theorem sint_range {b : Nat} (h : HasTy E v (.sint b)) :
    ∃ i, v = .sint b i ∧ isWidth b = true ∧ -(2 ^ (b - 1) : Int) ≤ i ∧ i < 2 ^ (b - 1) := by
  cases h with
  | sint _ i hb hi => exact ⟨i, rfl, hb, hi.1, hi.2⟩

/-- A width is one of 8, 16, 32, 64. -/
theorem isWidth_cases {b : Nat} (h : isWidth b = true) : b = 8 ∨ b = 16 ∨ b = 32 ∨ b = 64 := by
  unfold isWidth at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  omega

/-- An operand of a fixed width's type: a value in range, or a numeral the
primitive takes at its width. -/
theorem argTy_uint {op : Prim} {b : Nat} (h : ArgTy E op (.uint b) v) :
    (∃ n, v = .uint b n ∧ isWidth b = true ∧ n < 2 ^ b) ∨ (∃ n, v = .nat n) := by
  rcases h with h | ⟨n, rfl, _⟩
  · exact .inl (uint_range h)
  · exact .inr ⟨n, rfl⟩

theorem argTy_sint {op : Prim} {b : Nat} (h : ArgTy E op (.sint b) v) :
    (∃ i, v = .sint b i ∧ isWidth b = true ∧ -(2 ^ (b - 1) : Int) ≤ i ∧ i < 2 ^ (b - 1)) ∨
      (∃ n, v = .nat n) := by
  rcases h with h | ⟨n, rfl, _⟩
  · exact .inl (sint_range h)
  · exact .inr ⟨n, rfl⟩

/-- An operand of any other type is a value of it. -/
theorem argTy_hasTy {op : Prim} {t : Ty} (h : ArgTy E op t v) (hu : ∀ b, t ≠ .uint b)
    (hs : ∀ b, t ≠ .sint b) : HasTy E v t := by
  rcases h with h | ⟨n, rfl, ⟨b, _, _, rfl⟩ | ⟨b, _, _, rfl⟩⟩
  · exact h
  · exact absurd rfl (hu b)
  · exact absurd rfl (hs b)

/-! ## 53-bit numbers -/

theorem n53_bound (h : HasTy E v (.bounded false)) : ∃ n, v = .nat n ∧ n ≤ Leanto.max53 := by
  cases h with
  | n53 n hn => exact ⟨n, rfl, hn⟩

theorem i53_bound (h : HasTy E v (.bounded true)) : ∃ i, v = .int i ∧ i.natAbs ≤ Leanto.max53 := by
  cases h with
  | i53 i hi => exact ⟨i, rfl, hi⟩

/-! ## Kinds -/

theorem nat_kind (h : HasTy E v .nat) : ∃ n, v = .nat n := by cases h; exact ⟨_, rfl⟩
theorem index_kind (h : HasTy E v .index) : ∃ n, v = .nat n := by cases h; exact ⟨_, rfl⟩
theorem int_kind (h : HasTy E v .int) : ∃ i, v = .int i := by cases h; exact ⟨_, rfl⟩
theorem bool_kind (h : HasTy E v .bool) : ∃ b, v = .bool b := by cases h; exact ⟨_, rfl⟩
theorem string_kind (h : HasTy E v .string) : ∃ s, v = .str s := by cases h; exact ⟨_, rfl⟩
theorem char_kind (h : HasTy E v .char) : ∃ c, v = .char c := by cases h; exact ⟨_, rfl⟩
theorem float_kind (h : HasTy E v .float) : ∃ x, v = .float x := by cases h; exact ⟨_, rfl⟩
theorem unit_kind (h : HasTy E v .unit) : v = .unit := by cases h; rfl

theorem list_kind {t : Ty} (h : HasTy E v (.list t)) : ∃ xs, v = .list xs ∧ ∀ x ∈ xs, HasTy E x t := by
  cases h with
  | list hx => exact ⟨_, rfl, hx⟩

theorem array_kind {t : Ty} (h : HasTy E v (.array t)) :
    ∃ xs : Array Val, v = .array xs ∧ ∀ x ∈ xs.toList, HasTy E x t := by
  cases h with
  | array hx => exact ⟨_, rfl, hx⟩

theorem option_kind {t : Ty} (h : HasTy E v (.option t)) :
    v = .opt none ∨ ∃ x, v = .opt (some x) ∧ HasTy E x t := by
  cases h with
  | none => exact .inl rfl
  | some hx => exact .inr ⟨_, rfl, hx⟩

theorem prod_kind {a b : Ty} (h : HasTy E v (.prod a b)) :
    ∃ x y, v = .prod x y ∧ HasTy E x a ∧ HasTy E y b := by
  cases h with
  | prod hx hy => exact ⟨_, _, rfl, hx, hy⟩

theorem except_kind {e a : Ty} (h : HasTy E v (.except e a)) :
    (∃ x, v = .exc (.error x) ∧ HasTy E x e) ∨ (∃ x, v = .exc (.ok x) ∧ HasTy E x a) := by
  cases h with
  | error hx => exact .inl ⟨_, rfl, hx⟩
  | ok hx => exact .inr ⟨_, rfl, hx⟩

theorem fn_kind {ts : List Ty} {r : Ty} (h : HasTy E v (.fn ts r)) :
    ∃ ps r' body env, v = .fn ps r' body env := by
  cases h with
  | fn => exact ⟨_, _, _, _, rfl⟩

theorem named_kind {n : Lean.Name} {as : List Ty} (h : HasTy E v (.named n as)) :
    ∃ c fs decl, v = .rec_ n c fs ∧ ctorFields E (.named n as) c = some decl ∧
      ∀ f w t, fs.lookup f = some w → decl.lookup f = some t → HasTy E w t := by
  cases h with
  | rec_ hc _ hfs => exact ⟨_, _, _, rfl, hc, hfs⟩

/-! ## Maps -/

/-- A map value of a map type: well formed, every key of the key type and
every value of the value type. -/
theorem map_keys {k t : Ty} (h : HasTy E v (.map k t)) :
    ∃ m : Std.HashMap.Raw Key Val, v = .map m ∧ m.WF ∧ (∀ p ∈ m.toList, HasTy E p.1.toVal k) ∧
      ∀ p ∈ m.toList, HasTy E p.2 t := by
  cases h with
  | map hw hk hv => exact ⟨_, rfl, hw, hk, hv⟩

/-- A key of a map's key type, looked up in a map of that type: `mapKeyIn`
leaves both as they are (keys are already normalized). -/
theorem map_key_lookup {k t : Ty} {m : Std.HashMap.Raw Key Val} {key : Key} (ht : keyTy k = true)
    (hm : HasTy E (.map m) (.map k t)) (hk : HasTy E key.toVal k) : mapKeyIn m key = (m, key) := by
  obtain ⟨m', he, hw, hks, _⟩ := map_keys hm
  cases he
  exact mapKeyIn_typed hw ht hks hk

end Correctness.Eval.Typing
