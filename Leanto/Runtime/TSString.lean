set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
/-!
# `runtime/ts/runtime.ts`: strings, code points and comparison equal Lean's (M4, strings)

A JavaScript string is a sequence of UTF-16 code units (ECMA-262, 6.1.4); `Units` is that
sequence, each unit a `Nat` below 2^16. A Lean `String` is a list of `Char`s, and the
generated code holds the string `enc xs` for the Lean string with characters `xs`
(`String.fromCodePoint`/UTF-16 encoding of each code point). Every proof here is about
`enc xs`, so the strings are well formed (no lone surrogate), which the generated code
guarantees: it builds every string from Lean `Char`s, and `ckStr` rejects a lone surrogate at
the boundary (`wellFormed` in the runtime).

Host operations, trusted, each a `-- model:` definition citing ECMA-262:
* `codePointAt A i`: `String.prototype.codePointAt` (CodePointAt, 11.1.4);
* the string iterator (`StringIterator.prototype.next`, 22.1.5.1): the code point at the
  position, then advance by its length in units (`iterNext`);
* `String.fromCodePoint` (`encCP`).

Proved: `strLength` is `String.length`, `charOfNat` is `Char.ofNat`, `charLt` and `charLe` are
`<` and `≤` on `Char`, `stringLt` is `<` on `String`.
-/

namespace Correctness.Runtime.TSString

/-- The UTF-16 code units of a JavaScript string. -/
abbrev Units := List Nat

/-- -- model: `String.fromCodePoint(n)` for a code point `n ≤ 0x10FFFF` (ECMA-262, 22.1.2.2,
UTF16EncodeCodePoint, 11.1.3): one unit below 0x10000, else the surrogate pair. -/
def encCP (n : Nat) : Units :=
  if n < 0x10000 then [n] else [0xD800 + (n - 0x10000) / 0x400, 0xDC00 + (n - 0x10000) % 0x400]

/-- The string of a Lean character list. -/
def enc (xs : List Char) : Units := xs.flatMap fun c => encCP c.val.toNat

/-- -- model: `s.codePointAt(i)` for `i < s.length` (ECMA-262, CodePointAt, 11.1.4): a lead
surrogate followed by a trail surrogate is the pair's code point; any other unit is itself. -/
def codePointAt (A : Units) (i : Nat) : Nat :=
  let x := A[i]!
  let y := A[i + 1]!
  if 0xD800 ≤ x ∧ x ≤ 0xDBFF ∧ i + 1 < A.length ∧ 0xDC00 ≤ y ∧ y ≤ 0xDFFF then
    (x - 0xD800) * 0x400 + (y - 0xDC00) + 0x10000
  else x

/-- -- model: one step of `s[Symbol.iterator]()` (ECMA-262, %StringIteratorPrototype%.next,
22.1.5.1): at the end `done`; otherwise the code point at the position, and the position
advances by that code point's length in units (CodeUnitCount: 2 from 0x10000 up). -/
def iterNext (A : Units) : Option (Nat × Units) :=
  match A with
  | [] => none
  | _ :: _ => let cp := codePointAt A 0; some (cp, A.drop (if 0xFFFF < cp then 2 else 1))

theorem iterNext_snd_length (A : Units) (cp : Nat) (R : Units) (h : iterNext A = some (cp, R)) :
    R.length < A.length := by
  cases A with
  | nil => simp [iterNext] at h
  | cons a t =>
    simp only [iterNext, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    split <;> simp
    · cases t <;> simp
      omega

/-- The code points the iterator yields, in order. -/
def decodeCP (A : Units) : List Nat :=
  match h : iterNext A with
  | none => []
  | some (cp, R) => cp :: decodeCP R
termination_by A.length
decreasing_by exact iterNext_snd_length A cp R h

theorem char_valid (c : Char) : c.val.toNat < 0xD800 ∨ (0xDFFF < c.val.toNat ∧ c.val.toNat < 0x110000) := by
  have h := c.valid
  rcases h with h | h
  · left; exact h
  · right; exact h

theorem codePointAt_encCP (c : Char) (R : Units) :
    codePointAt (encCP c.val.toNat ++ R) 0 = c.val.toNat := by
  have hv := char_valid c
  generalize c.val.toNat = n at hv ⊢
  unfold encCP
  by_cases h : n < 0x10000
  · simp only [h, if_true, List.singleton_append]
    unfold codePointAt
    simp
    omega
  · simp only [h, if_false]
    unfold codePointAt
    simp
    split <;> omega

theorem decodeCP_nil : decodeCP [] = [] := by
  rw [decodeCP]; simp [iterNext]

theorem decodeCP_of_iterNext (A cp R) (h : iterNext A = some (cp, R)) :
    decodeCP A = cp :: decodeCP R := by
  rw [decodeCP]
  split
  · rename_i h'; rw [h] at h'; cases h'
  · rename_i cp' R' h'; rw [h] at h'; cases h'; rfl

theorem iterNext_encCP (c : Char) (B : Units) :
    iterNext (encCP c.val.toNat ++ B) = some (c.val.toNat, B) := by
  have hv := char_valid c
  have hc := codePointAt_encCP c B
  generalize c.val.toNat = n at hv hc ⊢
  by_cases h : n < 0x10000
  · simp only [encCP, h, if_true, List.singleton_append] at hc ⊢
    simp only [iterNext]
    simp only [hc]
    simp [show ¬ (0xFFFF < n) by omega]
  · simp only [encCP, h, if_false] at hc ⊢
    simp only [iterNext, List.cons_append, List.nil_append]
    simp only [List.cons_append, List.nil_append] at hc
    simp only [hc]
    simp [show 0xFFFF < n by omega]

theorem decodeCP_enc (xs : List Char) (R : Units) :
    decodeCP (enc xs ++ R) = xs.map (fun c => c.val.toNat) ++ decodeCP R := by
  induction xs with
  | nil => simp [enc]
  | cons c cs ih =>
    have e : enc (c :: cs) ++ R = encCP c.val.toNat ++ (enc cs ++ R) := by
      simp [enc, List.append_assoc]
    rw [e, decodeCP_of_iterNext _ _ _ (iterNext_encCP c _), ih]
    simp

/-! ## `strLength` -/

/- source: runtime/ts/runtime.ts
export function strLength(s: string): bigint {
  let n = 0n;
  const it = s[Symbol.iterator]();
  while (!it.next().done) n++;
  return n;
}
-/
/-- The `while` loop: `n` counts the steps the iterator takes before it is done. -/
def strLengthLoop (A : Units) (n : Nat) : Nat :=
  match h : iterNext A with
  | none => n
  | some (_, R) => strLengthLoop R (n + 1)
termination_by A.length
decreasing_by exact iterNext_snd_length A _ R h

def strLength (A : Units) : Nat := strLengthLoop A 0

theorem strLengthLoop_eq (A : Units) : ∀ n, strLengthLoop A n = n + (decodeCP A).length := by
  induction A using decodeCP.induct with
  | case1 A h =>
    intro n
    rw [strLengthLoop, decodeCP]
    split
    · simp
    · rename_i h'; rw [h] at h'; cases h'
  | case2 A cp R h ih =>
    intro n
    rw [strLengthLoop, decodeCP]
    split
    · rename_i h'; rw [h] at h'; cases h'
    · rename_i cp' R' h'
      rw [h] at h'; cases h'
      rw [ih]; simp; omega

/-- `String.length` counts code points: the runtime's `strLength` of the string is the length
of the character list. -/
theorem strLength_correct (xs : List Char) :
    strLength (enc xs) = (String.ofList xs).length := by
  unfold strLength
  rw [strLengthLoop_eq]
  have := decodeCP_enc xs []
  rw [List.append_nil, decodeCP_nil, List.append_nil] at this
  rw [this]
  simp

/-! ## `charOfNat`, `charLt`, `charLe` -/

/- source: runtime/ts/runtime.ts
export function charOfNat(n: bigint): string {
  return (n < 0xD800n || (0xDFFFn < n && n <= 0x10FFFFn)) ? String.fromCodePoint(Number(n)) : "\0";
}
-/
def charOfNat (n : Nat) : Units :=
  if n < 0xD800 ∨ (0xDFFF < n ∧ n ≤ 0x10FFFF) then encCP n else [0]

theorem ofNat_val_valid (n : Nat) (hv : n.isValidChar) : (Char.ofNat n).val.toNat = n := by
  unfold Char.ofNat
  rw [dif_pos hv]
  rfl

theorem ofNat_val_invalid (n : Nat) (hv : ¬ n.isValidChar) : (Char.ofNat n).val.toNat = 0 := by
  unfold Char.ofNat
  rw [dif_neg hv]
  rfl

theorem charOfNat_correct (n : Nat) : charOfNat n = enc [Char.ofNat n] := by
  unfold charOfNat enc
  by_cases h : n < 0xD800 ∨ (0xDFFF < n ∧ n ≤ 0x10FFFF)
  · rw [if_pos h]
    have hv : n.isValidChar := by unfold Nat.isValidChar; omega
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [ofNat_val_valid n hv]
  · rw [if_neg h]
    have hv : ¬ n.isValidChar := by unfold Nat.isValidChar; omega
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [ofNat_val_invalid n hv]
    simp [encCP]

/- source: runtime/ts/runtime.ts
export function charLt(a: string, b: string): boolean {
  return a.codePointAt(0)! < b.codePointAt(0)!;
}
-/
def charLt (a b : Units) : Bool := decide (codePointAt a 0 < codePointAt b 0)

/- source: runtime/ts/runtime.ts
export function charLe(a: string, b: string): boolean {
  return a.codePointAt(0)! <= b.codePointAt(0)!;
}
-/
def charLe (a b : Units) : Bool := decide (codePointAt a 0 ≤ codePointAt b 0)

theorem charLt_correct (x y : Char) : charLt (enc [x]) (enc [y]) = decide (x < y) := by
  unfold charLt
  have h1 := codePointAt_encCP x []
  have h2 := codePointAt_encCP y []
  simp only [List.append_nil] at h1 h2
  simp only [enc, List.flatMap_cons, List.flatMap_nil, List.append_nil, h1, h2]
  simp [Char.lt_def, UInt32.lt_iff_toNat_lt]

theorem charLe_correct (x y : Char) : charLe (enc [x]) (enc [y]) = decide (x ≤ y) := by
  unfold charLe
  have h1 := codePointAt_encCP x []
  have h2 := codePointAt_encCP y []
  simp only [List.append_nil] at h1 h2
  simp only [enc, List.flatMap_cons, List.flatMap_nil, List.append_nil, h1, h2]
  simp [Char.le_def, UInt32.le_iff_toNat_le]

/-! ## `stringLt` -/

/- source: runtime/ts/runtime.ts
export function stringLt(a: string, b: string): boolean {
  let i = 0;
  let j = 0;
  while (i < a.length && j < b.length) {
    const x = a.codePointAt(i)!;
    const y = b.codePointAt(j)!;
    if (x !== y) return x < y;
    i += x > 0xffff ? 2 : 1;
    j += y > 0xffff ? 2 : 1;
  }
  return i >= a.length && j < b.length;
}
-/
/-- The `while` loop with its variables `i` and `j`; the `return` inside is the result. -/
def stringLtLoop (a b : Units) (i j : Nat) : Bool :=
  if h : i < a.length ∧ j < b.length then
    let x := codePointAt a i
    let y := codePointAt b j
    if x ≠ y then decide (x < y)
    else stringLtLoop a b (i + (if 0xFFFF < x then 2 else 1)) (j + (if 0xFFFF < y then 2 else 1))
  else decide (i ≥ a.length ∧ j < b.length)
termination_by (a.length - i) + (b.length - j)
decreasing_by
  all_goals (obtain ⟨h1, h2⟩ := h)
  all_goals split <;> split <;> omega

def stringLt (a b : Units) : Bool := stringLtLoop a b 0 0

theorem codePointAt_append (P L : Units) :
    codePointAt (P ++ L) P.length = codePointAt L 0 := by
  have h0 : (P ++ L)[P.length]? = L[0]? := by
    simpa using List.getElem?_append_right (l₁ := P) (l₂ := L) (i := P.length) (Nat.le_refl _)
  have h1 : (P ++ L)[P.length + 1]? = L[1]? := by
    have := List.getElem?_append_right (l₁ := P) (l₂ := L) (i := P.length + 1) (by omega)
    simpa [Nat.add_sub_cancel_left] using this
  unfold codePointAt
  simp [h0, h1]

theorem enc_length_pos (c : Char) (cs : List Char) : 0 < (enc (c :: cs)).length := by
  have : encCP c.val.toNat ≠ [] := by unfold encCP; split <;> simp
  have h2 : (enc (c :: cs)) = encCP c.val.toNat ++ enc cs := by simp [enc]
  rw [h2]
  have := List.length_pos_iff.mpr this
  simp only [List.length_append]; omega

theorem enc_nil_eq : enc [] = [] := rfl

theorem encCP_length (n : Nat) : (encCP n).length = if 0xFFFF < n then 2 else 1 := by
  unfold encCP
  split <;> split <;> simp_all <;> omega

theorem enc_cons (c : Char) (cs : List Char) : enc (c :: cs) = encCP c.val.toNat ++ enc cs := by
  simp [enc]

theorem char_eq_of_toNat (x y : Char) (h : x.val.toNat = y.val.toNat) : x = y := by
  apply Char.ext
  exact UInt32.toNat_inj.mp h

theorem stringLtLoop_eq (xs : List Char) : ∀ (ys : List Char) (P Q : Units),
    stringLtLoop (P ++ enc xs) (Q ++ enc ys) P.length Q.length = decide (xs < ys) := by
  induction xs with
  | nil =>
    intro ys P Q
    rw [stringLtLoop, dif_neg (by simp [enc])]
    cases ys with
    | nil => simp [enc]
    | cons y ys =>
      have := enc_length_pos y ys
      simp only [enc_nil_eq] at *
      simp [List.nil_lt_cons]
      omega
  | cons x xs ih =>
    intro ys P Q
    cases ys with
    | nil =>
      rw [stringLtLoop, dif_neg (by simp [enc])]
      simp [enc]
    | cons y ys =>
      have hA := enc_length_pos x xs
      have hB := enc_length_pos y ys
      rw [stringLtLoop, dif_pos (by simp only [List.length_append]; omega)]
      have eA : P ++ enc (x :: xs) = P ++ (encCP x.val.toNat ++ enc xs) := by rw [enc_cons]
      have eB : Q ++ enc (y :: ys) = Q ++ (encCP y.val.toNat ++ enc ys) := by rw [enc_cons]
      simp only [eA, eB, codePointAt_append, codePointAt_encCP]
      by_cases hxy : x.val.toNat = y.val.toNat
      · have hx : x = y := char_eq_of_toNat x y hxy
        subst hx
        simp only [ne_eq, not_true_eq_false, if_false]
        have := ih ys (P ++ encCP x.val.toNat) (Q ++ encCP x.val.toNat)
        simp only [List.append_assoc, List.length_append, encCP_length] at this ⊢
        rw [this]
        simp [List.cons_lt_cons_iff]
      · have hne : x ≠ y := fun h => hxy (by rw [h])
        simp only [ne_eq, hxy, not_false_eq_true, if_true]
        simp only [decide_eq_decide]
        rw [List.cons_lt_cons_iff]
        have : ¬ (x = y ∧ xs < ys) := fun h => hne h.1
        simp only [this, or_false]
        simp [Char.lt_def, UInt32.lt_iff_toNat_lt]

theorem stringLt_correct (xs ys : List Char) :
    stringLt (enc xs) (enc ys) = decide (String.ofList xs < String.ofList ys) := by
  have := stringLtLoop_eq xs ys [] []
  simp only [List.nil_append, List.length_nil] at this
  unfold stringLt
  rw [this, decide_eq_decide]
  have h := String.lt_iff (s := String.ofList xs) (t := String.ofList ys)
  simpa using h.symm

end Correctness.Runtime.TSString
