import Correctness.Validate.Align
/-!
# Hint lemmas for translation validation (proofs-0.8 M2)

Lemmas the tactics of `Leanto/Validate.lean` may use as simp lemmas when this
module is in the environment `gen --validate` elaborates in (it imports this
module when it finds it; a host project does not have it, and gets the tactics
without these lemmas, so the functions that need them are tested only).

Each is proved here, with no assumption beyond Lean's own definitions.

* `int_neg_eq`, `int_sub_eq`, `negSucc_eq`: the printer writes `Int.neg` and
  `Int.sub` as the functions Lower/Prims.lean maps the primitives to, and a
  `Int.negSucc` pattern is a negation; these rewrite them to the operators
  `omega` reads (`Fixtures.Regress.payload`).
* `foldl_acc_add`: a `List.foldl` with `+` and an accumulator is the sum of the
  list plus the accumulator (the shape of a list loop with a `Nat` accumulator).
* `char_le_iff`, `char_lt_iff`, `string_toListImpl` (the normal-form rungs,
  `Leanto.Validate.normalLemmas`): a `Char` comparison is one of code points,
  which `Char.toNat` of a literal reduces to a number; `char_mk_eq_ofNat`,
  `char_ofNat_val`: a `Char` built from its code point (`Char.toUpper`) is
  `Char.ofNat` of it, as lowering writes it, and a literal's code point is a
  number (its validity is decided by `Nat.isValidChar`); `beq_mk_decide`,
  `list_beq_eq`: the equality lowering builds from `=` is the instance Lean
  derives from `DecidableEq`, and `List.beq` is `==` on lists; `String.toListImpl` is
  `String.toList` (Lean's `csimp` lemma, turned to rewrite towards the source).
* `forIn_array_foldl`: a `for` loop over an `Array` that only yields an
  accumulator is `Array.foldl`. This is the shape of `Fixtures.ArrayLoops.sumArr`,
  whose plain IR is an index loop. The printer does not transcribe arrays or
  loops yet (proposals/proofs-0.8.md, M2), so no function uses this lemma today.
-/

universe u

namespace Correctness.Validate.Hints

theorem int_neg_eq (a : Int) : Int.neg a = -a := rfl

theorem int_sub_eq (a b : Int) : Int.sub a b = a - b := rfl

theorem negSucc_eq (n : Nat) : Int.negSucc n = -((n : Int) + 1) := by omega

theorem foldl_acc_add : ∀ (xs : List Nat) (acc : Nat),
    xs.foldl (· + ·) acc = acc + xs.foldl (· + ·) 0 := by
  intro xs
  induction xs with
  | nil => intro acc; simp
  | cons x xs ih =>
    intro acc
    show List.foldl (· + ·) (acc + x) xs = acc + List.foldl (· + ·) (0 + x) xs
    rw [ih (acc + x), ih (0 + x)]
    omega

theorem char_le_iff (a b : Char) : a ≤ b ↔ a.toNat ≤ b.toNat := Iff.rfl

theorem char_lt_iff (a b : Char) : a < b ↔ a.toNat < b.toNat := Iff.rfl

theorem char_mk_eq_ofNat (v : UInt32) (h : v.isValidChar) : Char.mk v h = Char.ofNat v.toNat := by
  rw [← Char.toNat_mk (h := h), Char.ofNat_toNat]

theorem char_ofNat_val (n : Nat) (h : n.isValidChar) : (Char.ofNat n).val = UInt32.ofNat n := by
  simp only [Char.ofNat, Char.ofNatAux, h, dite_true]
  apply UInt32.toNat_inj.mp
  have : n < 4294967296 := by unfold Nat.isValidChar at h; omega
  simp [UInt32.toNat_ofNatLT, Nat.mod_eq_of_lt this]

theorem beq_mk_decide {α : Type} [DecidableEq α] :
    (BEq.mk fun a b : α => decide (a = b)) = instBEqOfDecidableEq := rfl

theorem list_beq_eq {α : Type} [BEq α] (a b : List α) : List.beq a b = (a == b) := rfl

theorem string_toListImpl (s : String) : String.toListImpl s = s.toList :=
  String.toList_eq_toListImpl ▸ rfl

theorem forIn_array_foldl {α β : Type} (f : β → α → β) (xs : Array α) (init : β) :
    Id.run (forIn xs init (fun x r => pure (ForInStep.yield (f r x)))) = xs.foldl f init := by
  simp

/-- The transcription's `xs[i]?` on an Array: a bound test, then the checked
index (the plain IR has no optional index); simp's normal form is `xs[i]?`. -/
theorem array_dite_getElem? {α : Type u} (xs : Array α) (i : Nat) :
    (if h : i < xs.size then some xs[i] else none) = xs[i]? := by
  simp [getElem?_def]

/-- `array_dite_getElem?` on a List. -/
theorem list_dite_getElem? {α : Type u} (xs : List α) (i : Nat) :
    (if h : i < xs.length then some xs[i] else none) = xs[i]? := by
  simp [getElem?_def]

/-- `==` on arrays of a type with decidable equality, as the transcription
prints it (lowering inlines the instance: `Array.isEqv` of `decide (a = b)`),
in simp's normal form, `decide (xs = ys)`. -/
theorem array_isEqv_decide {α : Type u} [DecidableEq α] (xs ys : Array α) :
    xs.isEqv ys (fun a b => decide (a = b)) = decide (xs = ys) := by
  show (xs == ys) = _
  exact Bool.beq_eq_decide_eq xs ys

/-- `==` on arrays is `Array.isEqv` of the elements' `==` (the instance's
definition), as the transcription prints it for an element type with a
derived `BEq` and no decidable equality. -/
theorem array_beq_isEqv {α : Type u} [BEq α] (xs ys : Array α) :
    (xs == ys) = xs.isEqv ys (fun a b => a == b) := rfl

/-- The transcription's `Nat.min` and `Nat.max` (the primitives' functions)
are the source's `min` and `max`. -/
theorem nat_min_eq (a b : Nat) : Nat.min a b = min a b := rfl

theorem nat_max_eq (a b : Nat) : Nat.max a b = max a b := rfl

/-- The transcription's `get!Internal` (the function `list_get_bang`
stands for) is the source's `xs[i]!`. -/
theorem array_get!Internal {α : Type u} [Inhabited α] (xs : Array α) (i : Nat) :
    xs.get!Internal i = xs[i]! := rfl

theorem list_get!Internal {α : Type u} [Inhabited α] (xs : List α) (i : Nat) :
    xs.get!Internal i = xs[i]! := rfl

/-- A string interpolation's pieces: `toString` of a `String` is itself, and
the transcription's `String.append` is the source's `++`. -/
theorem string_toString (s : String) : toString s = s := rfl

theorem string_append_eq (a b : String) : a.append b = a ++ b := rfl

/-- One step of a loop that `G` continues: `done` ends it, `yield` goes on at `i + 1`. -/
def loopNext {β : Type u} (G : Nat → β → β) (i : Nat) : ForInStep β → β
  | .done c => c
  | .yield c => G (i + 1) c

@[simp] theorem loopNext_done {β : Type u} (G : Nat → β → β) (i : Nat) (c : β) :
    loopNext G i (.done c) = c := rfl
@[simp] theorem loopNext_yield {β : Type u} (G : Nat → β → β) (i : Nat) (c : β) :
    loopNext G i (.yield c) = G (i + 1) c := rfl

/-- A `for h : i in [start:stop]` loop of `Id` (step 1) is `G start b` when `G`
ends at `stop` and otherwise is the loop body followed by `G (i + 1)` on a
`yield`. The transcription prints such a loop as `f.loopv1_ir`, its `G`. -/
theorem forIn'_range {β : Type u} (start stop : Nat) (b : β)
    (F : (i : Nat) → i ∈ [start:stop] → β → Id (ForInStep β)) (G : Nat → β → β)
    (hstop : ∀ i b, stop ≤ i → G i b = b)
    (hstep : ∀ i b (h : i ∈ [start:stop]),
      G i b = loopNext G i (F i h b).run) :
    forIn' [start:stop] b F = G start b := by
  have mem : ∀ a, start ≤ a → a < stop → a ∈ [start:stop] := fun a h1 h2 =>
    ⟨h1, h2, Nat.mod_one _⟩
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
  simp only [Std.Legacy.Range.size]
  suffices ∀ n i b, (hi : start ≤ i) → (he : i + n = stop) →
      ∀ (F' : (a : Nat) → a ∈ List.range' i n 1 → β → Id (ForInStep β)),
      (∀ a h b, F' a h b = F a (mem a (by simp [List.mem_range'_1] at h; omega)
        (by simp [List.mem_range'_1] at h; omega)) b) →
      forIn' (List.range' i n 1) b F' = G i b by
    by_cases hs : start ≤ stop
    · exact this _ _ _ (Nat.le_refl _) (by omega) _ (fun _ _ _ => rfl)
    · have : stop - start = 0 := by omega
      simp only [Nat.add_sub_cancel, Nat.div_one, this, List.range'_zero, List.forIn'_nil]
      exact (hstop _ _ (by omega)).symm
  intro n
  induction n with
  | zero =>
    intro i b _ h _ _
    simp only [List.range'_zero, List.forIn'_nil]
    exact (hstop _ _ (by omega)).symm
  | succ n ih =>
    intro i b hi h F' hF
    rw [hstep i b (mem i hi (by omega))]
    simp only [List.range'_succ, List.forIn'_cons, hF]
    simp only [Id.run, loopNext]
    split <;> rename_i heq
    · simp only [heq]; rfl
    · simp only [heq]
      exact ih (i + 1) _ (by omega) (by omega) _ (fun a h b => rfl)

/-- `forIn'_range` for `for i in [start:stop]`, whose body has no membership proof. -/
theorem forIn_range {β : Type u} (start stop : Nat) (b : β)
    (F : Nat → β → Id (ForInStep β)) (G : Nat → β → β)
    (hstop : ∀ i b, stop ≤ i → G i b = b)
    (hstep : ∀ i b, i ∈ [start:stop] → G i b = loopNext G i (F i b).run) :
    forIn [start:stop] b F = G start b :=
  forIn'_range start stop b (fun i _ b => F i b) G hstop hstep

end Correctness.Validate.Hints

/-- info: 'Correctness.Validate.Hints.int_neg_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms Correctness.Validate.Hints.int_neg_eq

/-- info: 'Correctness.Validate.Hints.foldl_acc_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Correctness.Validate.Hints.foldl_acc_add

/-- info: 'Correctness.Validate.Hints.forIn_array_foldl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Correctness.Validate.Hints.forIn_array_foldl

/-- info: 'Correctness.Validate.Hints.int_sub_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms Correctness.Validate.Hints.int_sub_eq

/-- info: 'Correctness.Validate.Hints.negSucc_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Correctness.Validate.Hints.negSucc_eq

/-- info: 'Correctness.Validate.Hints.char_le_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms Correctness.Validate.Hints.char_le_iff

/-- info: 'Correctness.Validate.Hints.char_lt_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms Correctness.Validate.Hints.char_lt_iff

/-- info: 'Correctness.Validate.Hints.forIn_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Correctness.Validate.Hints.forIn_range
