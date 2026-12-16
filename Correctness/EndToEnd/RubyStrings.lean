import Correctness.EndToEnd.RubySeqs
import Leanto.Backend.Ruby

/-!
# Ruby links: characters, strings and enums (`char_le`, `char_of_nat`, `string_lt`,
`string_to_list`, `string_of_list`, `string_intercalate`, `enum_eq`)

Generated code's strings are UTF-8 and a `Char` is a string of its one code point
(RubyModels.lean), so a Ruby string is its characters, Lean's `String`. The
operators are modelled by `-- model:` clauses citing the Ruby docs and RFC 3629;
the runtime functions are quoted from runtime/rb/lib/leanto/runtime.rb.
-/

namespace Correctness.EndToEnd

open Leanto.IR Leanto.IR.Eval Leanto.EndToEnd Correctness.Eval
open Correctness.Runtime.Ruby

-- model: `String#<` and `#<=` compare the strings' bytes lexicographically (Ruby docs,
-- String#<=>, Comparable); on UTF-8 strings that is the lexicographic order of their
-- code points (RFC 3629, section 1: "the byte-value lexicographic sorting order of
-- UTF-8 strings is the same as if ordered by character numbers"), which is Lean's
-- order on `String` and, for one-character strings, on `Char`.
def rbStrLt (a b : String) : Bool := decide (a < b)
def rbCharLe (a b : Char) : Bool := decide (a ≤ b)

-- model: `n.chr(Encoding::UTF_8)`, for a Unicode scalar value `n` (not a surrogate, at
-- most U+10FFFF), is the one-character string of code point `n` (Ruby docs,
-- Integer#chr); `"\0"` is the one-character string of code point 0.
def rbChr (n : Nat) : Char := Char.ofNat n
def rbNul : Char := Char.ofNat 0

/- source: runtime/rb/lib/leanto/runtime.rb
    def char_of_nat(n) = n < 0xD800 || (n > 0xDFFF && n <= 0x10FFFF) ? n.chr(Encoding::UTF_8) : "\0"
-/
def rbCharOfNat (n : Nat) : Char :=
  if n < 0xD800 ∨ (n > 0xDFFF ∧ n ≤ 0x10FFFF) then rbChr n else rbNul

-- model: `s.chars` is the array of the one-character strings of `s`, in order (Ruby
-- docs, String#chars): its characters.
def rbChars (s : String) : List Char := s.toList

/- source: runtime/rb/lib/leanto/runtime.rb
    def string_of_list(xs)
      return xs.join if xs.is_a?(Array)
      s = +""
      while xs
        s << xs.head
        xs = xs.tail
      end
      s
    end
-/
-- model: `xs.join` (no separator) concatenates the elements' strings in order, and
-- `s << c` appends the string `c` to `s` (Ruby docs, Array#join, String#<<); `+""` is a
-- new empty string. The elements are characters wherever the evaluator's run returns
-- (the IR's `charOf` of each, which fails on any other value).
def rbAppendLoop : String → List Val → EvalM String
  | s, [] => pure s
  | s, x :: xs => do let c ← charOf x; rbAppendLoop (s.push c) xs

def rbStringOfList : RSeq → EvalM String
  | .arr xs => rbAppendLoop "" xs
  | .chain xs => rbAppendLoop "" xs

/- source: runtime/rb/lib/leanto/runtime.rb
    def seq_a(xs) = xs.is_a?(Array) ? xs : array_of_list(xs)
-/
-- model: `xs.join(sep)` on an array of strings is them, in order, with `sep` between
-- consecutive ones (Ruby docs, Array#join): Lean's `String.intercalate`. The elements
-- are strings wherever the evaluator's run returns (the IR's `strOf` of each).
def rbJoinSep (sep : String) (xs : List Val) : EvalM String := do
  return String.intercalate sep (← xs.mapM strOf)

/-- `Rt.seq_a(xs).join(sep)`, the spelling of `string_intercalate`. -/
def rbIntercalate (sep : String) (q : RSeq) : EvalM String := rbJoinSep sep (rbSeqA q)

/-! ## The links -/

def RLCharLe : Prop :=
  ∀ (a b : Char) v, RRan .char_le [.char a, .char b] v → v = .bool (rbCharLe a b)

def RLStringLt : Prop :=
  ∀ (a b : String) v, RRan .string_lt [.str a, .str b] v → v = .bool (rbStrLt a b)

def RLCharOfNat : Prop :=
  ∀ (n : Nat) v, RRan .char_of_nat [.nat n] v → v = .char (rbCharOfNat n)

def RLStringToList : Prop :=
  ∀ (t : String) v, RRan .string_to_list [.str t] v → v = .list (rbListOfArray ((rbChars t).map .char))

def RLStringOfList : Prop :=
  ∀ (a : Val) (q : RSeq) (p : Program) (s s' : EvalState) v, rseqOf a = some q →
    (∃ ap, runM (evalPrim ap .string_of_list [a]) p s = .ok (v, s')) →
    ∃ t, runM (rbStringOfList q) p s = .ok (t, s') ∧ v = .str t

def RLStringIntercalate : Prop :=
  ∀ (sep : String) (a : Val) (q : RSeq) (p : Program) (s s' : EvalState) v, rseqOf a = some q →
    (∃ ap, runM (evalPrim ap .string_intercalate [.str sep, a]) p s = .ok (v, s')) →
    ∃ t, runM (rbIntercalate sep q) p s = .ok (t, s') ∧ v = .str t

theorem rlink_char_le : RLCharLe := by
  rintro a b v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [charOf] at h
  simp only [pure_bind] at h
  exact (runM_pure_ok' h).1

theorem rlink_string_lt : RLStringLt := by
  rintro a b v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [strOf] at h
  simp only [pure_bind] at h
  exact (runM_pure_ok' h).1

theorem rbCharOfNat_eq (n : Nat) : rbCharOfNat n = Char.ofNat n := by
  unfold rbCharOfNat rbChr rbNul
  by_cases hg : n < 0xD800 ∨ (n > 0xDFFF ∧ n ≤ 0x10FFFF)
  · simp only [hg, ↓reduceIte]
  · simp only [hg, ↓reduceIte]
    have hv : ¬ n.isValidChar := by unfold Nat.isValidChar; omega
    simp only [Char.ofNat, hv, ↓reduceDIte]
    rfl

theorem rlink_char_of_nat : RLCharOfNat := by
  rintro n v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [natOf] at h
  simp only [pure_bind] at h
  rw [(runM_pure_ok' h).1, rbCharOfNat_eq]

theorem rlink_string_to_list : RLStringToList := by
  rintro t v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [strOf] at h
  simp only [pure_bind] at h
  rw [(runM_pure_ok' h).1, rbListOfArray_eq]
  rfl

theorem rbAppendLoop_eq : ∀ (acc : String) (xs : List Val),
    rbAppendLoop acc xs = (do let cs ← xs.mapM charOf; pure (acc ++ String.ofList cs))
  | acc, [] => by simp [rbAppendLoop]
  | acc, x :: xs => by
    simp only [rbAppendLoop, List.mapM_cons, bind_assoc, pure_bind]
    congr 1; funext c
    rw [rbAppendLoop_eq (acc.push c) xs]
    congr 1; funext cs
    congr 1
    apply String.ext; simp

theorem rlink_string_of_list : RLStringOfList := by
  rintro a q p s s' v hq ⟨ap, h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  have hl : ∀ {st : EvalState}, runM (listOf a) p st = .ok (q.elems, st) := by
    intro st; cases a <;> simp [rseqOf] at hq <;> subst hq <;> rfl
  obtain ⟨xs, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  rw [hl] at h1; cases h1
  obtain ⟨cs, s2, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
  obtain ⟨rfl, rfl⟩ := runM_pure_ok' h4
  refine ⟨String.ofList cs, ?_, rfl⟩
  have e : rbStringOfList q = rbAppendLoop "" q.elems := by cases q <;> rfl
  rw [e, rbAppendLoop_eq, runM_bind_ok _ _ _ _ _ _ h3]
  simp; rfl

theorem rlink_string_intercalate : RLStringIntercalate := by
  rintro sep a q p s s' v hq ⟨ap, h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [strOf] at h
  simp only [pure_bind] at h
  have hl : ∀ {st : EvalState}, runM (listOf a) p st = .ok (q.elems, st) := by
    intro st; cases a <;> simp [rseqOf] at hq <;> subst hq <;> rfl
  obtain ⟨xs, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  rw [hl] at h1; cases h1
  obtain ⟨parts, s2, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
  obtain ⟨rfl, rfl⟩ := runM_pure_ok' h4
  refine ⟨String.intercalate sep parts, ?_, rfl⟩
  unfold rbIntercalate rbJoinSep
  rw [rbSeqA_elems, runM_bind_ok _ _ _ _ _ _ h3]
  rfl

/-! ## Enums -/

/- source: Leanto/Backend/Ruby.lean
      else return .construct t c (.sym (":" ++ localId c)) []
-/
-- model: a value of an enum is the Symbol `:<localId c>` of its constructor `c`, and
-- `a == b` on two Symbols is true iff they are the same Symbol, which is iff their names
-- are equal (Ruby docs, Symbol#==, class Symbol: a name has one Symbol).
def rbSymEq (a b : String) : Bool := decide (a = b)

/-- `enum_eq` is `a == b` on the constructors' Symbols. Stated for two constructors whose
Ruby names differ when they do (`localId` injective on them): the lowering refuses an enum
two of whose constructors are equal after dropping underscores and case
(`Leanto.Lower.checkDistinct`), which `localId` (`snake`, and a `_` after a keyword) keeps
apart; that argument is not a theorem here, so it is this link's hypothesis. -/
def RLEnumEq : Prop :=
  ∀ (t t' : Lean.Name) (c d : String) v, (Leanto.Backend.Ruby.localId c = Leanto.Backend.Ruby.localId d → c = d) →
    RRan .enum_eq [.rec_ t c [], .rec_ t' d []] v →
    v = .bool (rbSymEq (Leanto.Backend.Ruby.localId c) (Leanto.Backend.Ruby.localId d))

theorem rlink_enum_eq : RLEnumEq := by
  rintro t t' c d v hinj ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  rw [(runM_pure_ok' h).1]
  congr 1
  unfold rbSymEq
  by_cases hcd : c = d
  · subst hcd; simp
  · have hne : Leanto.Backend.Ruby.localId c ≠ Leanto.Backend.Ruby.localId d := fun e => hcd (hinj e)
    simp [hcd, hne]

end Correctness.EndToEnd
