import Leanto.Backend.TypeScript.TSStringFind
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-!
# `Leanto/Backend/TypeScript/rt.ts`: `strFindStr` equals Lean's string search (M4, strings, part 5)

Lean's `Pos.find?` with a `String` pattern tests at each
character boundary from `q` (the end included) whether the rest of the string starts with the
pattern. Here that is `fwdGo` with `hit p = (extract s p end).startsWith pat`, which is shown to be
`splitFirst`: the characters consumed before the first suffix that has the pattern as a prefix.
-/

namespace Correctness.Runtime.TSString

theorem map_toNat_inj : ∀ (l1 l2 : List UInt8), l1.map UInt8.toNat = l2.map UInt8.toNat → l1 = l2
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: l1, b :: l2, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [UInt8.toNat_inj.1 h.1, map_toNat_inj l1 l2 h.2]

theorem bytesL_inj (xs ys : List Char) (h : bytesL xs = bytesL ys) : xs = ys := by
  unfold bytesL at h
  have h1 := map_toNat_inj _ _ h
  have h2 : (String.ofList xs).toByteArray = (String.ofList ys).toByteArray := by
    have : (String.ofList xs).toByteArray.data = (String.ofList ys).toByteArray.data := Array.toList_inj.1 h1
    cases hx : (String.ofList xs).toByteArray
    cases hy : (String.ofList ys).toByteArray
    rw [hx, hy] at this
    simp at this
    rw [this]
  have h3 := String.toByteArray_inj.1 h2
  have := congrArg String.toList h3
  simpa using this

/-! ## The UTF-16 search -/

/-- -- model: `StringIndexOf(s, pat, start)` of ECMA-262 (the loop of `String.prototype.indexOf`,
22.1.3.9): the smallest `k ≥ start` with `k + |pat| ≤ |s|` whose units from `k` are `pat`'s, else
`-1`. The loop runs at most `|s| + 1 - start` times, which is the fuel. -/
def jsScanF : Nat → Units → Units → Nat → Option Nat
  | 0, _, _, _ => none
  | f + 1, A, pat, k =>
    if k + pat.length ≤ A.length then
      (if pat.isPrefixOf (A.drop k) = true then some k else jsScanF f A pat (k + 1))
    else none

/-- -- model: `s.indexOf(pat, from)` (ECMA-262 `String.prototype.indexOf`): the start is clamped to
`[0, |s|]`, then `StringIndexOf`. -/
def jsIndexOf (A pat : Units) (from' : Nat) : Option Nat :=
  jsScanF (A.length + 1 - min from' A.length) A pat (min from' A.length)

end Correctness.Runtime.TSString
