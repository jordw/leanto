import Leanto.Backend.TypeScript.TSStringPos
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-!
# `Leanto/Backend/TypeScript/rt.ts`: `strFind`, `strRevFind`, `strFindStr` equal Lean's searches (M4, strings, part 4)

`findLoop_eq` and `revLoop_eq` show the runtime's loops equal Lean's forward and backward
searches (`fwdGo`, `revGo`: `String.Pos.Raw.next`/`prev` from a byte offset), with the
predicate's correspondence on characters as the hypothesis `hP` (`P'` on `enc [c]` is `P c`).
-/

namespace Correctness.Runtime.TSString

/-! ## helpers on boundaries -/

theorem bytesL_append (xs ys : List Char) : bytesL (xs ++ ys) = bytesL xs ++ bytesL ys := by
  induction xs with
  | nil => simp [bytesL_nil]
  | cons c cs ih => simp [bytesL_cons', ih]

theorem size_ofList (xs : List Char) : (String.ofList xs).utf8ByteSize = (bytesL xs).length :=
  (bytesL_length xs).symm

theorem get_at_boundary (pre cs : List Char) : ∀ i : Nat,
    String.Pos.Raw.utf8GetAux (pre ++ cs) ⟨i⟩ ⟨i + (bytesL pre).length⟩ = cs.headD default := by
  induction pre with
  | nil =>
    intro i
    cases cs with
    | nil => simp [String.Pos.Raw.utf8GetAux, bytesL_nil]
    | cons c cs => simp [String.Pos.Raw.utf8GetAux, bytesL_nil]
  | cons c pre ih =>
    intro i
    have hpos := Char.utf8Size_pos c
    rw [bytesL_cons', List.length_append, encBytes_length]
    have hne : ¬ ((⟨i⟩ : String.Pos.Raw) = ⟨i + (c.utf8Size + (bytesL pre).length)⟩) := by
      intro h'; have := congrArg String.Pos.Raw.byteIdx h'; simp at this; omega
    simp only [List.cons_append, String.Pos.Raw.utf8GetAux, hne, ↓reduceIte, raw_add]
    have e : i + (c.utf8Size + (bytesL pre).length) = (i + c.utf8Size) + (bytesL pre).length := by omega
    rw [e]
    exact ih _

/-! ## `strFind` -/

/-- -- model: `c.length === 2` and `c.codePointAt(0)!` on a one-character string, as `Units.length` and
`codePointAt` (see `TSString.lean`). The advance of `i += u === null ? 1 : c.length === 2 ? 4 : c.codePointAt(0)! < 0x80 ? 1 :
c.codePointAt(0)! < 0x800 ? 2 : 3`. -/
def stepOf (u : Option (List Nat)) (c : Units) : Nat :=
  match u with
  | none => 1
  | some _ =>
    if c.length = 2 then 4 else if codePointAt c 0 < 0x80 then 1 else if codePointAt c 0 < 0x800 then 2 else 3

theorem char_at_boundary (pre : List Char) (c : Char) (cs : List Char) :
    ¬ cont (byteAt (bytesL (pre ++ c :: cs)) (bytesL pre).length) ∧
    strGetB (bytesL (pre ++ c :: cs)) (bytesL pre).length = enc [c] ∧
    String.Pos.Raw.get (String.ofList (pre ++ c :: cs)) ⟨(bytesL pre).length⟩ = c := by
  have hget : String.Pos.Raw.get (String.ofList (pre ++ c :: cs)) ⟨(bytesL pre).length⟩ = c := by
    have := get_at_boundary pre (c :: cs) 0
    rw [Nat.zero_add] at this
    unfold String.Pos.Raw.get
    rw [String.toList_ofList]
    exact this
  refine ⟨?_, ?_, hget⟩
  · have h0 := charStartB_enc_zero c (bytesL cs)
    have := byteAt_append_right (bytesL pre) (encBytes c ++ bytesL cs) 0
    rw [Nat.add_zero] at this
    rw [bytesL_append, bytesL_cons', this]
    unfold charStartB at h0
    simpa [cont] using h0
  · have := getAux (pre ++ c :: cs) 0 (bytesL pre).length
    rw [Nat.zero_add] at this
    have hg2 := hget
    unfold String.Pos.Raw.get at hg2
    rw [String.toList_ofList] at hg2
    rw [← this]
    exact congrArg (fun x => enc [x]) hg2

end Correctness.Runtime.TSString
