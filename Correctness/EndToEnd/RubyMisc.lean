import Correctness.EndToEnd.RubyUInt

/-!
# Ruby links: `char_val`, `string_to_utf8`, `n53_to_nat`, `list_get_bang`

`char_val` prints `c.ord` (as `char_to_nat` does; the `UInt32` is the `Integer`),
`string_to_utf8` prints `s.bytes`, and `n53_to_nat` prints its operand (a `Nat53` is the
`Integer` of its value). `list_get_bang` calls the runtime's `list_get_bang`, whose
fallback reads the `Inhabited` dictionary's `default` field as generated code reads any
record's field (the Ruby semantics' `.field`, the IR's `fieldOf`).
-/

namespace Correctness.EndToEnd

open Leanto.IR Leanto.IR.Eval Leanto.EndToEnd Correctness.Eval
open Correctness.Runtime.Ruby

-- model: `String#bytes` is the string's bytes, as `Integer`s (Ruby docs, String#bytes); a
-- generated string is UTF-8 (RubyModels.lean), so they are its UTF-8 encoding (RFC 3629),
-- which is Lean's `String.toUTF8`.
def rbBytes (t : String) : List Nat := t.toUTF8.toList.map (·.toNat)

def RLCharVal : Prop :=
  ∀ (c : Char) v, RRan .char_val [.char c] v → ∃ n : Nat, v = .uint 32 n ∧ (n : Int) = rbOrd c

def RLStringToUtf8 : Prop :=
  ∀ (t : String) v, RRan .string_to_utf8 [.str t] v → v = .array ((rbBytes t).map (Val.uint 8)).toArray

def RLN53ToNat : Prop := ∀ (n : Nat) v, RRan .n53_to_nat [.nat n] v → v = .nat n

/- source: runtime/rb/lib/leanto/runtime.rb
    def list_get_bang(inst, xs, i) = i < list_length(xs) ? list_nth(xs, i) : inst.default
-/
-- model: `inst.default` reads the record's `default` field (the Ruby semantics' `.field`,
-- `fieldOf`, as for any generated record).
/-- `list_get_bang`, branch by branch: in range, `list_nth`'s element; past the end, the
dictionary's `default`. -/
def RLListGetBang : Prop :=
  ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (inst a : Val) (q : RSeq) (i : Nat) (v : Val),
    rseqOf a = some q → runM (evalPrim ap .list_get_bang [inst, a, .nat i]) p s = .ok (v, s') →
    if i < rbListLength q then rbListNth q i = some v else runM (fieldOf inst "default") p s = .ok (v, s')

theorem rlink_char_val : RLCharVal := by
  rintro c v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [charOf] at h
  simp only [pure_bind] at h
  exact ⟨_, (runM_pure_ok' h).1, rfl⟩

theorem rlink_string_to_utf8 : RLStringToUtf8 := by
  rintro t v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [strOf] at h
  simp only [pure_bind] at h
  rw [(runM_pure_ok' h).1, rbBytes, List.map_map]
  rfl

theorem rlink_n53_to_nat : RLN53ToNat := by
  rintro n v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [natOf] at h
  simp only [pure_bind] at h
  exact (runM_pure_ok' h).1

theorem rbListLength_elems (q : RSeq) : rbListLength q = q.elems.length := by
  cases q <;> simp [rbListLength, rbLenLoop_eq, RSeq.elems]

theorem rlink_list_get_bang : RLListGetBang := by
  intro ap p s s' inst a q i v hq h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨⟨xs, arr⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  rw [rseqOf_elems hq] at h1; cases h1
  dsimp only [natOf] at h2; simp only [pure_bind] at h2
  rw [rbListLength_elems, rbListNth_eq]
  split
  · rename_i hi
    revert h2
    rw [List.getElem?_eq_getElem hi]
    intro h2
    exact congrArg some (runM_pure_ok' h2).1.symm
  · rename_i hi
    revert h2
    rw [List.getElem?_eq_none (by omega)]
    intro h2
    cases inst with
    | rec_ t c fs =>
      simp only [fieldOf]
      cases hd : fs.lookup "default" with
      | some d => simp only [hd] at h2; exact h2
      | none => simp only [hd] at h2; exact (runM_failWith_ne h2).elim
    | _ => exact (runM_failWith_ne h2).elim

end Correctness.EndToEnd
