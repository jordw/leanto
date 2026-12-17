import Leanto.Runtime.TSStringPos
import Leanto.IR.EvalPrim
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-!
# `runtime/ts/runtime.ts`: `strFind`, `strRevFind`, `strFindStr` equal Lean's searches (M4, strings, part 4)

The searches are stated against the IR evaluator's own `searchFwd` / `searchRev`
(`Leanto/IR/EvalPrim.lean`), with a pure `hit`: the evaluator's `hit` calls the closure `pred`
on `.char c` and reads the Boolean back, which for a closure that computes the Lean predicate
`P` is `pure (P c)`; that correspondence (closure application) is the target-language
simulation's, not this file's, and appears here as the hypothesis `hP`
(`P'` on `enc [c]` is `P c`).

`fwdGo` / `revGo` are `searchFwdGo` / `searchRevGo` with a pure `hit`; `searchFwdGo_pure` and
`searchRevGo_pure` show the evaluator's monadic version is `pure` of them.
-/

namespace Correctness.Runtime.TSString

open Leanto.IR Leanto.IR.Eval

/-- Lean's forward search as a pure function: `searchFwdGo` with a pure `hit`. -/
def fwdGo (s : String) (hit : Nat → Bool) (p : Nat) : Option Nat :=
  if hit p then some p
  else if h : p ≥ String.utf8ByteSize s then none
  else fwdGo s hit (String.Pos.Raw.next s (posOf p)).byteIdx
termination_by String.utf8ByteSize s - p
decreasing_by
  have h2 : p < (String.Pos.Raw.next s (posOf p)).byteIdx := String.Pos.Raw.lt_next s (posOf p)
  omega

theorem searchFwdGo_pure (s : String) (hit : Nat → Bool) :
    ∀ (N p : Nat), String.utf8ByteSize s - p ≤ N →
      searchFwdGo s (fun p => (pure (hit p) : EvalM Bool)) p = (pure (fwdGo s hit p) : EvalM (Option Nat))
  | N, p, h => by
    rw [searchFwdGo, fwdGo]
    by_cases hh : hit p = true
    · simp [hh]
    · by_cases hp : p ≥ String.utf8ByteSize s
      · simp [hh, hp]
      · cases N with
        | zero => omega
        | succ M =>
          have h2 : p < (String.Pos.Raw.next s (posOf p)).byteIdx := String.Pos.Raw.lt_next s (posOf p)
          simp only [hh, hp, pure_bind, Bool.false_eq_true, ↓reduceIte, dite_false]
          exact searchFwdGo_pure s hit M _ (by omega)
termination_by N => N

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

theorem valid_decomp (xs : List Char) (q : Nat)
    (h : q = (bytesL xs).length ∨ (q < (bytesL xs).length ∧ charStartB (bytesL xs) q = true)) :
    ∃ pre cs, xs = pre ++ cs ∧ (bytesL pre).length = q := by
  induction xs generalizing q with
  | nil =>
    refine ⟨[], [], rfl, ?_⟩
    rcases h with h | ⟨h1, _⟩
    · simp [bytesL_nil] at h ⊢; omega
    · simp [bytesL_nil] at h1
  | cons c cs ih =>
    by_cases hq0 : q = 0
    · exact ⟨[], c :: cs, rfl, by simp [bytesL_nil, hq0]⟩
    · have hpos := Char.utf8Size_pos c
      by_cases hs : q < c.utf8Size
      · exfalso
        have hc := charStartB_enc_mid c (bytesL cs) q (by omega) hs
        rw [← bytesL_cons'] at hc
        rcases h with h | ⟨h1, h2⟩
        · rw [bytesL_cons', List.length_append, encBytes_length] at h; omega
        · rw [hc] at h2; exact absurd h2 (by simp)
      · obtain ⟨r, rfl⟩ : ∃ r, q = c.utf8Size + r := ⟨q - c.utf8Size, by omega⟩
        have hr : r = (bytesL cs).length ∨ (r < (bytesL cs).length ∧ charStartB (bytesL cs) r = true) := by
          rw [bytesL_cons', List.length_append, encBytes_length] at h
          rcases h with h | ⟨h1, h2⟩
          · left; omega
          · right
            refine ⟨by omega, ?_⟩
            have := charStartB_append_right (encBytes c) (bytesL cs) r
            rw [encBytes_length c] at this
            rw [← this]; exact h2
        obtain ⟨pre, cs', h1, h2⟩ := ih r hr
        refine ⟨c :: pre, cs', by simp [h1], ?_⟩
        rw [bytesL_cons', List.length_append, encBytes_length, h2]

/-! ## `strFind` -/

/- source: runtime/ts/runtime.ts
function charAt(s: string, u: Uint8Array | null, i: number): string {
  if (u === null) return s[i]!;
  const b = u[i]!;
  return utf8Decode(u.subarray(i, i + (b < 0x80 ? 1 : b < 0xE0 ? 2 : b < 0xF0 ? 3 : 4)));
}
-/
/-- `charAt(s, u, i)`: the character at byte `i`, for `u = utf8Of(s)`. -/
def charAtU (A : Units) (i : Nat) : Units :=
  match utf8Of A with
  | none => [A.getD i 0]
  | some B => utf8DecodeM ((B.drop i).take (width (byteAt B i)))

/-- -- model: `c.length === 2` and `c.codePointAt(0)!` on a one-character string, as `Units.length` and
`codePointAt` (see `TSString.lean`). The advance of `i += u === null ? 1 : c.length === 2 ? 4 : c.codePointAt(0)! < 0x80 ? 1 :
c.codePointAt(0)! < 0x800 ? 2 : 3`. -/
def stepOf (u : Option (List Nat)) (c : Units) : Nat :=
  match u with
  | none => 1
  | some _ =>
    if c.length = 2 then 4 else if codePointAt c 0 < 0x80 then 1 else if codePointAt c 0 < 0x800 then 2 else 3

theorem stepOf_pos (u : Option (List Nat)) (c : Units) : 0 < stepOf u c := by
  unfold stepOf; split <;> (try split) <;> (try split) <;> (try split) <;> omega

/- source: runtime/ts/runtime.ts
export function strFind(s: string, p: (c: string) => boolean, q: bigint): bigint | null {
  const u = utf8Of(s);
  const n = u === null ? s.length : u.length;
  for (let i = Number(q); i < n;) {
    const c = charAt(s, u, i);
    if (p(c)) return BigInt(i);
    i += u === null ? 1 : c.length === 2 ? 4 : c.codePointAt(0)! < 0x80 ? 1 : c.codePointAt(0)! < 0x800 ? 2 : 3;
  }
  return null;
}
-/
/-- The `for` loop of `strFind` with its variable `i`; the `return` inside is the result. -/
def findLoop (A : Units) (p : Units → Bool) (i : Nat) : Option Nat :=
  if h : i < strUtf8Size A then
    let c := charAtU A i
    if p c then some i else findLoop A p (i + stepOf (utf8Of A) c)
  else none
termination_by strUtf8Size A - i
decreasing_by
  have := stepOf_pos (utf8Of A) (charAtU A i)
  omega

theorem charAtU_eq (xs : List Char) (i : Nat) (hi : i < (bytesL xs).length)
    (hs : ¬ cont (byteAt (bytesL xs) i)) : charAtU (enc xs) i = strGetB (bytesL xs) i := by
  unfold charAtU
  rcases utf8Of_cases xs with ⟨hu, hA, hlt⟩ | hu <;> simp only [hu]
  · rw [hA]
    unfold strGetB
    have hb := hlt _ (List.getElem_mem hi)
    have hb' : byteAt (bytesL xs) i < 0x80 := by
      unfold byteAt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      simpa using hb
    have key : ∀ b, b < 0x80 → ¬ cont b ∧ width b = 1 := by
      unfold cont width; decide
    have hk := key _ hb'
    have e1 : ((bytesL xs).drop i).take 1 = [byteAt (bytesL xs) i] := by
      unfold byteAt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      rw [List.drop_eq_getElem_cons hi]; rfl
    have hn : ¬ (bytesL xs).length ≤ i := by omega
    simp only [hn, hk.1, hk.2, ↓reduceIte, e1]
    rw [decode_ascii _ hb']
    unfold byteAt
    simp
  · unfold strGetB
    have hn : ¬ (bytesL xs).length ≤ i := by omega
    simp only [hn, hs, ↓reduceIte]

theorem utf8Size_nat (c : Char) : c.utf8Size =
    if c.val.toNat < 0x80 then 1 else if c.val.toNat < 0x800 then 2
    else if c.val.toNat < 0x10000 then 3 else 4 := by
  have n1 : c.utf8Size = 1 ↔ c.val.toNat ≤ 127 := by
    simpa [UInt32.le_iff_toNat_le] using (Char.utf8Size_eq_one_iff (c := c))
  have n2 : c.utf8Size = 2 ↔ 127 < c.val.toNat ∧ c.val.toNat ≤ 0x7ff := by
    simpa [UInt32.le_iff_toNat_le, UInt32.lt_iff_toNat_lt] using (Char.utf8Size_eq_two_iff (c := c))
  have n3 : c.utf8Size = 3 ↔ 0x7ff < c.val.toNat ∧ c.val.toNat ≤ 0xffff := by
    simpa [UInt32.le_iff_toNat_le, UInt32.lt_iff_toNat_lt] using (Char.utf8Size_eq_three_iff (c := c))
  have n4 : c.utf8Size = 4 ↔ 0xffff < c.val.toNat := by
    simpa [UInt32.lt_iff_toNat_lt] using (Char.utf8Size_eq_four_iff (c := c))
  rcases Char.utf8Size_eq c with h | h | h | h
  · have := n1.1 h; rw [h]; (repeat' split) <;> omega
  · have := n2.1 h; rw [h]; (repeat' split) <;> omega
  · have := n3.1 h; rw [h]; (repeat' split) <;> omega
  · have := n4.1 h; rw [h]; (repeat' split) <;> omega

theorem mem_encBytes (c : Char) : ∀ xs : List Char, c ∈ xs → ∀ b ∈ encBytes c, b ∈ bytesL xs := by
  intro xs
  induction xs with
  | nil => simp
  | cons d ds ih =>
    intro hc b hb
    rw [bytesL_cons', List.mem_append]
    rcases List.mem_cons.1 hc with rfl | hc
    · exact Or.inl hb
    · exact Or.inr (ih hc b hb)

theorem stepOf_eq (xs : List Char) (c : Char) (hc : c ∈ xs) :
    stepOf (utf8Of (enc xs)) (enc [c]) = c.utf8Size := by
  rcases utf8Of_cases xs with ⟨hu, hA, hlt⟩ | hu
  · rw [hu]; unfold stepOf
    obtain ⟨l, t, hE, -, -, -, -, hw⟩ := encShape c
    have hl : l < 0x80 := hlt l (mem_encBytes c xs hc l (by rw [hE]; simp))
    rw [← hw]; unfold width; simp [hl]
  · rw [hu]; unfold stepOf
    have hv := char_valid c
    have hlen : (enc [c]).length = if 0xFFFF < c.val.toNat then 2 else 1 := by
      have := encCP_length c.val.toNat
      simpa [enc] using this
    have hcp : codePointAt (enc [c]) 0 = c.val.toNat := by
      have := codePointAt_encCP c []
      simpa [enc] using this
    rw [hlen, hcp, utf8Size_nat]
    by_cases h1 : 0xFFFF < c.val.toNat
    · simp only [h1, ↓reduceIte]; (repeat' split) <;> omega
    · simp only [h1, ↓reduceIte, show ¬ ((1:Nat) = 2) by omega]; (repeat' split) <;> omega

/-- Lean's search predicate at an offset: none past the end, else the character there. -/
def hitC (s : String) (P : Char → Bool) (p : Nat) : Bool :=
  if p ≥ String.utf8ByteSize s then false else P (String.Pos.Raw.get s ⟨p⟩)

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


theorem findLoop_eq (P : Char → Bool) (P' : Units → Bool) (hP : ∀ c, P' (enc [c]) = P c)
    (cs : List Char) : ∀ pre : List Char,
    findLoop (enc (pre ++ cs)) P' (bytesL pre).length =
      fwdGo (String.ofList (pre ++ cs)) (hitC (String.ofList (pre ++ cs)) P) (bytesL pre).length := by
  induction cs with
  | nil =>
    intro pre
    rw [List.append_nil]
    have hn : strUtf8Size (enc pre) = (bytesL pre).length := view_size pre
    rw [findLoop, fwdGo]
    simp [hn, hitC, size_ofList]
  | cons c cs ih =>
    intro pre
    obtain ⟨hlead, hch, hget⟩ := char_at_boundary pre c cs
    have hpos := Char.utf8Size_pos c
    have hn : strUtf8Size (enc (pre ++ c :: cs)) = (bytesL (pre ++ c :: cs)).length := view_size _
    have hlen : (bytesL (pre ++ c :: cs)).length = (bytesL pre).length + c.utf8Size + (bytesL cs).length := by
      rw [bytesL_append, bytesL_cons', List.length_append, List.length_append, encBytes_length]; omega
    have hlt : (bytesL pre).length < strUtf8Size (enc (pre ++ c :: cs)) := by omega
    have hcat : charAtU (enc (pre ++ c :: cs)) (bytesL pre).length = enc [c] := by
      rw [charAtU_eq _ _ (by omega) hlead, hch]
    have hmem : c ∈ pre ++ c :: cs := by simp
    have hstep := stepOf_eq _ c hmem
    have hs : String.utf8ByteSize (String.ofList (pre ++ c :: cs)) = (bytesL (pre ++ c :: cs)).length :=
      size_ofList _
    have hhit : hitC (String.ofList (pre ++ c :: cs)) P (bytesL pre).length = P c := by
      unfold hitC; rw [hs, hget]; simp; omega
    rw [findLoop, fwdGo]
    simp only [dif_pos hlt, hcat, hP, hhit]
    by_cases hc : P c = true
    · simp [hc]
    · have hnext : (String.Pos.Raw.next (String.ofList (pre ++ c :: cs)) (posOf (bytesL pre).length)).byteIdx
          = (bytesL pre).length + c.utf8Size := by
        unfold String.Pos.Raw.next
        show (bytesL pre).length + ((String.Pos.Raw.get _ ⟨(bytesL pre).length⟩).utf8Size) = _
        rw [hget]
      have hnge : ¬ (bytesL pre).length ≥ String.utf8ByteSize (String.ofList (pre ++ c :: cs)) := by
        rw [hs]; omega
      simp only [hc, Bool.false_eq_true, ↓reduceIte, hnge, dite_false, hstep, hnext]
      have := ih (pre ++ [c])
      rw [bytesL_append, bytesL_cons', bytesL_nil, List.append_nil, List.append_assoc, List.singleton_append,
        List.length_append, encBytes_length] at this
      exact this

theorem valid_decomp' (xs : List Char) (q : Nat)
    (h : String.Pos.Raw.isValid (String.ofList xs) ⟨q⟩ = true) :
    ∃ pre cs, xs = pre ++ cs ∧ (bytesL pre).length = q := by
  rw [← strIsValid_correct] at h
  unfold strIsValid at h
  have hn : (match utf8Of (enc xs) with | none => (enc xs).length | some u => u.length) =
      (bytesL xs).length := view_size xs
  simp only [view_charStart, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h
  apply valid_decomp
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl (h.trans hn)
  · exact Or.inr ⟨lt_of_lt_of_eq h1 hn, h2⟩

/-- `strFind` is the loop from `q`. -/
def strFind (A : Units) (p : Units → Bool) (q : Nat) : Option Nat := findLoop A p q

/-- `strFind` is Lean's forward search (`Pos.find?`, the IR evaluator's `searchFwd`) with the
character predicate `P`: `P'` is the runtime closure on a one-character string, `hP` says it
computes `P`. The start `q` must be a character boundary (the evaluator refuses otherwise). -/
theorem strFind_correct (xs : List Char) (P : Char → Bool) (P' : Units → Bool)
    (hP : ∀ c, P' (enc [c]) = P c) (q : Nat)
    (hq : String.Pos.Raw.isValid (String.ofList xs) ⟨q⟩ = true) :
    searchFwd (String.ofList xs) q (fun p => (pure (hitC (String.ofList xs) P p) : EvalM Bool)) =
      (pure (strFind (enc xs) P' q) : EvalM (Option Nat)) := by
  obtain ⟨pre, cs, rfl, rfl⟩ := valid_decomp' xs q hq
  unfold searchFwd
  have hq' : String.Pos.Raw.isValid (String.ofList (pre ++ cs)) (posOf (bytesL pre).length) = true := hq
  simp only [hq', ↓reduceIte]
  rw [searchFwdGo_pure _ _ (String.utf8ByteSize (String.ofList (pre ++ cs))) _ (Nat.sub_le _ _)]
  unfold strFind
  rw [findLoop_eq P P' hP cs pre]

/-! ## `strRevFind` -/

def revGo (s : String) (hit : Nat → Bool) (cur : Nat) : Option Nat :=
  if h : cur = 0 then none
  else
    let p := (String.Pos.Raw.prev s (posOf cur)).byteIdx
    if hit p then some p else revGo s hit p
termination_by cur
decreasing_by
  have hne : (posOf cur) ≠ 0 := by
    intro e
    exact h (congrArg String.Pos.Raw.byteIdx e)
  have h2 : (String.Pos.Raw.prev s (posOf cur)).byteIdx < cur := String.Pos.Raw.prev_lt_of_pos s (posOf cur) hne
  omega

theorem searchRevGo_pure (s : String) (hit : Nat → Bool) :
    ∀ (N cur : Nat), cur ≤ N →
      searchRevGo s (fun p => (pure (hit p) : EvalM Bool)) cur = (pure (revGo s hit cur) : EvalM (Option Nat))
  | N, cur, h => by
    rw [searchRevGo, revGo]
    by_cases hc : cur = 0
    · simp [hc]
    · cases N with
      | zero => omega
      | succ M =>
        have hne : posOf cur ≠ 0 := by
          intro e
          exact hc (congrArg String.Pos.Raw.byteIdx e)
        have h2 : (String.Pos.Raw.prev s (posOf cur)).byteIdx < cur :=
          String.Pos.Raw.prev_lt_of_pos s (posOf cur) hne
        by_cases hh : hit (String.Pos.Raw.prev s (posOf cur)).byteIdx = true
        · simp [hc, hh]
        · simp only [hc, hh, pure_bind, Bool.false_eq_true, ↓reduceIte, dite_false]
          exact searchRevGo_pure s hit M _ (by omega)
termination_by N => N

theorem prevLoopB_le (B : List Nat) (i : Nat) : prevLoopB B i ≤ i := by
  induction i with
  | zero => simp [prevLoopB]
  | succ i ih => unfold prevLoopB; split <;> omega

theorem prevLoopB_start (B : List Nat) (h0 : charStartB B 0 = true) (i : Nat) :
    charStartB B (prevLoopB B i) = true := by
  induction i with
  | zero => simpa [prevLoopB] using h0
  | succ i ih => unfold prevLoopB; split <;> simp_all

theorem charAtU_get (xs : List Char) (j : Nat) (hj : j < (bytesL xs).length)
    (hs : charStartB (bytesL xs) j = true) :
    charAtU (enc xs) j = enc [String.Pos.Raw.get (String.ofList xs) ⟨j⟩] := by
  have hs' : ¬ cont (byteAt (bytesL xs) j) := by
    unfold charStartB at hs; simpa [cont] using hs
  rw [charAtU_eq xs j hj hs']
  have := getAux xs 0 j
  rw [Nat.zero_add] at this
  rw [← this]
  unfold String.Pos.Raw.get
  rw [String.toList_ofList]
  rfl

theorem prevLoop_le (u : Option (List Nat)) (i : Nat) : prevLoop u i ≤ i := by
  induction i with
  | zero => simp [prevLoop]
  | succ i ih => unfold prevLoop; split <;> omega

/- source: runtime/ts/runtime.ts
export function strRevFind(s: string, p: (c: string) => boolean, q: bigint): bigint | null {
  const u = utf8Of(s);
  for (let i = Number(q); i > 0;) {
    i--;
    while (i > 0 && !charStart(u, i)) i--;
    if (p(charAt(s, u, i))) return BigInt(i);
  }
  return null;
}
-/
/-- The `for` loop of `strRevFind` with its variable `i`: `i--` then the `while` loop (`prevLoop`). -/
def revLoop (A : Units) (p : Units → Bool) (i : Nat) : Option Nat :=
  if h : i > 0 then
    let j := prevLoop (utf8Of A) (i - 1)
    if p (charAtU A j) then some j else revLoop A p j
  else none
termination_by i
decreasing_by
  have := prevLoop_le (utf8Of A) (i - 1)
  omega

def strRevFind (A : Units) (p : Units → Bool) (q : Nat) : Option Nat := revLoop A p q

theorem strPrev_pos (xs : List Char) (cur : Nat) (h0 : 0 < cur) (hle : cur ≤ (bytesL xs).length) :
    strPrev (enc xs) cur = prevLoopB (bytesL xs) (cur - 1) := by
  have hv := prevLoop_view xs (cur - 1)
  have hne : cur ≠ 0 := by omega
  have hnl : ¬ ((bytesL xs).length < cur) := by omega
  unfold strPrev
  rcases utf8Of_cases xs with ⟨hu, hA, hlt⟩ | hu <;> simp only [hu] at hv ⊢
  · rw [hA]; simp only [hne, hnl, ↓reduceIte]; exact hv
  · simp only [hne, hnl, ↓reduceIte]; exact hv

theorem revLoop_eq (xs : List Char) (P : Char → Bool) (P' : Units → Bool) (hP : ∀ c, P' (enc [c]) = P c) :
    ∀ cur, cur ≤ (bytesL xs).length →
      revLoop (enc xs) P' cur = revGo (String.ofList xs) (fun p => P (String.Pos.Raw.get (String.ofList xs) ⟨p⟩)) cur
  | cur, hcur => by
    rw [revLoop, revGo]
    by_cases hc : cur = 0
    · simp [hc]
    · have hpos : cur > 0 := by omega
      have hj : prevLoop (utf8Of (enc xs)) (cur - 1) = (String.Pos.Raw.prev (String.ofList xs) (posOf cur)).byteIdx := by
        rw [prevLoop_view, ← strPrev_pos xs cur hpos hcur, strPrev_correct]; rfl
      have hjB : prevLoop (utf8Of (enc xs)) (cur - 1) = prevLoopB (bytesL xs) (cur - 1) := prevLoop_view xs _
      have hjle := prevLoopB_le (bytesL xs) (cur - 1)
      have hstart : charStartB (bytesL xs) (prevLoopB (bytesL xs) (cur - 1)) = true :=
        prevLoopB_start _ (charStartB_zero xs) _
      have hat := charAtU_get xs _ (by omega) hstart
      rw [← hjB] at hat
      simp only [hj] at hat ⊢
      have hlt : (String.Pos.Raw.prev (String.ofList xs) (posOf cur)).byteIdx < cur := by omega
      simp only [hpos, hc, ↓reduceDIte, hat, hP]
      by_cases hh : P (String.Pos.Raw.get (String.ofList xs) ⟨(String.Pos.Raw.prev (String.ofList xs) (posOf cur)).byteIdx⟩) = true
      · simp [hh]
      · simp only [hh, Bool.false_eq_true, ↓reduceIte]
        exact revLoop_eq xs P P' hP _ (by omega)
termination_by cur => cur
decreasing_by all_goals (first | omega | (simp_wf; omega))

/-- `strRevFind` is Lean's backward search (`Pos.revFind?`, the IR evaluator's `searchRev`) with
the character predicate `P` (as `strFind_correct`); `q` must be a character boundary. -/
theorem strRevFind_correct (xs : List Char) (P : Char → Bool) (P' : Units → Bool)
    (hP : ∀ c, P' (enc [c]) = P c) (q : Nat)
    (hq : String.Pos.Raw.isValid (String.ofList xs) ⟨q⟩ = true) :
    searchRev (String.ofList xs) q
        (fun p => (pure (P (String.Pos.Raw.get (String.ofList xs) ⟨p⟩)) : EvalM Bool)) =
      (pure (strRevFind (enc xs) P' q) : EvalM (Option Nat)) := by
  obtain ⟨pre, cs, hxs, hqe⟩ := valid_decomp' xs q hq
  have hqle : q ≤ (bytesL xs).length := by
    rw [hxs, bytesL_append] at *; rw [← hqe]; simp
  have hq' : String.Pos.Raw.isValid (String.ofList xs) (posOf q) = true := hq
  unfold searchRev
  simp only [hq', ↓reduceIte]
  rw [searchRevGo_pure _ _ q _ (Nat.le_refl _)]
  unfold strRevFind
  rw [revLoop_eq xs P P' hP q hqle]

end Correctness.Runtime.TSString
