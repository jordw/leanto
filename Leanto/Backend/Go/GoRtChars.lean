import Leanto.Backend.Go.GoRtText
import Leanto.Backend.Go.GoRtDigits
/-!
# Reading the lists of characters of chars.go

What the functions of chars.go return that don't write to a text that others may have.
-/
namespace Leanto.Backend.Go.Rt
open RuntimeGo HostGo
open Check.Read (X)
attribute [local congr] c_bind c_map

theorem at_isEmpty : rt.find? (·.name == "Chars.IsEmpty") = some (go_rt_function "Chars.IsEmpty") := by rfl
theorem at_Head : rt.find? (·.name == "Chars.Head") = some (go_rt_function "Chars.Head") := by rfl
theorem at_head : rt.find? (·.name == "Chars.head") = some (go_rt_function "Chars.head") := by rfl
theorem at_Tail : rt.find? (·.name == "Chars.Tail") = some (go_rt_function "Chars.Tail") := by rfl
theorem at_tail : rt.find? (·.name == "Chars.tail") = some (go_rt_function "Chars.tail") := by rfl
theorem at_bytes : rt.find? (·.name == "Chars.bytes") = some (go_rt_function "Chars.bytes") := by rfl
theorem at_charsOf : rt.find? (·.name == "CharsOf") = some (go_rt_function "CharsOf") := by rfl
theorem at_strChars : rt.find? (·.name == "StrChars") = some (go_rt_function "StrChars") := by rfl
theorem at_strOfChars : rt.find? (·.name == "StrOfChars") = some (go_rt_function "StrOfChars") := by rfl
theorem at_reverseChars : rt.find? (·.name == "ReverseChars") = some (go_rt_function "ReverseChars") := by rfl
theorem at_reverseCharsOnto : rt.find? (·.name == "ReverseCharsOnto") = some (go_rt_function "ReverseCharsOnto") := by rfl
theorem at_sliceOfChars : rt.find? (·.name == "SliceOfChars") = some (go_rt_function "SliceOfChars") := by rfl
theorem at_hostStr : rt.find? (·.name == "HostStr") = some (go_rt_function "HostStr") := by rfl
theorem at_hostChar : rt.find? (·.name == "HostChar") = some (go_rt_function "HostChar") := by rfl
theorem at_isStr : rt.find? (·.name == "IsStr") = some (go_rt_function "IsStr") := by rfl
theorem at_isChar : rt.find? (·.name == "IsChar") = some (go_rt_function "IsChar") := by rfl
theorem no_text : rt.find? (·.name == "utf8.DecodeLastRuneInString") = none ∧ rt.find? (·.name == "make []byte") = none ∧ rt.find? (·.name == "string") = none ∧ rt.find? (·.name == "utf8.ValidString") = none := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rfl
attribute [local irreducible] rt rtConsts words
set_option maxRecDepth 4000
variable {h : Nat → List V → Option V} {more : Nat → Nat} {alone : Bool} {H : Heap}

theorem field_o {t fs f} : field H (.o t fs) f = fs.lookup f := rfl
theorem x_fields {a k u n bf nx b} (e : H[a]? = some (xcell k u n bf nx b)) :
    field H (.p a) "size" = some (.i "int" n) ∧ field H (.p a) "buf" = some bf ∧ field H (.p a) "next" = some nx ∧ field H (.p a) "back" = some (.b b) := by
  cases k <;> simp [field, load, e, xcell, Kind.name, Kind.pre, List.lookup]
theorem mk_chars0 : make "Chars" [] H = some (.o "Chars" [("s", .s []), ("x", .nil)], H) := rfl
theorem mk_chars1 {t} : make "Chars" [("s", .s t)] H = some (.o "Chars" [("s", .s t), ("x", .nil)], H) := rfl
theorem no_mem {M : Mod} {v : V} : memory M H "len" [v] = none ∧ memory M H "utf8.DecodeRuneInString" [v] = none ∧ memory M H "utf8.DecodeLastRuneInString" [v] = none ∧ memory M H "utf8.RuneLen" [v] = none
    ∧ memory M H "make []byte" [v] = none ∧ memory M H "new room" [] = none ∧ memory M H "new Chars" [] = none ∧ memory M H "utf8.ValidString" [v] = none ∧ memory M H "unsafe.SliceData" [v] = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl
macro "texts" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| steps [ev_used, st_for, no_list, no_text, no_mem, not_const, field_o, nat?, length, int, isAt, mk_chars0, mk_chars1, chv, $ts,*])

/-! ## Bytes -/

theorem enc_big {c : Char} (hc : 128 ≤ c.toNat) : (∃ b, (String.utf8EncodeChar c).head? = some b ∧ 128 ≤ b.toNat) ∧ ∃ b, (String.utf8EncodeChar c).getLast? = some b ∧ 128 ≤ b.toNat := by
  have h : ¬ c.val.toNat ≤ 127 := by have : c.val.toNat = c.toNat := rfl; omega
  unfold String.utf8EncodeChar; simp only []
  rw [ite_eq_right h]
  split
  · refine ⟨⟨_, rfl, ?_⟩, ⟨_, rfl, ?_⟩⟩ <;> simp [UInt8.toNat_add] <;> omega
  · split
    · refine ⟨⟨_, rfl, ?_⟩, ⟨_, rfl, ?_⟩⟩ <;> simp [UInt8.toNat_add] <;> omega
    · refine ⟨⟨_, rfl, ?_⟩, ⟨_, rfl, ?_⟩⟩ <;> simp [UInt8.toNat_add] <;> omega
theorem size_one {c : Char} : c.utf8Size = 1 ↔ c.toNat < 128 := by
  have h : c.val ≤ 127 ↔ c.toNat < 128 := by rw [UInt32.le_iff_toNat_le]; exact Nat.lt_succ_iff.symm
  rw [← h]; unfold Char.utf8Size; dsimp only
  split
  · rename_i a; exact ⟨fun _ => a, fun _ => rfl⟩
  · rename_i a; exact ⟨fun e => by ((repeat' split at e) <;> (cases e)), fun b => absurd b a⟩
theorem first_big {c : Char} {t : List Char} (hc : 128 ≤ c.toNat) : ∃ b : Nat, index H (.s (c :: t)) (.lit 0) = some (.i "byte" b) ∧ 128 ≤ b := by
  obtain ⟨⟨b, e, l⟩, _⟩ := enc_big hc
  exact ⟨b.toNat, by simp [index, nat?, cutAt, e], l⟩
theorem last_small {c : Char} {t : List Char} (hc : c.toNat < 128) : index H (.s (t ++ [c])) (.i "int" ((size (t ++ [c]) - 1 : Nat) : Int)) = some (.i "byte" c.toNat) := by
  have s1 := size_one.2 hc
  have e : size (t ++ [c]) - 1 = size t := by rw [size_append, size_cons, size_nil, s1]; omega
  have en : String.utf8EncodeChar c = [c.val.toUInt8] := by unfold String.utf8EncodeChar; simp only []; rw [ite_eq_left (show c.val.toNat ≤ 127 from Nat.le_of_lt_succ hc)]; rfl
  have t8 : c.val.toUInt8.toNat = c.toNat := by have : c.val.toNat = c.toNat := rfl; simp only [UInt32.toNat_toUInt8]; omega
  rw [e]; simp only [index, nat?, Int.natCast_nonneg, ite_true, Int.toNat_natCast, Option.bind_some, cut_app, List.head?_cons, en, Option.map_some, t8]; rfl
theorem last_big {c : Char} {t : List Char} (hc : 128 ≤ c.toNat) : ∃ b : Nat, index H (.s (t ++ [c])) (.i "int" ((size (t ++ [c]) - 1 : Nat) : Int)) = some (.i "byte" b) ∧ 128 ≤ b := by
  obtain ⟨_, ⟨b, e, l⟩⟩ := enc_big hc
  have p := Char.utf8Size_pos c
  have s1 : c.utf8Size ≠ 1 := fun e => by have := size_one.1 e; omega
  have z : size (t ++ [c]) = size t + c.utf8Size := by rw [size_append, size_cons, size_nil, Nat.add_zero]
  refine ⟨b.toNat, ?_, l⟩
  simp only [index, nat?, Int.natCast_nonneg, ite_true, Int.toNat_natCast, Option.bind_some]
  rw [show size (t ++ [c]) - 1 = size t + (c.utf8Size - 1) by omega, cut_inside (by omega) (by omega) t, ite_eq_left (by omega)]
  simp [e]

/-! ## One character -/

/-- Where the first character of a list is. -/
theorem Chs.first {c : Char} {cs t x} (l : Chs H (c :: cs) (chv t x)) : (x = .nil ∧ t = c :: cs) ∨ ∃ a k u n bf nx b, x = .p a ∧ H[a]? = some (xcell k u n bf nx b) ∧
    ((b = false ∧ ∃ t', t = c :: t') ∨ (b = true ∧ ∃ t', t = t' ++ [c])) := by
  have w : ∀ {b : Bool} {t rest}, t ≠ [] → c :: cs = way b t ++ rest → (b = false ∧ ∃ t', t = c :: t') ∨ (b = true ∧ ∃ t', t = t' ++ [c]) := by
    intro b t rest h0 e
    cases b
    · cases t with | nil => exact absurd rfl h0 | cons d t => cases e; exact .inl ⟨rfl, _, rfl⟩
    · refine .inr ⟨rfl, t.dropLast, ?_⟩
      have h1 := List.dropLast_concat_getLast h0
      have : t.reverse = t.getLast h0 :: t.dropLast.reverse := by conv => lhs; rw [← h1]; simp
      simp only [way, ite_true] at e; rw [this] at e; cases e; exact h1.symm
  generalize e1 : c :: cs = l1 at l; generalize e2 : chv t x = l2 at l
  cases l with
  | plain => cases e2; exact .inl ⟨rfl, by first | exact e1.symm | rfl⟩
  | last h t0 f => cases e2; exact .inr ⟨_, _, _, _, _, _, _, rfl, h, w (rest := []) t0 (by rw [List.append_nil]; exact e1)⟩
  | more h t0 f a r => cases e2; exact .inr ⟨_, _, _, _, _, _, _, rfl, h, w t0 e1⟩
theorem Chs.nil_iff {cs t x} (l : Chs H cs (chv t x)) : t = [] ↔ cs = [] := by
  generalize e2 : chv t x = l2 at l
  cases l with
  | plain => cases e2; exact Iff.rfl
  | last h t0 f => cases e2; rename_i b; cases b <;> simp [way]
  | more h t0 f a r => cases e2; rename_i b _ _ _; cases b <;> simp [way, t0]
theorem isEmpty_is {cs v} (l : Chs H cs v) : ∀ n, 30 ≤ n → call n (rtMod h more alone) H "Chars.IsEmpty" [v] = some ([.b (decide (cs = []))], H) := by
  intro n hn
  obtain ⟨t, x, rfl⟩ := l.is
  obtain ⟨n, rfl⟩ := up hn
  rw [show decide (cs = []) = decide (t = []) from decide_eq_decide.2 l.nil_iff.symm, call_is at_isEmpty rfl]
  texts []
theorem head_is {c : Char} {t : List Char} {x} (hz : size t < 1152921504606846976) (hx : (x = .nil ∧ ∃ t', t = c :: t') ∨ ∃ a k u n bf nx b, x = .p a ∧ H[a]? = some (xcell k u n bf nx b) ∧
    ((b = false ∧ ∃ t', t = c :: t') ∨ (b = true ∧ ∃ t', t = t' ++ [c]))) : ∀ n, 60 ≤ n → call n ⟨rt, rtConsts, h, more, alone⟩ H "Chars.head" [.o "Chars" [("s", .s t), ("x", x)]] = some ([.i "rune" c.toNat], H) := by
  intro n hn
  obtain ⟨n, rfl⟩ := up hn
  rw [call_is at_head rfl]
  rcases hx with ⟨rfl, t', rfl⟩ | ⟨a, k, u, m, bf, nx, b, rfl, e, ⟨rfl, t', rfl⟩ | ⟨rfl, t', rfl⟩⟩
  · texts [builtin, rune]
  · obtain ⟨_, _, _, f⟩ := x_fields e
    texts [f, builtin, rune]
  · obtain ⟨_, _, _, f⟩ := x_fields e
    have p := Char.utf8Size_pos c
    have z : 0 < size (t' ++ [c]) := size_pos (by simp)
    have w1 : wrap "int" ((size (t' ++ [c]) : Int) - 1) = ((size (t' ++ [c]) - 1 : Nat) : Int) := by rw [wrap_int (by omega) (by omega)]; omega
    by_cases hc : c.toNat < 128
    · have i := last_small (H := H) (t := t') hc
      have w2 : wrap "rune" (c.toNat : Int) = c.toNat := wrap_r (by omega) (by omega)
      have hc' : (c.toNat : Int) < 128 := by omega
      texts [f, builtin, rune, w1, w2, i, hc', convert]
    · obtain ⟨b, i, l⟩ := last_big (H := H) (t := t') (c := c) (by omega)
      have hc' : ¬ (b : Int) < 128 := by omega
      texts [f, builtin, rune, w1, i, hc', convert]
theorem Head_is {c : Char} {cs v} (l : Chs H (c :: cs) v) (hz : ∀ t x, v = chv t x → size t < 1152921504606846976) : ∀ n, 100 ≤ n → call n (rtMod h more alone) H "Chars.Head" [v] = some ([.i "rune" c.toNat], H) := by
  intro n hn
  obtain ⟨t, x, rfl⟩ := l.is
  obtain ⟨n, rfl⟩ := up hn
  have hz := hz t x rfl
  have hd := fun x' (hx) j (hj : 60 ≤ j) => head_is (h := h) (more := more) (alone := alone) (H := H) (c := c) (x := x') hz hx (n + j) (by omega)
  rw [call_is at_Head rfl]
  rcases l.first with ⟨rfl, rfl⟩ | ⟨a, k, u, m, bf, nx, b, rfl, e, r⟩
  · have hd := hd .nil (.inl ⟨rfl, _, rfl⟩)
    by_cases hc : c.toNat < 128
    · have i := byte_first (H := H) (c := c) (d := cs) (Nat.le_of_lt_succ hc)
      have w2 : wrap "rune" (c.val.toNat : Int) = c.toNat := wrap_r (n := (c.toNat : Int)) (by omega) (by omega)
      have hc' : (c.toNat : Int) < 128 := by omega
      change wrap "rune" (c.toNat : Int) = c.toNat at w2
      texts [i, w2, hc', convert]
    · obtain ⟨b, i, l⟩ := first_big (H := H) (t := cs) (c := c) (by omega)
      have hc' : ¬ (b : Int) < 128 := by omega
      texts [i, hc', at_head, hd]
  · have hd := hd (.p a) (.inr ⟨a, k, u, m, bf, nx, b, rfl, e, r⟩)
    have : ∃ b : Nat, index H (.s t) (.lit 0) = some (.i "byte" b) := by
      have : t ≠ [] := fun e => by have := l.nil_iff.1 e; cases this
      match t, this with
      | d :: t, _ =>
        by_cases hd : d.toNat < 128
        · exact ⟨_, byte_first (Nat.le_of_lt_succ hd)⟩
        · obtain ⟨b, i, _⟩ := first_big (H := H) (t := t) (c := d) (by omega); exact ⟨b, i⟩
    obtain ⟨b, i⟩ := this
    texts [i, at_head, hd]

/-- What is left of a list, `t'` being what is left of its text. -/
theorem Chs.rest {c : Char} {cs t x} (l : Chs H (c :: cs) (chv t x)) :
    (x = .nil ∧ t = c :: cs) ∨ ∃ a k u n bf nx b t', x = .p a ∧ H[a]? = some (xcell k u n bf nx b) ∧ ((b = false ∧ t = c :: t') ∨ (b = true ∧ t = t' ++ [c])) ∧
      (t' ≠ [] → Chs H cs (chv t' x)) ∧ (t' = [] → (nx = .nil ∧ cs = []) ∨ ∃ w, At H nx w ∧ Chs H cs w) := by
  generalize e1 : c :: cs = l1 at l; generalize e2 : chv t x = l2 at l
  -- the text, whichever way it is read, is `c` and what is left
  have w : ∀ {b : Bool} {t rest}, t ≠ [] → c :: cs = way b t ++ rest → ∃ t', ((b = false ∧ t = c :: t') ∨ (b = true ∧ t = t' ++ [c])) ∧ cs = way b t' ++ rest := by
    intro b t rest h0 e
    cases b
    · cases t with | nil => exact absurd rfl h0 | cons d t => cases e; exact ⟨t, .inl ⟨rfl, rfl⟩, rfl⟩
    · have h1 := List.dropLast_concat_getLast h0
      have : t.reverse = t.getLast h0 :: t.dropLast.reverse := by conv => lhs; rw [← h1]; simp
      simp only [way, ite_true] at e; rw [this] at e; cases e; exact ⟨t.dropLast, .inr ⟨rfl, h1.symm⟩, rfl⟩
  have ft : ∀ {t t' u n bf b}, Fits H t u n bf b → ((b = false ∧ t = c :: t') ∨ (b = true ∧ t = t' ++ [c])) → Fits H t' u n bf b := by
    rintro t t' u n bf b (h | ⟨hb, r, ds, h1, h2, h3, h4⟩) r'
    · exact .inl h
    · rcases r' with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · cases hb
      · refine .inr ⟨hb, r, ds, h1, h2, ?_, ?_⟩
        · have := chars_pre h3; rwa [Nat.zero_add] at this
        · rw [size_append] at h4; omega
  cases l with
  | plain => cases e2; exact .inl ⟨rfl, by first | exact e1.symm | rfl⟩
  | last h t0 f =>
    cases e2
    obtain ⟨t', r, e⟩ := w (rest := []) t0 (by rw [List.append_nil]; exact e1)
    rw [List.append_nil] at e
    exact .inr ⟨_, _, _, _, _, _, _, t', rfl, h, r, fun n0 => e ▸ .last h n0 (ft f r), fun z => .inl ⟨rfl, by subst z; rw [e]; cases ‹Bool› <;> rfl⟩⟩
  | more h t0 f a l =>
    cases e2
    obtain ⟨t', r, e⟩ := w t0 e1
    exact .inr ⟨_, _, _, _, _, _, _, t', rfl, h, r, fun n0 => e ▸ .more h n0 (ft f r) a l, fun z => .inr ⟨_, a, by subst z; rw [e]; cases ‹Bool› <;> exact l⟩⟩
theorem At.load {nx w : V} (a : At H nx w) : load H nx = some w ∧ ((∃ c, nx = .p c) ∨ ∃ c, nx = .pf c "rest") := by
  rcases a with ⟨c, rfl, h⟩ | ⟨c, u, n, bf, nx', b, rfl, h⟩
  · exact ⟨h, .inl ⟨c, rfl⟩⟩
  · exact ⟨by simp [Rt.load, h, xcell, Kind.name, Kind.pre, List.lookup], .inr ⟨c, rfl⟩⟩
/-- What `tail` returns when `t'` is left of the text: `w`. -/
def Left (H : Heap) (t' : List Char) (a : Nat) (nx w : V) : Prop :=
  (t' ≠ [] ∧ w = chv t' (.p a)) ∨ (t' = [] ∧ nx = .nil ∧ w = chv [] .nil) ∨ (t' = [] ∧ load H nx = some w ∧ ((∃ c, nx = .p c) ∨ ∃ c, nx = .pf c "rest") ∧ ∃ t x, w = chv t x)
theorem tail_front {c : Char} {t' : List Char} {a k u n bf nx} (e : H[a]? = some (xcell k u n bf nx false)) (w : V) (hw : Left H t' a nx w) :
    ∀ m, 100 ≤ m → call m ⟨rt, rtConsts, h, more, alone⟩ H "Chars.tail" [.o "Chars" [("s", .s (c :: t')), ("x", .p a)]] = some ([w], H) := by
  intro m hm
  obtain ⟨m, rfl⟩ := up hm
  obtain ⟨_, _, f1, f2⟩ := x_fields e
  rw [call_is at_tail rfl]
  have s1 := slice_tail (c := c) (cs := t')
  rcases hw with ⟨n0, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, l, ⟨q, rfl⟩ | ⟨q, rfl⟩, t2, x2, rfl⟩
  · texts [f1, f2, builtin, rune, s1, n0]
  · texts [f1, f2, builtin, rune, s1]
  · unfold chv at l; texts [f1, f2, builtin, rune, s1, l]
  · unfold chv at l; texts [f1, f2, builtin, rune, s1, l]
theorem tail_back {c : Char} {t' t : List Char} {a k u n bf nx} (hz : size t < 1152921504606846976) (e : H[a]? = some (xcell k u n bf nx true)) (r : t = t' ++ [c]) (w : V) (hw : Left H t' a nx w) :
    ∀ m, 100 ≤ m → call m ⟨rt, rtConsts, h, more, alone⟩ H "Chars.tail" [.o "Chars" [("s", .s t), ("x", .p a)]] = some ([w], H) := by
  intro m hm
  obtain ⟨m, rfl⟩ := up hm
  obtain ⟨_, _, f1, f2⟩ := x_fields e
  rw [call_is at_tail rfl]
  have p := Char.utf8Size_pos c
  have z : size t = size t' + c.utf8Size := by rw [r, size_append, size_cons, size_nil, Nat.add_zero]
  have w2 : wrap "int" ((size t : Int) - c.utf8Size) = (size t' : Int) := by rw [wrap_int (by omega) (by omega)]; omega
  have s2 : slice (.s t) 0 (size t') = some (.s t') := by rw [r]; exact slice_back
  -- the last byte, which says how long the last character is
  obtain ⟨j, b, w1, i, q⟩ : ∃ j b : Nat, wrap "int" ((size t : Int) - 1) = j ∧ index H (.s t) (.i "int" j) = some (.i "byte" b) ∧ ((¬ (128 : Int) ≤ b ∧ c.utf8Size = 1) ∨ (128 : Int) ≤ b) := by
    have w1 : wrap "int" ((size t : Int) - 1) = ((size t - 1 : Nat) : Int) := by rw [wrap_int (by omega) (by omega)]; omega
    by_cases hc : c.toNat < 128
    · exact ⟨_, _, w1, by rw [r]; exact last_small hc, .inl ⟨by omega, size_one.2 hc⟩⟩
    · obtain ⟨b, i, g⟩ := last_big (H := H) (t := t') (c := c) (by omega)
      exact ⟨_, _, w1, by rw [r]; exact i, .inr (by omega)⟩
  have dl : t.getLast? = some c := by rw [r]; simp
  clear r
  rcases q with ⟨q, o⟩ | q
  · have w2 : wrap "int" ((size t : Int) - 1) = (size t' : Int) := by rw [← w2, o]; rfl
    have w1 : (j : Int) = size t' := w1.symm.trans w2
    rw [w1] at i
    rcases hw with ⟨n0, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, l, ⟨q', rfl⟩ | ⟨q', rfl⟩, t2, x2, rfl⟩
    · texts [f1, f2, builtin, s2, n0, w2, i, q]
    · simp only [size_nil, Int.natCast_zero] at *; texts [f1, f2, builtin, s2, w2, i, q]
    · unfold chv at l; simp only [size_nil, Int.natCast_zero] at *; texts [f1, f2, builtin, s2, l, w2, i, q]
    · unfold chv at l; simp only [size_nil, Int.natCast_zero] at *; texts [f1, f2, builtin, s2, l, w2, i, q]
  · rcases hw with ⟨n0, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, l, ⟨q', rfl⟩ | ⟨q', rfl⟩, t2, x2, rfl⟩
    · texts [f1, f2, builtin, rune, dl, s2, n0, w1, w2, i, q]
    · simp only [size_nil, Int.natCast_zero] at *; texts [f1, f2, builtin, rune, dl, s2, w1, w2, i, q]
    · unfold chv at l; simp only [size_nil, Int.natCast_zero] at *; texts [f1, f2, builtin, rune, dl, s2, l, w1, w2, i, q]
    · unfold chv at l; simp only [size_nil, Int.natCast_zero] at *; texts [f1, f2, builtin, rune, dl, s2, l, w1, w2, i, q]
theorem tail_plain {c : Char} {t : List Char} : ∀ m, 100 ≤ m → call m ⟨rt, rtConsts, h, more, alone⟩ H "Chars.tail" [.o "Chars" [("s", .s (c :: t)), ("x", .nil)]] = some ([.o "Chars" [("s", .s t), ("x", .nil)]], H) := by
  intro m hm
  obtain ⟨m, rfl⟩ := up hm
  have s1 := slice_tail (c := c) (cs := t)
  rw [call_is at_tail rfl]
  by_cases n0 : t = []
  · subst n0; texts [builtin, rune, s1]
  · texts [builtin, rune, s1, n0]
theorem Tail_is {c : Char} {cs v} (l : Chs H (c :: cs) v) (hz : ∀ t x, v = chv t x → size t < 1152921504606846976) :
    ∃ v', Chs H cs v' ∧ ∀ n, 150 ≤ n → call n (rtMod h more alone) H "Chars.Tail" [v] = some ([v'], H) := by
  obtain ⟨t, x, rfl⟩ := l.is
  have hz1 : size t < 1152921504606846976 := hz t x rfl
  rcases l.rest with ⟨rfl, rfl⟩ | ⟨a, k, u, m, bf, nx, b, t', rfl, e, r, l1, l2⟩
  · refine ⟨_, .plain, fun n hn => ?_⟩
    obtain ⟨n, rfl⟩ := up hn
    rw [call_is at_Tail rfl]
    by_cases hc : c.toNat < 128
    · have i := byte_first (H := H) (c := c) (d := cs) (Nat.le_of_lt_succ hc)
      have hc' : ¬ (128 : Int) ≤ c.toNat := by omega
      have hc2 : (c.toNat : Int) < 128 := by omega
      have s1 := slice_tail (c := c) (cs := cs)
      rw [size_one.2 hc] at s1
      texts [i, hc', hc2, s1]
    · obtain ⟨b, i, _⟩ := first_big (H := H) (t := cs) (c := c) (by omega)
      have hc' : ¬ (b : Int) < 128 := by omega
      have hd := fun j (hj : 100 ≤ j) => tail_plain (h := h) (more := more) (alone := alone) (H := H) (c := c) (t := cs) (n + j) (by omega)
      texts [i, hc', at_tail, hd]
  · obtain ⟨w, lw, hw⟩ : ∃ w, Chs H cs w ∧ Left H t' a nx w := by
      by_cases n0 : t' = []
      · rcases l2 n0 with ⟨h1, rfl⟩ | ⟨w, a, l⟩
        · exact ⟨_, .plain, .inr (.inl ⟨n0, h1, rfl⟩)⟩
        · exact ⟨w, l, .inr (.inr ⟨n0, a.load.1, a.load.2, l.is⟩)⟩
      · exact ⟨_, l1 n0, .inl ⟨n0, rfl⟩⟩
    refine ⟨w, lw, fun n hn => ?_⟩
    obtain ⟨n, rfl⟩ := up hn
    have hd : ∀ j, 100 ≤ j → call (n + j) ⟨rt, rtConsts, h, more, alone⟩ H "Chars.tail" [.o "Chars" [("s", .s t), ("x", .p a)]] = some ([w], H) := fun j hj => by
      rcases r with ⟨rfl, rfl⟩ | ⟨rfl, r⟩
      · exact tail_front e w hw _ (by omega)
      · exact tail_back hz1 e r w hw _ (by omega)
    obtain ⟨t2, x2, rfl⟩ := lw.is
    rw [call_is at_Tail rfl]
    unfold chv at hd; texts [at_tail, hd]
theorem strChars_is {t : List Char} : ∀ n, 30 ≤ n → call n (rtMod h more alone) H "StrChars" [.s t] = some ([chv t .nil], H) := by
  intro n hn; obtain ⟨n, rfl⟩ := up hn
  rw [call_is at_strChars rfl]; texts []
theorem hostStr_is {t : List Char} : ∀ n, 30 ≤ n → call n (rtMod h more alone) H "HostStr" [.s t] = some ([.s t], H) := by
  intro n hn; obtain ⟨n, rfl⟩ := up hn
  rw [call_is at_hostStr rfl]; texts [builtin]
theorem hostChar_is {c : Char} : ∀ n, 30 ≤ n → call n (rtMod h more alone) H "HostChar" [.i "rune" c.toNat] = some ([.i "rune" c.toNat], H) := by
  intro n hn; obtain ⟨n, rfl⟩ := up hn
  have v : c.toNat.isValidChar := c.valid
  have a : ¬ (c.toNat : Int) < 0 := by omega
  have b : ¬ (1114111 : Int) < c.toNat := by unfold Nat.isValidChar at v; omega
  have d : (55296 : Int) ≤ c.toNat → ¬ (c.toNat : Int) ≤ 57343 := by unfold Nat.isValidChar at v; omega
  rw [call_is at_hostChar rfl]
  by_cases e : (55296 : Int) ≤ c.toNat
  · texts [a, b, e, d e]
  · texts [a, b, e]
theorem isStr_is {t : List Char} : ∀ n, 30 ≤ n → call n (rtMod h more alone) H "IsStr" [.s t] = some ([.b true], H) := by
  intro n hn; obtain ⟨n, rfl⟩ := up hn
  rw [call_is at_isStr rfl]; texts [builtin]
theorem isChar_is {c : Char} : ∀ n, 30 ≤ n → call n (rtMod h more alone) H "IsChar" [.i "rune" c.toNat] = some ([.b true], H) := by
  intro n hn; obtain ⟨n, rfl⟩ := up hn
  have v : c.toNat.isValidChar := c.valid
  have a : (0 : Int) ≤ c.toNat := by omega
  have b : (c.toNat : Int) ≤ 1114111 := by unfold Nat.isValidChar at v; omega
  have d : ¬ (c.toNat : Int) < 55296 → (57343 : Int) < c.toNat := by unfold Nat.isValidChar at v; omega
  rw [call_is at_isChar rfl]
  by_cases e : (c.toNat : Int) < 55296
  · texts [a, b, e]
  · texts [a, b, e, d e]

/-! ## The whole text -/

theorem size_way {b t} : size (way b t) = size t := by cases b <;> simp [way, size, List.sum_reverse]
theorem length_way {b t} : (way b t).length = t.length := by cases b <;> simp [way]
def bytesQ : X := match go_rt_function "Chars.bytes" with | ⟨_, _, _, [_, .forS _ q _ _, _]⟩ => q | _ => .id "true"
def bytesB : List G := match go_rt_function "Chars.bytes" with | ⟨_, _, _, [_, .forS _ _ _ b, _]⟩ => b | _ => []
theorem bytes_loop {cs v} (l : Chs H cs v) : ∀ (c : Nat) t x, v = chv t x → c + size cs < 1152921504606846976 → ∃ v', ∀ j, cs.length + 60 ≤ j →
    loop j ⟨rt, rtConsts, h, more, alone⟩ H [("n", .i "int" (c + size t : Nat)), ("l", v)] bytesQ [] bytesB = some (.next [("n", .i "int" (c + size cs : Nat)), ("l", v')] H) := by
  induction l with
  | plain =>
    intro c t x e hc
    refine ⟨chv t x, fun j hj => ?_⟩
    cases e
    obtain ⟨j, rfl⟩ := up (show 60 ≤ j by omega)
    rw [loop]; simp only [bytesQ, bytesB]; texts []
  | last e t0 f =>
    intro c t x e' hc
    refine ⟨chv t x, fun j hj => ?_⟩
    cases e'
    obtain ⟨_, _, f1, f2⟩ := x_fields e
    obtain ⟨j, rfl⟩ := up (show 60 ≤ j by omega)
    rw [loop, size_way]; simp only [bytesQ, bytesB]; texts [f1]
  | more e t0 f a r ih =>
    rename_i t nx w rest
    intro c t' x e' hc; cases e'
    obtain ⟨_, _, f1, f2⟩ := x_fields e
    obtain ⟨t2, x2, rfl⟩ := r.is
    rw [size_append, size_way] at hc ⊢
    obtain ⟨v', ih⟩ := ih (c + size t) t2 x2 rfl (by omega)
    refine ⟨v', fun j hj => ?_⟩
    have l1 := List.length_pos_iff.2 t0
    rw [List.length_append, length_way] at hj
    obtain ⟨j, rfl⟩ := up (show 60 ≤ j by omega)
    have ih := ih (j + 59) (by omega)
    rw [← Nat.add_assoc, ← ih, loop]
    have z := r.size_le
    have w1 : wrap "int" ((c : Int) + size t + size t2) = (c : Int) + size t + size t2 := wrap_int (by omega) (by omega)
    obtain ⟨g, q⟩ := a.load
    unfold chv at g
    simp only [bytesQ, bytesB]
    rcases q with ⟨q, rfl⟩ | ⟨q, rfl⟩ <;> texts [f1, g, w1, builtin]
theorem bytes_is {cs v} (l : Chs H cs v) (hz : size cs < 1152921504606846976) : ∃ K, ∀ n, K ≤ n → call n ⟨rt, rtConsts, h, more, alone⟩ H "Chars.bytes" [v] = some ([.i "int" (size cs)], H) := by
  obtain ⟨t, x, rfl⟩ := l.is
  obtain ⟨v', lp⟩ := bytes_loop (h := h) (more := more) (alone := alone) l 0 t x rfl (by omega)
  refine ⟨cs.length + 100, fun n hn => ?_⟩
  obtain ⟨n, rfl⟩ := up (show 100 ≤ n by omega)
  have lp := fun j (hj : 60 ≤ j) => lp (n + j) (by omega)
  simp only [bytesQ, bytesB, Nat.zero_add, chv] at lp
  rw [call_is at_bytes rfl]; texts [builtin, lp]

/-- What `StrOfChars` has written so far. -/
def Inv (ds : List (Nat × Char)) (d : List Char) : Prop := chars ds 0 (size d) = some d ∧ Below ds (size d)
theorem chars_join {ds : List (Nat × Char)} {j : Nat} {t : List Char} (hb : Below ds j) : ∀ {s : List Char} {i : Nat}, chars ds i j = some s → chars (ds ++ lay j t) i (j + size t) = some (s ++ t)
  | [], i, e => by
    rw [chars_empty e]; exact chars_lay t j ds fun d hd => by have := hb d hd; have := Char.utf8Size_pos d.2; omega
  | c :: s, i, e => by
    obtain ⟨a, b, d⟩ := chars_cons.1 e
    exact chars_cons.2 ⟨lookup_app a, by omega, chars_join hb d⟩
theorem Inv.app {ds d} (t : List Char) (i : Inv ds d) : Inv (ds ++ lay (size d) t) (d ++ t) := by
  refine ⟨by rw [size_append]; exact chars_join i.2 i.1, fun e he => ?_⟩
  rw [size_append]
  rcases List.mem_append.1 he with he | he
  · have := i.2 e he; omega
  · exact lay_below t _ e he
theorem append_text {M : Mod} {l : V} {ds d} {t : List Char} {cap : Nat} (i : Inv ds d) (hc : size d + size t ≤ cap) :
    memory M (H ++ [l, .room ds]) "append..." [.bs (H.length + 1) 0 (size d) cap, .s t] = some ([.bs (H.length + 1) 0 (size (d ++ t)) cap], H ++ [l, .room (ds ++ lay (size d) t)]) := by
  have w := write_is (H := H ++ [l, .room ds]) (a := H.length + 1) (i := size d) (t := t) get1 fun e he => .inl (i.2 e he)
  rw [set1] at w
  simp only [memory, String.reduceEq, ite_false, ite_true]
  rw [ite_eq_left hc, w, size_append]; rfl
def strBody : List G := match go_rt_function "StrOfChars" with | ⟨_, _, _, [_, _, _, .forS _ _ _ b, _]⟩ => b | _ => []
def backBody : List G := match strBody with | .ifS _ _ _ [.forS _ _ _ b] :: _ => b | _ => []
/-- Its inner loop, over a text that is read from its end: `r` is what is left, as it is read. -/
theorem back_loop {l l1 l2 : V} {k : V} {cap : Nat} (hcap : cap < 1152921504606846976) : ∀ (r : List Char) (d : List Char) ds, Inv ds d → size d + size r ≤ cap → ∃ ds', Inv ds' (d ++ r) ∧ ∀ j, r.length + 60 ≤ j →
    loop j ⟨rt, rtConsts, h, more, alone⟩ (H ++ [l, .room ds]) (("s", .s r.reverse) :: ("k", k) :: ("b", .bs (H.length + 1) 0 (size d) cap) :: [("l", l1), ("l", l2)]) (.bin "!=" (.id "s") (.str "")) [] backBody =
      some (.next (("s", .s []) :: ("k", k) :: ("b", .bs (H.length + 1) 0 (size (d ++ r)) cap) :: [("l", l1), ("l", l2)]) (H ++ [l, .room ds']))
  | [], d, ds, i, hc => by
    refine ⟨ds, by rwa [List.append_nil], fun j hj => ?_⟩
    obtain ⟨j, rfl⟩ := up (show 60 ≤ j by omega)
    rw [loop]; texts []
  | c :: r, d, ds, i, hc => by
    rw [size_cons] at hc
    have z1 : size [c] = c.utf8Size := by rw [size_cons, size_nil, Nat.add_zero]
    obtain ⟨ds', i', ih⟩ := back_loop (l := l) (k := k) (l1 := l1) (l2 := l2) hcap r (d ++ [c]) _ (i.app [c]) (by rw [size_append, z1]; omega)
    rw [List.append_assoc] at i' ih
    refine ⟨ds', i', fun j hj => ?_⟩
    rw [List.length_cons] at hj
    obtain ⟨j, rfl⟩ := up (show 60 ≤ j by omega)
    have ap := append_text (H := H) (M := ⟨rt, rtConsts, h, more, alone⟩) (l := l) (t := [c]) (cap := cap) i (by omega)
    rw [List.reverse_cons]
    have z : size (r.reverse ++ [c]) = size r.reverse + c.utf8Size := by rw [size_append, z1]
    have zr : size r.reverse = size r := size_way (b := true)
    have w1 : wrap "int" ((size (r.reverse ++ [c]) : Int) - c.utf8Size) = (size r.reverse : Int) := by rw [wrap_int (by omega) (by omega)]; omega
    have s1 := slice_last (s := r.reverse) (c := c)
    have s2 := slice_back (s := r.reverse) (c := c)
    have dl : (r.reverse ++ [c]).getLast? = some c := by simp
    have ne : r.reverse ++ [c] ≠ [] := by simp
    generalize r.reverse ++ [c] = t at w1 s1 s2 dl ne ⊢
    rw [show d ++ c :: r = d ++ ([c] ++ r) from rfl, ← ih (j + 59) (by omega), loop]
    simp only [backBody, strBody]
    texts [builtin, rune, w1, s1, s2, dl, ne, ap]
theorem str_loop {v0 l1 l2 : V} {cap : Nat} (hcap : cap < 1152921504606846976) {cs v} (l : Chs H cs v) : ∀ (d : List Char) ds k t x, v = chv t x → ((∃ c, k = .p c) ∨ ∃ c, k = .pf c "rest") →
    (∀ ds, field (H ++ [v0, .room ds]) k "s" = some (.s t) ∧ field (H ++ [v0, .room ds]) k "x" = some x) → Inv ds d → size d + size cs ≤ cap → ∃ k' ds', Inv ds' (d ++ cs) ∧ ∀ j, cs.length + 120 ≤ j →
    loop j ⟨rt, rtConsts, h, more, alone⟩ (H ++ [v0, .room ds]) (("k", k) :: ("b", .bs (H.length + 1) 0 (size d) cap) :: [("l", l1), ("l", l2)]) (.bin "!=" (.id "k") (.id "nil")) [] strBody =
      some (.next (("k", k') :: ("b", .bs (H.length + 1) 0 (size (d ++ cs)) cap) :: [("l", l1), ("l", l2)]) (H ++ [v0, .room ds'])) := by
  induction l with
  | plain =>
    rename_i t
    intro d ds k t' x e hk hf i hc; cases e
    refine ⟨k, _, i.app t, fun j hj => ?_⟩
    obtain ⟨j, rfl⟩ := up (show 120 ≤ j by omega)
    have ap := append_text (H := H) (M := ⟨rt, rtConsts, h, more, alone⟩) (l := v0) (t := t) (cap := cap) i hc
    rw [loop]; simp only [strBody]
    rcases hk with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> texts [hf, ap]
  | last e t0 f =>
    rename_i a kd u n bf b t
    intro d ds k t' x e' hk hf i hc; cases e'
    have fx := fun ds => x_fields (H := H ++ [v0, .room ds]) (at_app e)
    rw [size_way] at hc
    cases b
    · refine ⟨.nil, _, i.app t, fun j hj => ?_⟩
      obtain ⟨j, rfl⟩ := up (show 120 ≤ j by omega)
      have ap := append_text (H := H) (M := ⟨rt, rtConsts, h, more, alone⟩) (l := v0) (t := t) (cap := cap) i hc
      rw [loop]; simp only [strBody, way, Bool.false_eq_true, ite_false]
      rcases hk with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> texts [hf, ap, fx] <;> (rw [loop]; texts [])
    · obtain ⟨ds', i', lp⟩ := back_loop (H := H) (h := h) (more := more) (alone := alone) (l := v0) (k := k) (l1 := l1) (l2 := l2) hcap t.reverse d ds i (by rw [show size t.reverse = size t from size_way (b := true)]; exact hc)
      refine ⟨.nil, ds', i', fun j hj => ?_⟩
      rw [length_way] at hj
      obtain ⟨j, rfl⟩ := up (show 120 ≤ j by omega)
      have lp := fun i (hi : 70 ≤ i) => lp (j + i) (by rw [List.length_reverse]; omega)
      rw [List.reverse_reverse] at lp
      simp only [backBody, strBody] at lp
      rw [loop]; simp only [strBody, way, ite_true]
      rcases hk with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> texts [hf, lp, fx] <;> (rw [loop]; texts [])
  | more e t0 f a r ih =>
    rename_i a' kd u n bf b t nx w rest
    intro d ds k t' x e' hk hf i hc; cases e'
    have fx := fun ds => x_fields (H := H ++ [v0, .room ds]) (at_app e)
    rw [size_append, size_way] at hc
    obtain ⟨t2, x2, rfl⟩ := r.is
    have hf2 : ∀ ds, field (H ++ [v0, .room ds]) nx "s" = some (.s t2) ∧ field (H ++ [v0, .room ds]) nx "x" = some x2 := fun ds => by
      have a2 : At (H ++ [v0, .room ds]) nx (chv t2 x2) := by
        rcases a with ⟨c, h1, h2⟩ | ⟨c, u, n, bf, nx', b, h1, h2⟩
        · exact .inl ⟨c, h1, at_app h2⟩
        · exact .inr ⟨c, u, n, bf, nx', b, h1, at_app h2⟩
      obtain ⟨g, q⟩ := a2.load
      rcases q with ⟨q, rfl⟩ | ⟨q, rfl⟩ <;> simp [field, g, chv, List.lookup]
    have hl := List.length_pos_iff.2 t0
    cases b
    · obtain ⟨k', ds', i', ih⟩ := ih (d ++ t) _ nx t2 x2 rfl a.load.2 hf2 (i.app t) (by rw [size_append]; omega)
      rw [List.append_assoc] at i' ih
      refine ⟨k', ds', i', fun j hj => ?_⟩
      rw [List.length_append, length_way] at hj
      obtain ⟨j, rfl⟩ := up (show 120 ≤ j by omega)
      have ap := append_text (H := H) (M := ⟨rt, rtConsts, h, more, alone⟩) (l := v0) (t := t) (cap := cap) i (by omega)
      simp only [way, Bool.false_eq_true, ite_false]
      rw [← ih (j + 119) (by omega), loop]; simp only [strBody]
      rcases hk with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> rcases a.load.2 with ⟨q, rfl⟩ | ⟨q, rfl⟩ <;> texts [hf, ap, fx]
    · obtain ⟨ds1, i1, lp⟩ := back_loop (H := H) (h := h) (more := more) (alone := alone) (l := v0) (k := k) (l1 := l1) (l2 := l2) hcap t.reverse d ds i (by rw [show size t.reverse = size t from size_way (b := true)]; omega)
      obtain ⟨k', ds', i', ih⟩ := ih (d ++ t.reverse) _ nx t2 x2 rfl a.load.2 hf2 i1 (by rw [size_append, show size t.reverse = size t from size_way (b := true)]; omega)
      rw [List.append_assoc] at i' ih
      refine ⟨k', ds', i', fun j hj => ?_⟩
      rw [List.length_append, length_way] at hj
      obtain ⟨j, rfl⟩ := up (show 120 ≤ j by omega)
      have lp := fun i (hi : 70 ≤ i) => lp (j + i) (by rw [List.length_reverse]; omega)
      rw [List.reverse_reverse] at lp
      simp only [backBody, strBody] at lp
      simp only [way, ite_true]
      rw [← ih (j + 119) (by omega), loop]; simp only [strBody]
      rcases hk with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> rcases a.load.2 with ⟨q, rfl⟩ | ⟨q, rfl⟩ <;> texts [hf, lp, fx]
/-- What a call that only adds to memory returns, which `u` is. -/
theorem strOfChars_is {cs v} (l : Chs H cs v) (hz : size cs < 1152921504606846976) :
    ∃ H', Ext H H' ∧ ∃ K, ∀ n, K ≤ n → call n ⟨rt, rtConsts, h, more, alone⟩ H "StrOfChars" [v] = some ([.s cs], H') := by
  obtain ⟨t, x, rfl⟩ := l.is
  have x1 : Ext H (H ++ [chv t x]) := ⟨_, rfl, rfl⟩
  -- the case where the whole has to be written
  have whole : ∀ a k u n bf nx b, x = .p a → H[a]? = some (xcell k u n bf nx b) → ¬ (nx = .nil ∧ b = false) → (nx = .nil ∨ (∃ q, nx = .p q) ∨ ∃ q, nx = .pf q "rest") →
      ∃ H', Ext H H' ∧ ∃ K, ∀ n, K ≤ n → call n ⟨rt, rtConsts, h, more, alone⟩ H "StrOfChars" [chv t x] = some ([.s cs], H') := by
    intro a k u n bf nx b ex e hb hx
    subst ex
    obtain ⟨K, by_⟩ := bytes_is (h := h) (more := more) (alone := alone) (l.grow x1.grow) hz
    obtain ⟨k', ds', i', lp⟩ := str_loop (h := h) (more := more) (alone := alone) (v0 := chv t (.p a)) (l1 := .at_ H.length) (l2 := chv t (.p a)) hz l [] [] (.p H.length) t (.p a) rfl (.inl ⟨_, rfl⟩)
      (fun ds => by simp [field, load, chv, List.lookup]) ⟨chars_nil, fun _ h => by cases h⟩ (by rw [size_nil]; omega)
    refine ⟨_, ⟨[chv t (.p a), .room ds'], rfl, rfl⟩, K + cs.length + 300, fun n hn => ?_⟩
    obtain ⟨n, rfl⟩ := up (show 300 ≤ n by omega)
    have lp := fun j (hj : 150 ≤ j) => lp (n + j) (by omega)
    have by_ := fun j => by_ (n + j) (by omega)
    obtain ⟨_, _, f1, f2⟩ := x_fields (H := H ++ [chv t (.p a)]) (at_app e)
    simp only [size_nil, List.nil_append, chv, strBody] at lp by_ i' f1 f2
    have c1 := i'.1
    have bo : ∀ c, builtin ⟨rt, rtConsts, h, more, alone⟩ (H ++ [.o "Chars" [("s", .s t), ("x", .p a)], .room ds']) "text" [.bs (H.length + 1) 0 (size cs) c] = some ([.s cs], H ++ [.o "Chars" [("s", .s t), ("x", .p a)], .room ds']) := fun c => by
      simp [builtin, c1]
    have mk : memory ⟨rt, rtConsts, h, more, alone⟩ (H ++ [.o "Chars" [("s", .s t), ("x", .p a)]]) "make []byte" [.lit 0, .i "int" (size cs)] = some ([.bs (H.length + 1) 0 0 (size cs)], H ++ [.o "Chars" [("s", .s t), ("x", .p a)], .room []]) := by
      simp [memory, nat?]
    have ce : memory ⟨rt, rtConsts, h, more, alone⟩ H "cell" [.o "Chars" [("s", .s t), ("x", .p a)]] = some ([.at_ H.length], H ++ [.o "Chars" [("s", .s t), ("x", .p a)]]) := by rfl
    have fl : ∀ f, field (H ++ [.o "Chars" [("s", .s t), ("x", .p a)]]) (.at_ H.length) f = List.lookup f [("s", .s t), ("x", .p a)] := fun f => by simp [field, load]
    rw [call_is at_strOfChars rfl]
    cases b <;> rcases hx with rfl | ⟨q, rfl⟩ | ⟨q, rfl⟩ <;> first | exact absurd ⟨rfl, rfl⟩ hb | texts [ce, get0, fl, f1, f2, at_bytes, by_, mk, lp, bo]
  generalize ev : chv t x = v at l whole
  cases l with
  | plain =>
    cases ev
    refine ⟨_, x1, 100, fun n hn => ?_⟩
    obtain ⟨n, rfl⟩ := up hn
    have ce : memory ⟨rt, rtConsts, h, more, alone⟩ H "cell" [.o "Chars" [("s", .s cs), ("x", .nil)]] = some ([.at_ H.length], H ++ [.o "Chars" [("s", .s cs), ("x", .nil)]]) := by rfl
    have fl : ∀ f, field (H ++ [.o "Chars" [("s", .s cs), ("x", .nil)]]) (.at_ H.length) f = List.lookup f [("s", .s cs), ("x", .nil)] := fun f => by simp [field, load]
    rw [call_is at_strOfChars rfl]
    texts [ce, get0, fl]
  | last e t0 f =>
    cases ev
    rename_i a k u m bf b
    cases b
    · refine ⟨_, x1, 100, fun n hn => ?_⟩
      obtain ⟨n, rfl⟩ := up hn
      obtain ⟨_, _, f1, f2⟩ := x_fields (H := H ++ [chv t (.p a)]) (at_app e)
      simp only [chv] at f1 f2
      have ce : memory ⟨rt, rtConsts, h, more, alone⟩ H "cell" [.o "Chars" [("s", .s t), ("x", .p a)]] = some ([.at_ H.length], H ++ [.o "Chars" [("s", .s t), ("x", .p a)]]) := by rfl
      have fl : ∀ f, field (H ++ [.o "Chars" [("s", .s t), ("x", .p a)]]) (.at_ H.length) f = List.lookup f [("s", .s t), ("x", .p a)] := fun f => by simp [field, load]
      rw [call_is at_strOfChars rfl]
      texts [ce, get0, fl, f1, f2, way]
    · exact whole _ _ _ _ _ _ _ rfl e (by simp) (.inl rfl)
  | more e t0 f a r =>
    cases ev
    exact whole _ _ _ _ _ _ _ rfl e (by rcases a.load.2 with ⟨q, rfl⟩ | ⟨q, rfl⟩ <;> simp) (.inr a.load.2)

/-! ## Backwards -/

/-- What `ReverseChars` returns is a plain text, or one that `noRoom` says is read from its end. -/
theorem reverseChars_is {cs v} (l : Chs H cs v) (h0 : cs ≠ []) (hz : size cs < 1152921504606846976) :
    ∃ H' t x, Ext H H' ∧ ((x = .nil ∧ t = cs.reverse) ∨ (x = .p 0 ∧ t = cs)) ∧ ∃ K, ∀ n, K ≤ n → call n ⟨rt, rtConsts, h, more, alone⟩ H "ReverseChars" [v] = some ([.o "Chars" [("s", .s t), ("x", x)]], H') := by
  obtain ⟨H1, e1, K, so⟩ := strOfChars_is (h := h) (more := more) (alone := alone) l hz
  have mk : ∀ {H : Heap} t, make "Chars" [("s", .s t), ("x", .p 0)] H = some (.o "Chars" [("s", .s t), ("x", .p 0)], H) := fun _ => rfl
  cases l with
  | plain =>
    refine ⟨_, _, _, .refl, .inr ⟨rfl, rfl⟩, 100, fun n hn => ?_⟩
    obtain ⟨n, rfl⟩ := up hn
    rw [call_is at_reverseChars rfl]; texts [h0, mk]
  | last e t0 f =>
    rename_i a k u m bf b t
    obtain ⟨_, _, f1, f2⟩ := x_fields e
    cases b
    · refine ⟨_, t, _, .refl, .inr ⟨rfl, rfl⟩, 100, fun n hn => ?_⟩
      obtain ⟨n, rfl⟩ := up hn
      rw [call_is at_reverseChars rfl]; texts [t0, f1, f2, mk]
    · refine ⟨_, t, _, .refl, .inl ⟨rfl, by simp [way]⟩, 100, fun n hn => ?_⟩
      obtain ⟨n, rfl⟩ := up hn
      rw [call_is at_reverseChars rfl]; texts [t0, f1, f2, mk]
  | more e t0 f a r =>
    obtain ⟨_, _, f1, f2⟩ := x_fields e
    refine ⟨H1, _, _, e1, .inr ⟨rfl, rfl⟩, K + 100, fun n hn => ?_⟩
    obtain ⟨n, rfl, hm⟩ := fuel hn
    have so := fun j => so (n + j) (hm j)
    simp only [chv] at so
    rw [call_is at_reverseChars rfl]
    rcases a.load.2 with ⟨q, rfl⟩ | ⟨q, rfl⟩ <;> texts [t0, f1, f2, at_strOfChars, so, mk]
/-- … which are lists of the same characters, backwards. -/
theorem chs_reversed {cs t x} (w : WF H) (h0 : cs ≠ []) (hx : (x = .nil ∧ t = cs.reverse) ∨ (x = .p 0 ∧ t = cs)) : Chs H cs.reverse (chv t x) := by
  rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .plain
  · exact .last (b := true) w.none h0 (.inl rfl)
theorem ReverseChars_is {cs v} (w : WF H) (l : Chs H cs v) (hz : size cs < 1152921504606846976) : Makes (rtMod h more alone) H "ReverseChars" [v] fun H' u => Chs H' cs.reverse u := by
  by_cases h0 : cs = []
  · subst h0
    obtain ⟨t, x, rfl⟩ := l.is
    have t0 := l.nil_iff.2 rfl
    refine ⟨_, _, .refl, l, 60, fun n hn => ?_⟩
    obtain ⟨n, rfl⟩ := up hn
    subst t0
    rw [call_is at_reverseChars rfl]; texts []
  · obtain ⟨H', t, x, e, hx, K, c⟩ := reverseChars_is (h := h) (more := more) (alone := alone) l h0 hz
    exact ⟨H', _, e, chs_reversed (e.grow.wf w) h0 hx, K, c⟩
theorem ReverseCharsOnto_is {cs ds v u} (w : WF H) (l : Chs H cs v) (l' : Chs H ds u) (hz : size cs < 1152921504606846976) :
    Makes (rtMod h more alone) H "ReverseCharsOnto" [v, u] fun H' r => Chs H' (cs.reverse ++ ds) r := by
  obtain ⟨t1, x1, rfl⟩ := l.is
  obtain ⟨t2, x2, rfl⟩ := l'.is
  by_cases h0 : cs = []
  · subst h0
    have t0 := l.nil_iff.2 rfl
    refine ⟨_, _, .refl, l', 60, fun n hn => ?_⟩
    obtain ⟨n, rfl⟩ := up hn
    subst t0
    rw [call_is at_reverseCharsOnto rfl]; texts []
  · have t0 : t1 ≠ [] := fun e => h0 (l.nil_iff.1 e)
    obtain ⟨H', t, x, e, hx, K, c⟩ := reverseChars_is (h := h) (more := more) (alone := alone) l h0 hz
    have lr := chs_reversed (e.grow.wf w) h0 hx
    simp only [chv] at c
    by_cases d0 : ds = []
    · subst d0
      have u0 := l'.nil_iff.2 rfl
      subst u0
      refine ⟨H', _, e, by rw [List.append_nil]; exact lr, K + 100, fun n hn => ?_⟩
      obtain ⟨n, rfl, hm⟩ := fuel hn
      have c := fun j => c (n + j) (hm j)
      rw [call_is at_reverseCharsOnto rfl]
      rcases hx with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> texts [t0, at_reverseChars, c]
    · have u0 : t2 ≠ [] := fun e => d0 (l'.nil_iff.1 e)
      have t3 : t ≠ [] := by rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simpa using h0
      let b : Bool := match x with | .nil => false | _ => true
      have e2 : Ext H' (H' ++ [xcell (.tied (chv t2 x2)) (-1) 0 .nil (.pf H'.length "rest") b]) := ⟨_, rfl, by simp [calm_x]⟩
      have wy : way b t = cs.reverse := by rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      refine ⟨_, chv t (.p H'.length), e.trans e2, ?_, K + 200, fun n hn => ?_⟩
      · rw [← wy]
        exact .more get0 t3 (.inl rfl) (.inr ⟨_, _, _, _, _, _, rfl, get0⟩) (l'.grow (e.trans e2).grow)
      obtain ⟨n, rfl, hm⟩ := fuel hn
      have c := fun j => c (n + j) (hm j)
      have mk : make "tied" [("rest", .o "Chars" [("s", .s t2), ("x", x2)])] H' = some (.o "tied" [("rest", .o "Chars" [("s", .s t2), ("x", x2)]), ("used", .i "int64" 0), ("size", .i "int" 0), ("buf", .nil), ("next", .nil), ("back", .b false)], H') := by rfl
      rw [call_is at_reverseCharsOnto rfl]
      rcases hx with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> texts [t0, u0, at_reverseChars, c, mk, get0, set0, xcell, Kind.name, Kind.pre, b]

/-! ## Characters one by one -/

/-- `w` is a slice of the characters `cs`. -/
def Rns (H : Heap) (cs : List Char) (w : V) : Prop := ∃ a cap, w = .sl a cs.length cap ∧ cs.length ≤ cap ∧ a + cs.length ≤ H.length ∧ (H.drop a).take cs.length = cs.map rune
theorem sliceOfChars_is {cs v} (l : Chs H cs v) (hz : size cs < 1152921504606846976) : Makes (rtMod h more alone) H "SliceOfChars" [v] fun H' u => Rns H' cs u := by
  obtain ⟨H1, e1, K, so⟩ := strOfChars_is (h := h) (more := more) (alone := alone) l hz
  obtain ⟨t, x, rfl⟩ := l.is
  refine ⟨H1 ++ cs.map rune, _, e1.trans ⟨_, rfl, by simp [rune, calm]⟩, ⟨H1.length, cs.length, rfl, Nat.le_refl _, by simp, by rw [List.drop_left]; exact List.take_of_length_le (by simp)⟩, K + 60, fun n hn => ?_⟩
  obtain ⟨n, rfl, hm⟩ := fuel hn
  have so := fun j => so (n + j) (hm j)
  simp only [chv] at so
  rw [call_is at_sliceOfChars rfl]; texts [at_strOfChars, so]
theorem chr_rune {c : Char} : chr? (.i "rune" c.toNat) = some c := by simp [chr?, show c.toNat.isValidChar from c.valid, Char.ofNat_toNat]
theorem runes_chars : ∀ cs : List Char, (cs.map rune).mapM chr? = some cs
  | [] => rfl
  | c :: cs => by rw [List.map_cons, List.mapM_cons, runes_chars cs, show chr? (rune c) = some c from chr_rune]; rfl
theorem charsOf_is {cs w} (l : Rns H cs w) : Makes (rtMod h more alone) H "CharsOf" [w] fun H' u => Chs H' cs u := by
  obtain ⟨a, cap, rfl, _, hb, e⟩ := l
  refine ⟨_, _, .refl, .plain, 60, fun n hn => ?_⟩
  obtain ⟨n, rfl⟩ := up hn
  have m := runes_chars cs
  have mk : memory ⟨rt, rtConsts, h, more, alone⟩ H "string" [.sl a cs.length cap] = some ([.s cs], H) := by simp [memory, cellsOf, hb, e, m]
  rw [call_is at_charsOf rfl]; texts [mk]
end Leanto.Backend.Go.Rt
