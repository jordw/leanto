import Leanto.Backend.Go.GoRtText
import Leanto.Backend.Go.GoRtDigits
/-!
# The lists of characters of chars.go

What each function that was read from chars.go returns. None of them changes what was in memory.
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
theorem at_follow : rt.find? (·.name == "follow") = some (go_rt_function "follow") := by rfl
theorem at_consChar : rt.find? (·.name == "ConsChar") = some (go_rt_function "ConsChar") := by rfl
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
theorem no_text : rt.find? (·.name == "make []byte") = none ∧ rt.find? (·.name == "string") = none ∧ rt.find? (·.name == "utf8.ValidString") = none ∧ rt.find? (·.name == "new Chars") = none := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rfl
def ascii : List Char := (List.range 128).map Char.ofNat
set_option maxRecDepth 100000 in
theorem const_ascii : ∃ s : String, rtConsts.lookup "ascii" = some (.str s) ∧ s.toList = ascii := ⟨_, rfl, by decide⟩
attribute [local irreducible] rt rtConsts words
set_option maxRecDepth 4000
variable {h : Nat → List V → Option V} {more : Nat → Nat} {H : Heap}

theorem mk_chars0 : make "Chars" [] H = some (.o "Chars" [("s", .s []), ("next", .nil)], H) := rfl
theorem mk_chars2 {t x} : make "Chars" [("", .s t), ("", x)] H = some (.o "Chars" [("s", .s t), ("next", x)], H) := rfl
theorem no_mem {M : Mod} {v : V} : memory M H "len" [v] = none ∧ memory M H "utf8.DecodeRuneInString" [v] = none ∧ memory M H "make []byte" [v] = none
    ∧ memory M H "utf8.ValidString" [v] = none := by refine ⟨?_, ?_, ?_, ?_⟩ <;> rfl
theorem no_new {M : Mod} : memory M H "new Chars" [] = none := rfl
macro "texts" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| runs [st_for, no_list, no_text, no_mem, no_new, not_const, nat?, length, int, isAt, mk_chars0, mk_chars2, chv, $ts,*])

/-! ## Bytes -/

theorem enc_big {c : Char} (hc : 128 ≤ c.toNat) : ∃ b, (String.utf8EncodeChar c).head? = some b ∧ 128 ≤ b.toNat := by
  have h : ¬ c.val.toNat ≤ 127 := by have : c.val.toNat = c.toNat := rfl; omega
  unfold String.utf8EncodeChar; simp only []
  rw [ite_eq_right h]
  split
  · refine ⟨_, rfl, ?_⟩; simp [UInt8.toNat_add]; omega
  · split
    · refine ⟨_, rfl, ?_⟩; simp [UInt8.toNat_add]; omega
    · refine ⟨_, rfl, ?_⟩; simp [UInt8.toNat_add]; omega
theorem size_one {c : Char} : c.utf8Size = 1 ↔ c.toNat < 128 := by
  have h : c.val ≤ 127 ↔ c.toNat < 128 := by rw [UInt32.le_iff_toNat_le]; exact Nat.lt_succ_iff.symm
  rw [← h]; unfold Char.utf8Size; dsimp only
  split
  · rename_i a; exact ⟨fun _ => a, fun _ => rfl⟩
  · rename_i a; exact ⟨fun e => by ((repeat' split at e) <;> (cases e)), fun b => absurd b a⟩
theorem first_big {c : Char} {t : List Char} (hc : 128 ≤ c.toNat) : ∃ b : Nat, index H (.s (c :: t)) (.lit 0) = some (.i "byte" b) ∧ 128 ≤ b := by
  obtain ⟨b, e, l⟩ := enc_big hc
  exact ⟨b.toNat, by simp [index, nat?, cutAt, e], l⟩
theorem byte_first {c : Char} {d : List Char} (hc : c.toNat < 128) : index H (.s (c :: d)) (.lit 0) = some (.i "byte" c.toNat) := by
  have h : c.val.toNat = c.toNat := rfl
  have en : String.utf8EncodeChar c = [c.val.toUInt8] := by unfold String.utf8EncodeChar; simp only []; rw [ite_eq_left (by omega)]; rfl
  have t : c.val.toUInt8.toNat = c.toNat := by simp only [UInt32.toNat_toUInt8]; omega
  simp [index, nat?, cutAt, en, ← t]
/-- The first byte of a text says whether its first character is one byte. -/
theorem byte_is (c : Char) (t : List Char) (H : Heap) : ∃ b : Nat, (∀ H, index H (.s (c :: t)) (.lit 0) = some (.i "byte" b)) ∧ (((b : Int) < 128 ∧ ¬ (128 : Int) ≤ b ∧ b = c.toNat ∧ c.utf8Size = 1) ∨ ((128 : Int) ≤ b ∧ ¬ (b : Int) < 128)) := by
  by_cases hc : c.toNat < 128
  · exact ⟨_, fun _ => byte_first hc, .inl ⟨by omega, by omega, rfl, size_one.2 hc⟩⟩
  · obtain ⟨b, i, l⟩ := first_big (H := H) (t := t) (c := c) (by omega)
    exact ⟨b, fun _ => i, .inr (by omega)⟩

/-! ## One character -/

theorem isEmpty_is {cs v} (l : Chs H cs v) : ∀ n, 30 ≤ n → call n (rtMod h more) H "Chars.IsEmpty" [v] = some ([.b (decide (cs = []))], H) := by
  intro n hn
  obtain ⟨t, x, rfl⟩ := l.is
  obtain ⟨n, rfl⟩ := up hn
  rw [show decide (cs = []) = decide (t = []) from decide_eq_decide.2 l.nil_iff.symm, call_is at_isEmpty rfl]
  texts []
theorem Head_is {c : Char} {cs v} (l : Chs H (c :: cs) v) : ∀ n, 100 ≤ n → call n (rtMod h more) H "Chars.Head" [v] = some ([.i "rune" c.toNat], H) := by
  intro n hn
  obtain ⟨t, x, rfl⟩ := l.is
  obtain ⟨n, rfl⟩ := up hn
  obtain ⟨t, rfl, _⟩ := l.uncons
  obtain ⟨b, i, ⟨q, _, rfl, _⟩ | ⟨_, q⟩⟩ := byte_is c t H
  · have w : wrap "rune" (c.toNat : Int) = c.toNat := wrap_r (by omega) (by omega)
    rw [call_is at_Head rfl]; texts [i, q, w, convert]
  · have hd : ∀ j, 60 ≤ j → call (n + j) ⟨rt, rtConsts, h, more⟩ H "Chars.head" [.o "Chars" [("s", .s (c :: t)), ("next", x)]] = some ([.i "rune" c.toNat], H) := fun j hj => by
      obtain ⟨n, e⟩ := up (show 60 ≤ n + j by omega)
      rw [e, call_is at_head rfl]; texts [builtin, rune]
    rw [call_is at_Head rfl]; texts [i, q, at_head, hd]
/-- `Tail` returns the same whatever else is in memory by then. -/
theorem Tail_all {c : Char} {cs v} (l : Chs H (c :: cs) v) :
    ∃ v', Chs H cs v' ∧ ∀ H', Ext H H' → ∀ n, 150 ≤ n → call n (rtMod h more) H' "Chars.Tail" [v] = some ([v'], H') := by
  obtain ⟨t, x, rfl⟩ := l.is
  obtain ⟨t, rfl, r⟩ := l.uncons
  have s1 := slice_tail (c := c) (cs := t)
  have p := Char.utf8Size_pos c
  -- what `tail` returns is what is left
  obtain ⟨v', l', hw⟩ : ∃ v', Chs H cs v' ∧ ((t ≠ [] ∧ v' = chv t x) ∨ (t = [] ∧ x = .nil ∧ v' = chv [] .nil) ∨ ∃ a t2 x2, t = [] ∧ x = .p a ∧ H[a]? = some (chv t2 x2) ∧ v' = chv t2 x2) := by
    rcases r with ⟨a, b⟩ | ⟨a, b, rfl⟩ | ⟨a, w, q1, q2, q3, b⟩
    · exact ⟨_, b, .inl ⟨a, rfl⟩⟩
    · exact ⟨_, .plain, .inr (.inl ⟨a, b, rfl⟩)⟩
    · obtain ⟨t2, x2, rfl⟩ := b.is; exact ⟨_, b, .inr (.inr ⟨a, t2, x2, q1, q2, q3, rfl⟩)⟩
  refine ⟨v', l', fun H' e n hn => ?_⟩
  have hd : ∀ m, 100 ≤ m → call m ⟨rt, rtConsts, h, more⟩ H' "Chars.tail" [.o "Chars" [("s", .s (c :: t)), ("next", x)]] = some ([v'], H') := fun m hm => by
    obtain ⟨m, rfl⟩ := up hm
    rw [call_is at_tail rfl]
    rcases hw with ⟨n0, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨a, t2, x2, rfl, rfl, g, rfl⟩
    · have z : (c.utf8Size : Int) < size (c :: t) := by have := size_pos n0; rw [size_cons]; omega
      texts [builtin, rune, s1, z]
    · have z : ¬ (c.utf8Size : Int) < size [c] := by rw [size_cons, size_nil]; omega
      texts [builtin, rune, z]
    · have z : ¬ (c.utf8Size : Int) < size [c] := by rw [size_cons, size_nil]; omega
      have g := e.at_ g
      unfold chv at g; texts [builtin, rune, z, g]
  obtain ⟨n, rfl⟩ := up hn
  have hd := fun j (hj : 100 ≤ j) => hd (n + j) (by omega)
  have full : ∃ b : Nat, (index H' (.s (c :: t)) (.lit 0) = some (.i "byte" b)) ∧ (((1 : Int) < size (c :: t) ∧ (b : Int) < 128 ∧ v' = chv t x ∧ c.utf8Size = 1) ∨ (¬ ((1 : Int) < size (c :: t) ∧ (b : Int) < 128))) := by
    obtain ⟨b, i, q⟩ := byte_is c t H
    refine ⟨b, i _, ?_⟩
    by_cases z : (1 : Int) < size (c :: t) ∧ (b : Int) < 128
    · rcases q with ⟨_, _, _, o⟩ | ⟨_, q⟩
      · refine .inl ⟨z.1, z.2, ?_, o⟩
        rcases hw with ⟨_, e⟩ | ⟨rfl, _⟩ | ⟨_, _, _, rfl, _⟩
        · exact e
        · have := z.1; rw [size_cons, size_nil, o] at this; omega
        · have := z.1; rw [size_cons, size_nil, o] at this; omega
      · exact absurd z.2 q
    · exact .inr z
  obtain ⟨b, i, ⟨z1, z2, rfl, o⟩ | z⟩ := full
  · rw [o] at s1
    rw [call_is at_Tail rfl]; texts [i, z1, z2, s1, builtin]
  · obtain ⟨t', x', rfl⟩ := l'.is
    rw [call_is at_Tail rfl]
    unfold chv at hd
    by_cases z1 : (1 : Int) < size (c :: t)
    · have z2 : ¬ (b : Int) < 128 := fun q => z ⟨z1, q⟩
      texts [i, z1, z2, at_tail, hd, builtin]
    · texts [z1, at_tail, hd, builtin]
theorem Tail_is {c : Char} {cs v} (l : Chs H (c :: cs) v) : ∃ v', Chs H cs v' ∧ ∀ n, 150 ≤ n → call n (rtMod h more) H "Chars.Tail" [v] = some ([v'], H) :=
  let ⟨v', l', c⟩ := Tail_all l; ⟨v', l', c H .refl⟩
/-- `follow(s, l)` is what `s` says, then `l`. -/
theorem follow_is {s cs : List Char} {v} (l : Chs H cs v) (s0 : s ≠ []) : Makes (rtMod h more) H "follow" [.s s, v] fun H' u => Chs H' (s ++ cs) u := by
  obtain ⟨t, x, rfl⟩ := l.is
  by_cases t0 : t = []
  · obtain rfl := l.nil_iff.1 t0
    refine ⟨_, _, .refl, by rw [List.append_nil]; exact .plain, 60, fun n hn => ?_⟩
    obtain ⟨n, rfl⟩ := up hn
    rw [call_is at_follow rfl]; texts [t0]
  · have nw : ∀ M : Mod, builtin M H "new Chars" [] = some ([.p H.length], H ++ [.o "Chars" [("s", .s []), ("next", .nil)]]) := fun _ => rfl
    have e : Ext H (H ++ [chv t x]) := ⟨_, rfl⟩
    refine ⟨_, chv s (.p H.length), e, .more s0 get0 (l.ext e), 60, fun n hn => ?_⟩
    obtain ⟨n, rfl⟩ := up hn
    rw [call_is at_follow rfl]; texts [t0, nw, set0]
theorem ascii_slice {c : Char} (hc : c.toNat < 128) : slice (.s ascii) c.toNat (c.toNat + 1) = some (.s [c]) := by
  have ones : ∀ n k, k ≤ n → n ≤ 128 → size (((List.range n).map Char.ofNat).take k) = k := by
    intro n k hk hn
    have : ∀ l : List Nat, (∀ x ∈ l, x < 128) → size (l.map Char.ofNat) = l.length := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons x l ih =>
        intro hl
        have hx := hl x List.mem_cons_self
        have v : x.isValidChar := .inl (by omega)
        rw [List.map_cons, size_cons, ih fun y hy => hl y (List.mem_cons_of_mem _ hy), size_one.2 (by rw [show (Char.ofNat x).toNat = x by rw [Char.ofNat, dite_eq_left v]; rfl]; exact hx), List.length_cons]; omega
    rw [← List.map_take, this _ fun x hx => by have := List.mem_range.1 (List.mem_of_mem_take hx); omega]
    simp; omega
  have hl : ascii.length = 128 := by simp [ascii]
  have e : ascii = ascii.take c.toNat ++ (c :: ascii.drop (c.toNat + 1)) := by
    conv => lhs; rw [← List.take_append_drop c.toNat ascii]
    rw [List.drop_eq_getElem_cons (by omega)]; congr 2
    simp [ascii, Char.ofNat_toNat]
  have z : size (ascii.take c.toNat) = c.toNat := ones 128 _ (by omega) (Nat.le_refl _)
  have c1 : cutAt (c.toNat + 1) ascii = some (ascii.take c.toNat ++ [c], ascii.drop (c.toNat + 1)) := by
    have := cut_app (ascii.take c.toNat ++ [c]) (ascii.drop (c.toNat + 1))
    rw [size_append, size_cons, size_nil, z, size_one.2 hc] at this
    rw [List.append_assoc] at this; rw [← this]; congr 1
  have c2 := cut_app (ascii.take c.toNat) [c]
  rw [z] at c2
  unfold slice; simp only [c1, c2, Option.bind_some, Nat.le_succ, ite_true]; rfl
theorem chr_rune {c : Char} : chr? (.i "rune" c.toNat) = some c := by simp [chr?, show c.toNat.isValidChar from c.valid, Char.ofNat_toNat]
theorem consChar_is {c : Char} {cs v} (l : Chs H cs v) : Makes (rtMod h more) H "ConsChar" [.i "rune" c.toNat, v] fun H' u => Chs H' (c :: cs) u := by
  obtain ⟨H', w, e, l', K, r⟩ := follow_is (h := h) (more := more) (s := [c]) l (by simp)
  obtain ⟨t, x, rfl⟩ := l.is
  refine ⟨H', w, e, l', K + 60, fun n hn => ?_⟩
  obtain ⟨n, rfl, hm⟩ := fuel hn
  have r := fun j => r (n + j) (hm j)
  obtain ⟨t', x', rfl⟩ := l'.is
  simp only [chv, rtMod] at r
  rw [call_is at_consChar rfl]
  by_cases hc : c.toNat < 128
  · obtain ⟨s, k1, k2⟩ := const_ascii
    have hc' : (c.toNat : Int) < 128 := by omega
    have w1 : wrap "rune" ((c.toNat : Int) + 1) = ((c.toNat + 1 : Nat) : Int) := by rw [wrap_r (by omega) (by omega)]; rfl
    have s1 := ascii_slice hc
    have p1 : (0 : Int) ≤ (c.toNat : Int) + 1 := by omega
    texts [hc', w1, k1, k2, s1, at_follow, r, p1]
  · have hc' : ¬ (c.toNat : Int) < 128 := by omega
    have st : ∀ M : Mod, memory M H "string" [.i "rune" c.toNat] = some ([.s [c]], H) := fun M => by simp [memory, chr_rune]
    texts [hc', st, at_follow, r]
theorem strChars_is {t : List Char} : ∀ n, 30 ≤ n → call n (rtMod h more) H "StrChars" [.s t] = some ([chv t .nil], H) := by
  intro n hn; obtain ⟨n, rfl⟩ := up hn
  rw [call_is at_strChars rfl]; texts []
theorem hostStr_is {t : List Char} : ∀ n, 30 ≤ n → call n (rtMod h more) H "HostStr" [.s t] = some ([.s t], H) := by
  intro n hn; obtain ⟨n, rfl⟩ := up hn
  rw [call_is at_hostStr rfl]; texts [builtin]
theorem hostChar_is {c : Char} : ∀ n, 30 ≤ n → call n (rtMod h more) H "HostChar" [.i "rune" c.toNat] = some ([.i "rune" c.toNat], H) := by
  intro n hn; obtain ⟨n, rfl⟩ := up hn
  have v : c.toNat.isValidChar := c.valid
  have a : ¬ (c.toNat : Int) < 0 := by omega
  have b : ¬ (1114111 : Int) < c.toNat := by unfold Nat.isValidChar at v; omega
  have d : (55296 : Int) ≤ c.toNat → ¬ (c.toNat : Int) ≤ 57343 := by unfold Nat.isValidChar at v; omega
  rw [call_is at_hostChar rfl]
  by_cases e : (55296 : Int) ≤ c.toNat
  · texts [a, b, e, d e]
  · texts [a, b, e]
theorem isStr_is {t : List Char} : ∀ n, 30 ≤ n → call n (rtMod h more) H "IsStr" [.s t] = some ([.b true], H) := by
  intro n hn; obtain ⟨n, rfl⟩ := up hn
  rw [call_is at_isStr rfl]; texts [builtin]
theorem isChar_is {c : Char} : ∀ n, 30 ≤ n → call n (rtMod h more) H "IsChar" [.i "rune" c.toNat] = some ([.b true], H) := by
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

def bytesQ : X := match go_rt_function "Chars.bytes" with | ⟨_, _, _, [_, .forS _ q _ _, _]⟩ => q | _ => .id "true"
def bytesB : List G := match go_rt_function "Chars.bytes" with | ⟨_, _, _, [_, .forS _ _ _ b, _]⟩ => b | _ => []
theorem bytes_loop {cs v} (l : Chs H cs v) : ∀ (c : Nat) t x, v = chv t x → c + size cs < 1152921504606846976 → ∃ v', ∀ j, cs.length + 60 ≤ j →
    loop j ⟨rt, rtConsts, h, more⟩ H [("n", .i "int" (c + size t : Nat)), ("l", v)] bytesQ [] bytesB = some (.next [("n", .i "int" (c + size cs : Nat)), ("l", v')] H) := by
  induction l with
  | plain =>
    intro c t x e hc
    refine ⟨chv t x, fun j hj => ?_⟩
    cases e
    obtain ⟨j, rfl⟩ := up (show 60 ≤ j by omega)
    rw [loop]; simp only [bytesQ, bytesB]; texts []
  | more t0 g r ih =>
    rename_i a t w rest
    intro c t' x e' hc; cases e'
    obtain ⟨t2, x2, rfl⟩ := r.is
    rw [size_append] at hc ⊢
    obtain ⟨v', ih⟩ := ih (c + size t) t2 x2 rfl (by omega)
    refine ⟨v', fun j hj => ?_⟩
    have l1 := List.length_pos_iff.2 t0
    rw [List.length_append] at hj
    obtain ⟨j, rfl⟩ := up (show 60 ≤ j by omega)
    have ih := ih (j + 59) (by omega)
    rw [← Nat.add_assoc, ← ih, loop]
    have z := r.size_le
    have w1 : wrap "int" ((c : Int) + size t + size t2) = (c : Int) + size t + size t2 := wrap_int (by omega) (by omega)
    unfold chv at g
    simp only [bytesQ, bytesB]; texts [g, w1, builtin]
theorem bytes_is {cs v} (l : Chs H cs v) (hz : size cs < 1152921504606846976) : ∃ K, ∀ n, K ≤ n → call n ⟨rt, rtConsts, h, more⟩ H "Chars.bytes" [v] = some ([.i "int" (size cs)], H) := by
  obtain ⟨t, x, rfl⟩ := l.is
  obtain ⟨v', lp⟩ := bytes_loop (h := h) (more := more) l 0 t x rfl (by omega)
  refine ⟨cs.length + 100, fun n hn => ?_⟩
  obtain ⟨n, rfl⟩ := up (show 100 ≤ n by omega)
  have lp := fun j (hj : 60 ≤ j) => lp (n + j) (by omega)
  simp only [bytesQ, bytesB, Nat.zero_add, chv] at lp
  rw [call_is at_bytes rfl]; texts [builtin, lp]

/-- What `StrOfChars` has written so far: `d`. -/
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
theorem append_text {M : Mod} {ds d} {t : List Char} {cap : Nat} (i : Inv ds d) (hc : size d + size t ≤ cap) :
    memory M (H ++ [.room ds]) "append..." [.bs H.length 0 (size d) cap, .s t] = some ([.bs H.length 0 (size (d ++ t)) cap], H ++ [.room (ds ++ lay (size d) t)]) := by
  have w := write_is (H := H ++ [.room ds]) (a := H.length) (i := size d) (t := t) get0 fun e he => .inl (i.2 e he)
  rw [set0] at w
  simp only [memory, String.reduceEq, ite_false, ite_true]
  rw [ite_eq_left hc, w, size_append]; rfl
theorem string_text {M : Mod} {ds d} {cap : Nat} (i : chars ds 0 (size d) = some d) : memory M (H ++ [.room ds]) "string" [.bs H.length 0 (size d) cap] = some ([.s d], H ++ [.room ds]) := by
  simp [memory, i]
def strQ : X := match go_rt_function "StrOfChars" with | ⟨_, _, _, [_, _, .forS _ q _ _, _]⟩ => q | _ => .id "true"
def strB : List G := match go_rt_function "StrOfChars" with | ⟨_, _, _, [_, _, .forS _ _ _ b, _]⟩ => b | _ => []
theorem str_loop {cap : Nat} {cs v} (l : Chs H cs v) : ∀ (d : List Char) ds, Inv ds d → size d + size cs ≤ cap → ∃ d' t' ds', Inv ds' d' ∧ d' ++ t' = d ++ cs ∧ ∀ j, cs.length + 60 ≤ j →
    loop j ⟨rt, rtConsts, h, more⟩ (H ++ [.room ds]) [("b", .bs H.length 0 (size d) cap), ("l", v)] strQ [] strB =
      some (.next [("b", .bs H.length 0 (size d') cap), ("l", chv t' .nil)] (H ++ [.room ds'])) := by
  induction l with
  | plain =>
    rename_i t
    intro d ds i hc
    refine ⟨d, t, ds, i, rfl, fun j hj => ?_⟩
    obtain ⟨j, rfl⟩ := up (show 60 ≤ j by omega)
    rw [loop]; simp only [strQ, strB]; texts []
  | more t0 g r ih =>
    rename_i a t w rest
    intro d ds i hc
    rw [size_append] at hc
    obtain ⟨d', t', ds', i', e', ih⟩ := ih (d ++ t) _ (i.app t) (by rw [size_append]; omega)
    refine ⟨d', t', ds', i', by rw [e', List.append_assoc], fun j hj => ?_⟩
    have l1 := List.length_pos_iff.2 t0
    rw [List.length_append] at hj
    obtain ⟨j, rfl⟩ := up (show 60 ≤ j by omega)
    have ap := append_text (H := H) (M := ⟨rt, rtConsts, h, more⟩) (t := t) (cap := cap) i (by omega)
    obtain ⟨t2, x2, rfl⟩ := r.is
    have g : (H ++ [V.room (ds ++ lay (size d) t)])[a]? = _ := at_app g
    unfold chv at g
    rw [← ih (j + 59) (by omega), loop]; simp only [strQ, strB]; texts [g, ap]
/-- `StrOfChars` only adds to memory. -/
theorem strOfChars_is {cs v} (l : Chs H cs v) (hz : size cs < 1152921504606846976) : Makes (rtMod h more) H "StrOfChars" [v] fun _ u => u = .s cs := by
  obtain ⟨K, by_⟩ := bytes_is (h := h) (more := more) l hz
  have l0 := l
  cases l with
  | plain =>
    refine ⟨_, _, .refl, rfl, 100, fun n hn => ?_⟩
    obtain ⟨n, rfl⟩ := up hn
    rw [call_is at_strOfChars rfl]; texts []
  | more t0 g r =>
    rename_i a t w rest
    obtain ⟨d', t', ds', i', e', lp⟩ := str_loop (h := h) (more := more) l0 [] [] ⟨chars_nil, nofun⟩ (Nat.le_of_eq (by rw [size_nil, Nat.zero_add]))
    rw [List.nil_append] at e'
    have fin_ := i'.app t'
    have c1 : size d' + size t' ≤ size (t ++ rest) := by rw [← e', size_append]; exact Nat.le_refl _
    have ap := append_text (H := H) (M := ⟨rt, rtConsts, h, more⟩) i' c1
    have st := string_text (H := H) (M := ⟨rt, rtConsts, h, more⟩) (cap := size (t ++ rest)) fin_.1
    rw [e'] at st ap
    refine ⟨H ++ [.room (ds' ++ lay (size d') t')], _, ⟨_, rfl⟩, rfl, K + (t ++ rest).length + 300, fun n hn => ?_⟩
    obtain ⟨n, rfl⟩ := up (show 300 ≤ n by omega)
    have lp2 := fun j (hj : 150 ≤ j) => lp (n + j) (by omega)
    have by2 := fun j => by_ (n + j) (by omega)
    have mk : ∀ M : Mod, memory M H "make []byte" [.lit 0, .i "int" (size (t ++ rest))] = some ([.bs H.length 0 0 (size (t ++ rest))], H ++ [.room []]) := fun M => by simp [memory, nat?]
    simp only [size_nil, chv, strQ, strB] at lp2 by2
    clear lp by_ fin_ i'
    generalize size (t ++ rest) = N at *
    generalize t ++ rest = cs at *
    rw [call_is at_strOfChars rfl]
    texts [at_bytes, by2, mk, lp2, ap, st]

/-! ## Backwards -/

def revQ : X := match go_rt_function "ReverseCharsOnto" with | ⟨_, _, _, [_, _, _, .forS _ q _ _, _]⟩ => q | _ => .id "true"
def revB : List G := match go_rt_function "ReverseCharsOnto" with | ⟨_, _, _, [_, _, _, .forS _ _ _ b, _]⟩ => b | _ => []
/-- `cs` is left, whose characters go in front of the `t` that is there already. -/
theorem rev_loop {N : Nat} {u : V} (hN : N < 1152921504606846976) : ∀ (cs t : List Char) v ds, Chs H cs v → size cs + size t = N → chars ds (size cs) N = some t → (∀ e ∈ ds, size cs ≤ e.1) →
    ∃ ds' v', chars ds' 0 N = some (cs.reverse ++ t) ∧ ∀ j, cs.length + 250 ≤ j →
    loop j ⟨rt, rtConsts, h, more⟩ (H ++ [.room ds]) [("at", .i "int" (size cs)), ("b", .bs H.length 0 N N), ("l", v), ("rest", u)] revQ [] revB =
      some (.next [("at", .i "int" 0), ("b", .bs H.length 0 N N), ("l", v'), ("rest", u)] (H ++ [.room ds']))
  | [], t, v, ds, l, e, hc, hk => by
    obtain ⟨t', x, rfl⟩ := l.is
    obtain rfl := l.nil_iff.2 rfl
    refine ⟨ds, chv [] x, by rwa [size_nil] at hc, fun j hj => ?_⟩
    obtain ⟨j, rfl⟩ := up (show 250 ≤ j by omega)
    rw [loop]; simp only [revQ, revB]; texts [size_nil]
  | c :: cs, t, v, ds, l, e, hc, hk => by
    have p := Char.utf8Size_pos c
    obtain ⟨v1, l1, tl⟩ := Tail_all (h := h) (more := more) l
    obtain ⟨t', x, rfl⟩ := l.is
    obtain ⟨t', rfl, _⟩ := l.uncons
    rw [size_cons] at e hc hk
    have z1 : size [c] = c.utf8Size := by rw [size_cons, size_nil, Nat.add_zero]
    have none_ : ds.lookup (size cs) = none := lookup_none fun x hx e' => by have := hk x hx; omega
    obtain ⟨ds', v', h1, ih⟩ := rev_loop (u := u) hN cs (c :: t) v1 (ds ++ [(size cs, c)]) l1 (by rw [size_cons]; omega)
      (chars_front none_ (by rw [Nat.add_comm]; exact hc))
      (fun x hx => by rcases List.mem_append.1 hx with hx | hx
                      · have := hk x hx; omega
                      · simp at hx; subst hx; exact Nat.le_refl _)
    refine ⟨ds', v', by rw [h1]; simp, fun j hj => ?_⟩
    rw [List.length_cons] at hj
    obtain ⟨j, rfl⟩ := up (show 250 ≤ j by omega)
    have wr := write_is (H := H ++ [.room ds]) (a := H.length) (t := [c]) (i := size cs) get0 fun x hx => .inr (by have := hk x hx; rw [z1, Nat.add_comm]; exact this)
    rw [set0] at wr
    simp only [lay] at wr
    have cp : ∀ M : Mod, memory M (H ++ [.room ds]) "copy" [.bs H.length (size cs) (N - size cs) (N - size cs), .s [c]] = some ([.i "int" c.utf8Size], H ++ [.room (ds ++ [(size cs, c)])]) := fun M => by
      simp only [memory, String.reduceEq, ite_false, ite_true]
      rw [z1, ite_eq_left (show c.utf8Size ≤ N - size cs by omega), wr, Option.map_some, int]
    have s1 : slice (.bs H.length 0 N N) (size cs) N = some (.bs H.length (size cs) (N - size cs) (N - size cs)) := by simp [slice]; omega
    have s2 := slice_first (s := t') (c := c)
    have w1 : wrap "int" ((c.utf8Size : Int) + size cs - c.utf8Size) = size cs := by rw [wrap_int (by omega) (by omega)]; omega
    have tl := tl _ ⟨[V.room (ds ++ [(size cs, c)])], rfl⟩
    have tl := fun i (hi : 160 ≤ i) => tl (j + i) (by omega)
    obtain ⟨t1, x1, rfl⟩ := l1.is
    obtain ⟨b, i, q⟩ := byte_is c t' H
    rw [← ih (j + 249) (by omega), loop, size_cons]
    simp only [revQ, revB, chv, rtMod] at tl ⊢
    rcases q with ⟨_, q, _, o⟩ | ⟨q, _⟩
    · rw [o] at w1 cp s2 ⊢
      rw [Int.natCast_one] at w1
      texts [i, q, w1, s1, s2, cp, tl, at_Tail]
    · texts [i, q, builtin, rune, w1, s1, s2, cp, tl, at_Tail]
theorem ReverseCharsOnto_is {cs ds v u} (l : Chs H cs v) (l' : Chs H ds u) (hz : size cs < 1152921504606846976) :
    Makes (rtMod h more) H "ReverseCharsOnto" [v, u] fun H' r => Chs H' (cs.reverse ++ ds) r := by
  obtain ⟨t2, x2, rfl⟩ := l'.is
  by_cases h0 : cs = []
  · subst h0
    obtain ⟨t1, x1, rfl⟩ := l.is
    have t0 := l.nil_iff.2 rfl
    refine ⟨_, _, .refl, l', 60, fun n hn => ?_⟩
    obtain ⟨n, rfl⟩ := up hn
    subst t0
    rw [call_is at_reverseCharsOnto rfl]; texts []
  · obtain ⟨K, by_⟩ := bytes_is (h := h) (more := more) l hz
    obtain ⟨ds', v', c1, lp⟩ := rev_loop (h := h) (more := more) (u := chv t2 x2) hz cs [] v [] l (by rw [size_nil]; rfl) chars_nil nofun
    rw [List.append_nil] at c1
    have zr : size cs.reverse = size cs := by simp [size, List.sum_reverse]
    have x0 : Ext H (H ++ [V.room ds']) := ⟨_, rfl⟩
    obtain ⟨H', w, e, lw, K2, fo⟩ := follow_is (h := h) (more := more) (s := cs.reverse) (l'.ext x0) (by simpa using h0)
    have st := string_text (H := H) (M := ⟨rt, rtConsts, h, more⟩) (ds := ds') (d := cs.reverse) (cap := size cs) (by rw [zr]; exact c1)
    obtain ⟨t1, x1, rfl⟩ := l.is
    have t0 : t1 ≠ [] := fun e => h0 (l.nil_iff.1 e)
    refine ⟨H', w, x0.trans e, lw, K + K2 + cs.length + 400, fun n hn => ?_⟩
    obtain ⟨n, rfl⟩ := up (show 400 ≤ n by omega)
    have lp := fun j (hj : 250 ≤ j) => lp (n + j) (by omega)
    have by_ := fun j => by_ (n + j) (by omega)
    have fo := fun j => fo (n + j) (by omega)
    obtain ⟨t3, x3, rfl⟩ := lw.is
    have mk : ∀ M : Mod, builtin M H "make []byte" [.i "int" (size cs)] = some ([.bs H.length 0 (size cs) (size cs)], H ++ [.room []]) := fun M => by simp [builtin]
    rw [zr] at st
    have ln : ∀ M : Mod, builtin M (H ++ [V.room []]) "len" [.bs H.length 0 (size cs) (size cs)] = some ([.i "int" (size cs)], H ++ [V.room []]) := fun M => rfl
    simp only [chv, revQ, revB, rtMod] at lp by_ fo
    rw [call_is at_reverseCharsOnto rfl]
    texts [t0, at_bytes, by_, mk, ln, lp, st, at_follow, fo]
theorem ReverseChars_is {cs v} (l : Chs H cs v) (hz : size cs < 1152921504606846976) : Makes (rtMod h more) H "ReverseChars" [v] fun H' u => Chs H' cs.reverse u := by
  obtain ⟨H', w, e, lw, K, r⟩ := ReverseCharsOnto_is (h := h) (more := more) l (.plain (t := [])) hz
  rw [List.append_nil] at lw
  refine ⟨H', w, e, lw, K + 60, fun n hn => ?_⟩
  obtain ⟨n, rfl, hm⟩ := fuel hn
  have r := fun j => r (n + j) (hm j)
  obtain ⟨t1, x1, rfl⟩ := l.is
  obtain ⟨t3, x3, rfl⟩ := lw.is
  simp only [chv, rtMod] at r
  rw [call_is at_reverseChars rfl]; texts [at_reverseCharsOnto, r]

/-! ## Characters one by one -/

/-- `w` is a slice of the characters `cs`. -/
def Rns (H : Heap) (cs : List Char) (w : V) : Prop := ∃ a cap, w = .sl a cs.length cap ∧ cs.length ≤ cap ∧ a + cs.length ≤ H.length ∧ (H.drop a).take cs.length = cs.map rune
theorem sliceOfChars_is {cs v} (l : Chs H cs v) (hz : size cs < 1152921504606846976) : Makes (rtMod h more) H "SliceOfChars" [v] fun H' u => Rns H' cs u := by
  obtain ⟨H1, _, e1, rfl, K, so⟩ := strOfChars_is (h := h) (more := more) l hz
  obtain ⟨t, x, rfl⟩ := l.is
  refine ⟨H1 ++ cs.map rune, _, e1.trans ⟨_, rfl⟩, ⟨H1.length, cs.length, rfl, Nat.le_refl _, by simp, by rw [List.drop_left]; exact List.take_of_length_le (by simp)⟩, K + 60, fun n hn => ?_⟩
  obtain ⟨n, rfl, hm⟩ := fuel hn
  have so := fun j => so (n + j) (hm j)
  simp only [chv, rtMod] at so
  rw [call_is at_sliceOfChars rfl]; texts [at_strOfChars, so]
theorem runes_chars : ∀ cs : List Char, (cs.map rune).mapM chr? = some cs
  | [] => rfl
  | c :: cs => by rw [List.map_cons, List.mapM_cons, runes_chars cs, show chr? (rune c) = some c from chr_rune]; rfl
theorem charsOf_is {cs w} (l : Rns H cs w) : Makes (rtMod h more) H "CharsOf" [w] fun H' u => Chs H' cs u := by
  obtain ⟨a, cap, rfl, _, hb, e⟩ := l
  refine ⟨_, _, .refl, .plain, 60, fun n hn => ?_⟩
  obtain ⟨n, rfl⟩ := up hn
  have m := runes_chars cs
  have mk : memory ⟨rt, rtConsts, h, more⟩ H "string" [.sl a cs.length cap] = some ([.s cs], H) := by simp [memory, cellsOf, hb, e, m]
  rw [call_is at_charsOf rfl]; texts [mk]
end Leanto.Backend.Go.Rt
